import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014318682636312) (lf 57349) (lf 57349)) (node (lf 3825541129) (lf 8265096200508301541416) (lf 3825541129) (lf 3825541129)) (node (lf 1744981) (lf 122054918258696) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 9445777909713082318918) (lf 991351) (lf 991351))) (node (node (lf 11342651529) (lf 878304193998700596) (lf 11342651529) (lf 11342651529)) (node (lf 1098979476296319140) (lf 1135017069340753972) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766813) (lf 8117459182130410602508) (lf 139103053766813) (lf 139103053766813)) (lf 2089087)) (node (node (lf 3825410057) (lf 1135030264486920288) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472891) (lf 126459138850916) (lf 139101174472891) (lf 139101174472891)) (node (lf 8634112179769926238370) (lf 8781650056275731136526) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293455)) (node (node (lf 1302681) (lf 1008900885000749084) (lf 1302681) (lf 1302681)) (node (lf 1035937878814244998) (lf 999913478498795600) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1126030764565946594) (lf 17180917802) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3195229))) (node (node (node (lf 1335429) (lf 10470121500) (lf 1335429) (lf 1335429)) (node (lf 10994736881380318601226) (lf 109963243782196) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1108003719927611542) (lf 8707854069482969071624) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284664)) (node (node (lf 1206980094170578948) (lf 12483387450) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023575) (lf 13423345728) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 8781650055176219508748) (lf 69825498701855) (lf 69825498701855)) (lf 2105473)) (node (node (lf 8043492070650799079562) (lf 1135043458626453624) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808194401697948) (lf 1112492471449255948) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008066820260004) (lf 122056126218266) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227941)) (node (node (lf 2886000675) (lf 102265050841116) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519692063621130) (lf 8781280757807751200776) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413930401964) (lf 108864268189756) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3195245))) (node (node (node (lf 2483101701) (lf 878300894658461736) (lf 2483101701) (lf 2483101701)) (node (lf 4228243471) (lf 1638572) (lf 4228243471) (lf 4228243471)) (node (lf 1549304248285167640) (lf 6936669403027247153164) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 9372081034554964132026)) (node (node (lf 1155209) (lf 1144021520621748288) (lf 1155209) (lf 1155209)) (node (lf 16711622825) (lf 1135023667752697940) (lf 16711622825) (lf 16711622825)) (node (lf 1008928926708973726) (lf 8191093037137563779086) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358969537)) (node (node (lf 10537361549) (lf 105563317338136) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 16577232932) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 999889283538305060) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359031)) (node (node (lf 125906229436579) (lf 117658213859356) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906480269) (lf 6936669400828223897608) (lf 15906480269) (lf 15906480269)) (node (lf 139654017663150) (lf 130855172161606) (lf 139654017663150) (lf 139654017663150)) (lf 3473785))) (node (node (node (lf 10134560903) (lf 116561320181844) (lf 10134560903) (lf 10134560903)) (node (lf 483379) (lf 1144024268192858158) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 1062926485121482764) (lf 16846119067) (lf 16846119067)) (lf 139105067049149)) (node (node (lf 5704687645) (lf 1135023667417153620) (lf 5704687645) (lf 5704687645)) (node (lf 1126004372998078618) (lf 1144050658216755320) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490653) (lf 129751902421006) (lf 141302345490653) (lf 141302345490653)) (lf 3383707)) (node (node (lf 10671579279) (lf 7895918118056491204636) (lf 10671579279) (lf 10671579279)) (node (lf 680003) (lf 14898937907) (lf 680003) (lf 680003)) (node (lf 128108474212521) (lf 9445624768634053771300) (lf 128108474212521) (lf 128108474212521)) (lf 3227975)) (node (node (lf 6912548903) (lf 1144024267119116318) (lf 6912548903) (lf 6912548903)) (node (lf 184724396580942) (lf 8781388844198808289288) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389599349) (lf 140752387571806) (lf 8389599349) (lf 8389599349)) (lf 94568201674776)))) (node (node (node (node (lf 548869) (lf 810733704162213916) (lf 548869) (lf 548869)) (node (lf 128104447402121) (lf 8486511172588747358248) (lf 128104447402121) (lf 128104447402121)) (node (lf 134155184283858) (lf 140746616209416) (lf 134155184283858) (lf 134155184283858)) (node (lf 2089207) (lf 9445723872015111913552) (lf 2089207) (lf 2089207))) (node (node (lf 7379454317793297612932) (lf 1008913530995081268) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564857) (lf 9298167918430513791028) (lf 1564857) (lf 1564857)) (node (lf 139103322218701) (lf 9445624755439914237964) (lf 139103322218701) (lf 139103322218701)) (lf 141304358985967)) (node (node (lf 12416393353) (lf 1135032463510175844) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021037) (lf 139654620758136) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971941) (lf 738675004102967322) (lf 59930430971941) (lf 59930430971941)) (lf 3277077)) (node (node (lf 1286297) (lf 1144008873822109724) (lf 1286297) (lf 1286297)) (node (lf 128106595147913) (lf 1044956071842349148) (lf 128106595147913) (lf 128106595147913)) (node (lf 200119438647402) (lf 1044943972181000234) (lf 200119438647402) (lf 200119438647402)) (lf 3277151))) (node (node (node (lf 1335431) (lf 1134992877333479452) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 864793394579767354) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885333) (lf 9445732839631948070920) (lf 8120885333) (lf 8120885333)) (lf 8523849851)) (node (node (lf 1171471) (lf 954870336271843392) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 8412724209487914467392) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186958) (lf 6051225688587089690638) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808609)) (node (node (lf 1286173) (lf 1144052856904466556) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 936847138179645452) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798918) (lf 140747824168986) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195179)) (node (node (lf 15235063971) (lf 7896071240443822080028) (lf 15235063971) (lf 15235063971)) (node (lf 1679499) (lf 639585916695986184) (lf 1679499) (lf 1679499)) (node (lf 69826438324327) (lf 127555966140476) (lf 69826438324327) (lf 69826438324327)) (lf 3162479))) (node (node (node (lf 11074084997) (lf 1008898684836642856) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 1117009267364134996) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869851) (lf 8117261023746805940236) (lf 6241869851) (lf 6241869851)) (lf 70926889492573)) (node (node (lf 114358739894408) (lf 1638539) (lf 114358739894408) (lf 114358739894408)) (node (lf 33539064422427) (lf 1117010368754810966) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 936826793187688462) (lf 1843297) (lf 1843297)) (lf 141304224555201)) (node (node (lf 121508719730843) (lf 1117002668952191000) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325151) (lf 1466410) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 7305757420083579682852) (lf 66527500755045) (lf 66527500755045)) (lf 3522871)) (node (node (lf 125906229469349) (lf 9298167905236374257692) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 8191047997842755108872) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 127557308317776) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 1409091) (lf 11208351879) (lf 11208351879)) (node (lf 1532083) (lf 9298167915131978907694) (lf 1532083) (lf 1532083)) (node (lf 68725718605853) (lf 7305757406889440149516) (lf 68725718605853) (lf 68725718605853)) (lf 141304224653533)) (node (node (lf 2080579607) (lf 1035945575126450262) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 123159530176596) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 8191246159524894654478) (lf 17248821471) (lf 17248821471)) (lf 3260681)) (node (node (lf 14966579351) (lf 774711505353768988) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 15570108467) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 9445723847825856102436) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195211)) (node (node (lf 15503515811) (lf 810742502201393192) (lf 15503515811) (lf 15503515811)) (node (lf 15101206733) (lf 891787497708011528) (lf 15101206733) (lf 15101206733)) (node (lf 7852433461) (lf 130857722298476) (lf 7852433461) (lf 7852433461)) (lf 878304192119652376)))) (node (node (node (node (lf 548871) (lf 878307490923020316) (lf 548871) (lf 548871)) (node (lf 128105521160329) (lf 125355600674856) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761367) (lf 8117504215927661133832) (lf 1761367) (lf 1761367)) (node (lf 8658034793) (lf 8781713142954398154832) (lf 8658034793) (lf 8658034793))) (node (node (lf 352267) (lf 1116999922052169780) (lf 352267) (lf 352267)) (node (lf 1564851) (lf 105565599039546) (lf 1564851) (lf 1564851)) (node (lf 8265136760400524181660) (lf 9445669791436188024844) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358756543)) (node (node (lf 85232590831888008332066826) (lf 1144040762276560998) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557073053) (lf 98415417835528) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681061) (lf 891797393312661530) (lf 130307497681061) (lf 130307497681061)) (lf 3244315)) (node (node (lf 15101075613) (lf 900818891990007836) (lf 15101075613) (lf 15101075613)) (node (lf 1044949476249747592) (lf 6936606350433440595976) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 1044949469739221034) (lf 139104127639725) (lf 139104127639725)) (lf 3391845))) (node (node (node (lf 1597579) (lf 878300893987373086) (lf 1597579) (lf 1597579)) (node (lf 129753983254668) (lf 109964049088576) (lf 129753983254668) (lf 129753983254668)) (node (lf 8120885273) (lf 7305550241306580729868) (lf 8120885273) (lf 8120885273)) (lf 16980599019)) (node (node (lf 9961593105864873598986) (lf 1035935129564659776) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12953526453) (lf 9298167925027583557696) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195735) (lf 8781343811501069385742) (lf 123710025195735) (lf 123710025195735)) (lf 70926889590849)) (node (node (lf 33537051025421) (lf 92369177608216) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 9529876494) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 8560226083593100328986) (lf 131407277777123) (lf 131407277777123)) (lf 3178801)) (node (node (lf 10773132748219717271556) (lf 9371810766343270563868) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1794187) (lf 7674485120582419595272) (lf 1794187) (lf 1794187)) (node (lf 13503516619794991923246) (lf 8117459208518689669180) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342703))) (node (node (node (lf 1006706695) (lf 107214062059566) (lf 1006706695) (lf 1006706695)) (node (lf 130853629116558) (lf 1144037462198173792) (lf 130853629116558) (lf 130853629116558)) (node (lf 14967087323) (lf 7674584201973245181964) (lf 14967087323) (lf 14967087323)) (lf 68726792364093)) (node (node (lf 14161207443) (lf 963886881576763476) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 1135030264822464608) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338129) (lf 7305757407988951777294) (lf 6510338129) (lf 6510338129)) (lf 1157564759124213952)) (node (node (lf 121508719730829) (lf 9150539907251877609496) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575613) (lf 13289021510) (lf 12953575613) (lf 12953575613)) (node (lf 1621361843598311464) (lf 122056797306916) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3195197)) (node (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302181903) (lf 9445426594857286320136) (lf 5302181903) (lf 5302181903)) (node (lf 2007219) (lf 122060555403356) (lf 2007219) (lf 2007219)) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 139651064365182) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094074917) (lf 900822192135553076) (lf 4094074917) (lf 4094074917)) (node (lf 68725718556701) (lf 114358605185036) (lf 68725718556701) (lf 68725718556701)) (lf 139104664527037)) (node (node (lf 10671546515) (lf 1026943873429831776) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977629) (lf 9150593984532266614870) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821457) (lf 9445624756539425865742) (lf 17248821457) (lf 17248821457)) (lf 3244301)) (node (node (lf 105014032031887) (lf 92369446043676) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027736550504384708614) (lf 16577822828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 1044938474622779434) (lf 7449976939) (lf 7449976939)) (lf 3244369)) (node (node (lf 8486285992611741450374) (lf 900822191330246696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102157552558725185994768402) (lf 1152996279987814408) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114357) (lf 8560226107782356140102) (lf 16712114357) (lf 16712114357)) (lf 963877532842246168)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963856091493089308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936279962468488) (lf 837765199745728558) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211661586583) (lf 8781587002582412951560) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 9445777921807710224476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1155085) (lf 878307492936286266) (lf 1155085) (lf 1155085)) (node (lf 1564823) (lf 123157785346106) (lf 1564823) (lf 1564823)) (node (lf 9298167940976408625308) (lf 8781641047976964751372) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445881521099734106302)) (node (node (lf 102815008792731) (lf 16913031292) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905971869) (lf 16577003528) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079461) (lf 8117414153830718210074) (lf 134706081079461) (lf 134706081079461)) (lf 3440927)) (node (node (lf 1843393) (lf 9297969746852769595420) (lf 1843393) (lf 1843393)) (node (lf 745551) (lf 8117197971152999383048) (lf 745551) (lf 745551)) (node (lf 139104127393965) (lf 1044956066809085994) (lf 139104127393965) (lf 139104127393965)) (lf 3506535))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 1135012670757371968) (lf 3154468903) (lf 3154468903)) (node (lf 8120967193) (lf 8559928838321111941132) (lf 8120967193) (lf 8120967193)) (lf 17114816731)) (node (node (lf 1171597) (lf 1116999922857476160) (lf 1171597) (lf 1171597)) (node (lf 12953526441) (lf 138551351017536) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 90169483231246) (lf 140202699612375) (lf 140202699612375)) (lf 14167680481138641207360)) (node (node (lf 6241361933) (lf 1116987275789402136) (lf 6241361933) (lf 6241361933)) (node (lf 12953575599) (lf 12013748250) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 9445723842328297963546) (lf 131407143526599) (lf 131407143526599)) (lf 3309873)) (node (node (lf 99517145063587) (lf 1135017067730141212) (lf 99517145063587) (lf 99517145063587)) (node (lf 15906513101) (lf 8781289765007005958152) (lf 15906513101) (lf 15906513101)) (node (lf 140203773485231) (lf 120959567364166) (lf 140203773485231) (lf 140203773485231)) (lf 3252619))) (node (node (node (lf 1543626759) (lf 105564660129856) (lf 1543626759) (lf 1543626759)) (node (lf 20401471528) (lf 1144050656337707128) (lf 20401471528) (lf 20401471528)) (node (lf 14967070931) (lf 891789696731267084) (lf 14967070931) (lf 14967070931)) (lf 141304224768221)) (node (node (lf 5704687635) (lf 1035944475614822484) (lf 5704687635) (lf 5704687635)) (node (lf 855787295844221082) (lf 15436677222) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838173) (lf 114358739402766) (lf 8657838173) (lf 8657838173)) (lf 3195139)) (node (node (lf 52228882915343) (lf 9150593950447406153752) (lf 52228882915343) (lf 52228882915343)) (node (lf 17248559293) (lf 13959618640) (lf 17248559293) (lf 17248559293)) (node (lf 136904835915977) (lf 140748495257636) (lf 136904835915977) (lf 136904835915977)) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 9372080982320913285148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 7305649318299359805448) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 140752253354076) (lf 2056371) (lf 2056371)) (lf 3309953))) (node (node (node (lf 1188972292462395396) (lf 11678081070) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 134702859460773) (lf 8265006135112823734324) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492372788973043740) (lf 129751768203276) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513900345131196)) (node (node (lf 14429642887) (lf 15033983072) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696767516) (lf 139653010145376) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6913024035) (lf 8707800029585975410702) (lf 6913024035) (lf 6913024035)) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 837764099160358940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127007083520135) (lf 17181335680) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726115) (lf 14898937898) (lf 15906726115) (lf 15906726115)) (lf 3342675)) (node (node (lf 2751766537) (lf 954873083440300072) (lf 2751766537) (lf 2751766537)) (node (lf 14698602707) (lf 8560136001704948105224) (lf 14698602707) (lf 14698602707)) (node (lf 16443547861) (lf 8781641079862801956934) (lf 16443547861) (lf 16443547861)) (lf 1035935126880305176))))) (node (node (node (node (node (lf 90117) (lf 1144021517937393688) (lf 90117) (lf 90117)) (node (lf 7046766601) (lf 116559507521576) (lf 7046766601) (lf 7046766601)) (node (lf 761941) (lf 127552476479496) (lf 761941) (lf 761941)) (node (lf 1040503) (lf 8191345275000580702288) (lf 1040503) (lf 1040503))) (node (node (lf 13490135177) (lf 878307492533633076) (lf 13490135177) (lf 13490135177)) (node (lf 1098981675319574692) (lf 1144024268595511348) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709890928845) (lf 8191246158425383026700) (lf 123709890928845) (lf 123709890928845)) (lf 70927023726687)) (node (node (lf 204809) (lf 1144037463741677664) (lf 204809) (lf 204809)) (node (lf 103916399665325) (lf 136354743648356) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 9445732842930482954254) (lf 1876069) (lf 1876069)) (lf 3326223)) (node (node (lf 1581215) (lf 11544002588) (lf 1581215) (lf 1581215)) (node (lf 1035945575395639430) (lf 1044949474772582480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 936857579513495594) (lf 1941613) (lf 1941613)) (lf 3277149))) (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (node (lf 10994736881380117200906) (lf 1008905284121002036) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553853078) (lf 9445723832432693313544) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1121531563521933496)) (node (node (lf 10537246853) (lf 13087752250) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361316282518) (lf 1117002671636545600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451415) (lf 9445732841830971326476) (lf 69825364451415) (lf 69825364451415)) (lf 70927023841401)) (node (node (lf 8043618172539944263818) (lf 1144050654123114616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401632412) (lf 9395658764) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021611172) (lf 127553684439066) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3309861)) (node (node (lf 6644129827) (lf 9297996768450533867548) (lf 6644129827) (lf 6644129827)) (node (lf 1679555) (lf 9445363544462503018504) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 114361826410556) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244397))) (node (node (node (lf 106501) (lf 954855489308098600) (lf 106501) (lf 106501)) (node (lf 7449468943) (lf 136352865026168) (lf 7449468943) (lf 7449468943)) (node (lf 1549304248956256280) (lf 84671790792716) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2072701)) (node (node (lf 14026907785) (lf 116561655914580) (lf 14026907785) (lf 14026907785)) (node (lf 16711622809) (lf 1144030867007455316) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479582) (lf 846754799298101262) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304358772929)) (node (node (lf 12684861595) (lf 963880281621315608) (lf 12684861595) (lf 12684861595)) (node (lf 17114325179) (lf 1112497970618089508) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 1062939679261016100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408183)) (node (node (lf 99517413531813) (lf 9371909845535072895004) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062970472298815628) (lf 84671522357256) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139654017630382) (lf 140750776959046) (lf 139654017630382) (lf 139654017630382)) (lf 3539321))) (node (node (node (lf 11208302727) (lf 123158389948512) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 116559910174766) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 1071933684510441484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719085)) (node (node (lf 10182981046451145162756) (lf 1144030866671910996) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1548349) (lf 1144052857240010876) (lf 1548349) (lf 1548349)) (node (lf 15101321437) (lf 130851414065166) (lf 15101321437) (lf 15101321437)) (lf 3178761)) (node (node (lf 12819095707) (lf 8264852999531353325596) (lf 12819095707) (lf 12819095707)) (node (lf 1630403) (lf 14899634270) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 8117504231320823922724) (lf 136904835670185) (lf 136904835670185)) (lf 3260743)) (node (node (lf 6912598055) (lf 9150593953745941037086) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 9445471630853560107016) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131109) (lf 129757942218856) (lf 8121131109) (lf 8121131109)) (lf 107213927677976)))) (node (node (node (node (lf 90119) (lf 878300893853155356) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 123156577386536) (lf 101716168319113) (lf 101716168319113)) (node (lf 16376307922) (lf 8117459179931387346952) (lf 16376307922) (lf 16376307922)) (node (lf 2023655) (lf 8560289163674697580624) (lf 2023655) (lf 2023655))) (node (node (lf 106507) (lf 1035935128759353396) (lf 106507) (lf 106507)) (node (lf 1515687) (lf 136351522422836) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 8117504218126684389388) (lf 139103322218653) (lf 139103322218653)) (lf 141304358985951)) (node (node (lf 101165338640520) (lf 15436636262) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557138605) (lf 139654889193596) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604255219359170596) (lf 90170288537626) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3326229)) (node (node (lf 15100780697) (lf 95667980976156) (lf 15100780697) (lf 15100780697)) (node (lf 128107132035209) (lf 5239505895649074839560) (lf 128107132035209) (lf 128107132035209)) (node (lf 200119438647396) (lf 1153030364848504874) (lf 200119438647396) (lf 200119438647396)) (lf 3318163))) (node (node (node (lf 1597575) (lf 1135014318951071772) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 109963646435386) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167513) (lf 9445777875628221857800) (lf 5839167513) (lf 5839167513)) (lf 8389615675)) (node (node (lf 9961448981879698046982) (lf 963877535526600768) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362543129) (lf 8486511185782886891584) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 84671925010446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808577)) (node (node (lf 1946378253) (lf 7084252369413516525592) (lf 1946378253) (lf 1946378253)) (node (lf 4362592303) (lf 1112510063635562508) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563847118798886) (lf 7674737332057157451802) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309867)) (node (node (lf 15235080355) (lf 105563585773596) (lf 15235080355) (lf 15235080355)) (node (lf 1794243) (lf 6936615357632695353352) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 129754989428796) (lf 69826438291503) (lf 69826438291503)) (lf 3211631))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (node (lf 131404458745999) (lf 15033794656) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087635) (lf 8191048000041778364428) (lf 6376087635) (lf 6376087635)) (lf 70926889492541)) (node (node (lf 1204243) (lf 1638595) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1144031966519083094) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338141) (lf 990869989521440782) (lf 6510338141) (lf 6510338141)) (lf 1157564759124410592)) (node (node (lf 12684861581) (lf 1144024266716463128) (lf 12684861581) (lf 12684861581)) (node (lf 1581121) (lf 114361222430762) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 108862657576996) (lf 57731273498665) (lf 57731273498665)) (lf 3359035)) (node (node (lf 125905424130181) (lf 9371954881531346681884) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465167) (lf 8559982879317617229832) (lf 5436465167) (lf 5436465167)) (node (lf 2056437) (lf 129756331606096) (lf 2056437) (lf 2056437)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1597612) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 9371954891426951331886) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 8117414146134136815628) (lf 68725987057749) (lf 68725987057749)) (lf 141304224653501)) (node (node (lf 5838725143) (lf 14362435670) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504349) (lf 9150593983432754987092) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474257) (lf 8560181040999756775438) (lf 141302345474257) (lf 141302345474257)) (lf 3326217)) (node (node (lf 12819095695) (lf 900812294920142876) (lf 12819095695) (lf 12819095695)) (node (lf 12027736550504854511682) (lf 15570722920) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129196200) (lf 8781650068370359042084) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342667)) (node (node (lf 11745419399) (lf 109962706878504) (lf 11745419399) (lf 11745419399)) (node (lf 15101206729) (lf 936823494652805128) (lf 15101206729) (lf 15101206729)) (node (lf 16980582645) (lf 140753327095916) (lf 16980582645) (lf 16980582645)) (lf 878307490654584856)))) (node (node (node (node (lf 286739) (lf 109961632899100) (lf 286739) (lf 286739)) (node (lf 828755251310133384) (lf 126455112319016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6376054855) (lf 8191291192222633558024) (lf 6376054855) (lf 6376054855)) (node (lf 113643749955258445950943288) (lf 8560289170271767347292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1155211) (lf 1135014320561684532) (lf 1155211) (lf 1155211)) (node (lf 1466535) (lf 13423296570) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344028) (lf 8191345237617185357836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 140204578824415)) (node (node (lf 85232590957989897477251082) (lf 16644137080) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139101174472877) (lf 846775145363636232) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081112293) (lf 936833390257455130) (lf 134706081112293) (lf 134706081112293)) (lf 3277083)) (node (node (lf 1581209) (lf 8264952078723155656732) (lf 1581209) (lf 1581209)) (node (lf 127556839325832) (lf 76974940848136) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590605) (lf 1062963868517138474) (lf 139104127590605) (lf 139104127590605)) (lf 3457381))) (node (node (node (lf 1335443) (lf 954870333990141982) (lf 1335443) (lf 1335443)) (node (lf 129754989961356) (lf 1008911881190768704) (lf 129754989961356) (lf 129754989961356)) (node (lf 8120967253) (lf 7674485122781442850828) (lf 8120967253) (lf 8120967253)) (lf 16980599003)) (node (node (lf 11745222791) (lf 12886040640) (lf 11745222791) (lf 11745222791)) (node (lf 12416622761) (lf 9371954901322555981888) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 9445426598155821203470) (lf 140202833862875) (lf 140202833862875)) (lf 70926889394241)) (node (node (lf 51129237069837) (lf 109962706747416) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 12013649934) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 8707800036183045177370) (lf 131407277777095) (lf 131407277777095)) (lf 3211569)) (node (node (lf 10773348921001831055364) (lf 954873082634993692) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925259) (lf 8190993954647226564616) (lf 1925259) (lf 1925259)) (node (lf 13503584176538449985582) (lf 8560181066288524214332) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3482023))) (node (node (node (lf 1543577607) (lf 107214464712756) (lf 1543577607) (lf 1543577607)) (node (lf 130854635823246) (lf 16644407416) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832853203) (lf 8117306059743079727116) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658419772)) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 14161240211) (lf 14161240211)) (node (lf 138001528627387) (lf 1144037464077221984) (lf 138001528627387) (lf 138001528627387)) (node (lf 8657838175) (lf 8560136005003482988558) (lf 8657838175) (lf 8657838175)) (lf 1157564758855778496)) (node (node (lf 990895282651873420) (lf 8265105198911463276568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17248559295) (lf 16577511494) (lf 17248559295) (lf 17248559295)) (node (lf 136904835916005) (lf 127554355527716) (lf 136904835916005) (lf 136904835916005)) (lf 3350935)) (node (node (lf 125906229436549) (lf 138548935098396) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 738665108498317320) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 127558113624156) (lf 2056439) (lf 2056439)) (lf 3383707))) (node (node (node (lf 1122313) (lf 878304193596047406) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 8264979113515059462196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861204) (lf 120955675049996) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664395965)) (node (node (lf 14429642899) (lf 1035951072684589152) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 126458870415456) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942032) (lf 8117504219226196017166) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260685)) (node (node (lf 122606218076303) (lf 9297915703657241051164) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217821735768159698950) (lf 15973376110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 13288128554) (lf 7315742763) (lf 7315742763)) (lf 3260753)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 103363220307976) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 9445669823322025230406) (lf 16980549861) (lf 16980549861)) (lf 1008889888743620632)))) (node (node (node (node (lf 1106053) (lf 1008892087766876188) (lf 1106053) (lf 1106053)) (node (lf 1044936279962452104) (lf 11678351406) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122609976533143) (lf 9445669789237164769288) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185273) (lf 9445777922907221852254) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1206980094170578948) (lf 954870335869190202) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023615) (lf 9298167921729048674362) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 9445723834631716569100) (lf 1826911) (lf 1826911)) (lf 9445881521099733975230)) (node (node (lf 102814874558611) (lf 17046790270) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100905906333) (lf 936823494652878856) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099008067021611234) (lf 108861986488346) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3490079)) (node (node (lf 1008911880251736216) (lf 7084387479601361141788) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 876623) (lf 8190984947447971807240) (lf 876623) (lf 876623)) (node (lf 1135037413930598604) (lf 1062970465587003434) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539303))) (node (node (node (lf 1089541) (lf 1144021518340046878) (lf 1089541) (lf 1089541)) (node (lf 3154468879) (lf 1144019870012129344) (lf 3154468879) (lf 3154468879)) (node (lf 1549304248956272724) (lf 8707502790911056789516) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17114816699)) (node (node (lf 1171593) (lf 1135012668542779456) (lf 1171593) (lf 1171593)) (node (lf 12953526425) (lf 139650862661696) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612319) (lf 7305649321597894688782) (lf 140202699612319) (lf 140202699612319)) (lf 141304359002361)) (node (node (lf 6241624093) (lf 7084360455804573614104) (lf 6241624093) (lf 6241624093)) (node (lf 12953575583) (lf 16577151002) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 9445777885523826507802) (lf 131407143297191) (lf 131407143297191)) (lf 3326257)) (node (node (lf 125905424130211) (lf 1144024266984898588) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027432077) (lf 9445372551661757775880) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452463) (lf 122059079008326) (lf 140203773452463) (lf 140203773452463)) (lf 3375481))) (node (node (node (lf 2617368583) (lf 107215270019136) (lf 2617368583) (lf 2617368583)) (node (lf 20401618990) (lf 1144052855360962684) (lf 20401618990) (lf 20401618990)) (node (lf 16846151899) (lf 936825693676060684) (lf 16846151899) (lf 16846151899)) (lf 141304224768189)) (node (node (lf 3557007385) (lf 14228217940) (lf 3557007385) (lf 3557007385)) (node (lf 1126004373065261234) (lf 16644636792) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010313297) (lf 120955809267726) (lf 70925010313297) (lf 70925010313297)) (lf 3227907)) (node (node (lf 10551960982613777399830) (lf 774706007795548188) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559289) (lf 16577593424) (lf 17248559289) (lf 17248559289)) (node (lf 128108608430249) (lf 8117459195324550135844) (lf 128108608430249) (lf 128108608430249)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 8264898036627138740254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184724396580942) (lf 7674584199774221926408) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859795) (lf 127558247841886) (lf 1859795) (lf 1859795)) (lf 702645114081869848))) (node (node (node (lf 9740061028098481635332) (lf 11677491246) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 846777897163571364) (lf 105565196386356) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839492374438441811996) (lf 130851279847436) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345000124)) (node (node (lf 7895918115861830975622) (lf 1117015862219309152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11658900736126696718364) (lf 9298276029010826690656) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15504023779) (lf 8781587005880947834894) (lf 15504023779) (lf 15504023779)) (lf 3211535)) (node (node (lf 1302685) (lf 864785696924631068) (lf 1302685) (lf 1302685)) (node (lf 127008023044231) (lf 17181892736) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 15570108458) (lf 16846266603) (lf 16846266603)) (lf 3227993)) (node (node (lf 7046766629) (lf 13423149096) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 108860778528776) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 9445723866517553774662) (lf 16443547829) (lf 16443547829)) (lf 10201686040))))) (node (node (node (node (node (lf 155653) (lf 94568470110236) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 9298113868637915480104) (lf 92919941079177) (lf 92919941079177)) (node (lf 134155184283858) (lf 129751499767816) (lf 134155184283858) (lf 134155184283858)) (node (lf 974951) (lf 8560280156475442823248) (lf 974951) (lf 974951))) (node (node (lf 13490266249) (lf 954870335466537012) (lf 13490266249) (lf 13490266249)) (node (lf 93696104730989123072213014) (lf 116560312827956) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 8560181039900245147660) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711704186634747966)) (node (node (lf 466969) (lf 15302418532) (lf 466969) (lf 466969)) (node (lf 103916399665309) (lf 136354877866086) (lf 103916399665309) (lf 103916399665309)) (node (lf 57731139264549) (lf 9445777878926756741134) (lf 57731139264549) (lf 57731139264549)) (lf 3195157)) (node (node (lf 1843359) (lf 1116987276057837596) (lf 1843359) (lf 1843359)) (node (lf 128107132035271) (lf 999920069864292403) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639378441399517284) (lf 990900775847247914) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342685))) (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 12081004596) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 8560289124092278980616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315186360)) (node (node (lf 11611119757) (lf 1135009370007896122) (lf 11611119757) (lf 11611119757)) (node (lf 1515577) (lf 1144024269400817728) (lf 1515577) (lf 1515577)) (node (lf 69825364451359) (lf 9445777877827245113356) (lf 69825364451359) (lf 69825364451359)) (lf 70927023841377)) (node (node (lf 8043618171440365453450) (lf 1144050657881211000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298010295745849426076) (lf 12013633548) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 129752707727386) (lf 1892455) (lf 1892455)) (lf 3326245)) (node (node (lf 87650737709102135901454371) (lf 900825489059872796) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1794253) (lf 5682236760618164142088) (lf 1794253) (lf 1794253)) (node (lf 1135037413527748780) (lf 120958896275516) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3309933))) (node (node (node (lf 2483134469) (lf 954870334661230632) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 139651399909502) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794139) (lf 7305604284502109274124) (lf 1794139) (lf 1794139)) (lf 70926889607277)) (node (node (lf 1712269) (lf 117661167542358) (lf 1712269) (lf 1712269)) (node (lf 9150449853405299277976) (lf 1008923977697722454) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621446814) (lf 9529802766) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224751841)) (node (node (lf 14832345243) (lf 1008916277895102488) (lf 14832345243) (lf 14832345243)) (node (lf 12819226783) (lf 936847139790258212) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 1071946878649974820) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567)) (node (node (lf 95119098552453) (lf 123155772080156) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436465223) (lf 7674539163777948139528) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983726) (lf 120960238452816) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 125357413204068) (lf 13355786375) (lf 13355786375)) (node (lf 417811) (lf 123156980039726) (lf 417811) (lf 417811)) (node (lf 1810525) (lf 1152998479011069964) (lf 1810525) (lf 1810525)) (lf 141304224719069)) (node (node (lf 10182981059645553131524) (lf 1008923977362178134) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 35738222026805) (lf 8265105231896812109908) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490641) (lf 140747018862606) (lf 141302345490641) (lf 141302345490641)) (lf 3211529)) (node (node (lf 14966579355) (lf 9297870667660967264284) (lf 14966579355) (lf 14966579355)) (node (lf 1728707) (lf 14899142750) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 8191291207615796346916) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342663)) (node (node (lf 11745435815) (lf 9298167906335885885470) (lf 11745435815) (lf 11745435815)) (node (lf 22549364817) (lf 846751500763217928) (lf 22549364817) (lf 22549364817)) (node (lf 8121131061) (lf 130857453863016) (lf 8121131061) (lf 8121131061)) (lf 783709907374686232)))) (node (node (node (node (lf 155655) (lf 837755301926486044) (lf 155655) (lf 155655)) (node (lf 128105521160357) (lf 9298167911833444024360) (lf 128105521160357) (lf 128105521160357)) (node (lf 134155184283858) (lf 8191246156226359771144) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023639) (lf 9445732879214366670928) (lf 2023639) (lf 2023639))) (node (node (lf 122891) (lf 12080734260) (lf 122891) (lf 122891)) (node (lf 1515671) (lf 138550545711156) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 8191291194421656813580) (lf 139103053717661) (lf 139103053717661)) (lf 141304358887647)) (node (node (lf 32437673631771) (lf 1117019164512288870) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138589) (lf 806229004821676040) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132963) (lf 7305649328194964455450) (lf 130307766132963) (lf 130307766132963)) (lf 3162395)) (node (node (lf 1581213) (lf 6862999529118679597084) (lf 1581213) (lf 1581213)) (node (lf 127557309112518) (lf 5682227753418909384712) (lf 127557309112518) (lf 127557309112518)) (node (lf 139104127639781) (lf 990906273405468714) (lf 139104127639781) (lf 139104127639781)) (lf 3514795))) (node (node (node (lf 1204363) (lf 783713205909569566) (lf 1204363) (lf 1204363)) (node (lf 103365704188044) (lf 12483657786) (lf 103365704188044) (lf 103365704188044)) (node (lf 8120967255) (lf 5682236762817187397644) (lf 8120967255) (lf 8120967255)) (lf 8523833435)) (node (node (lf 9961593097067773902854) (lf 1008911878976176192) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8120705081) (lf 123158187999296) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 7305604285601620901902) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023611969)) (node (node (lf 4093878299) (lf 85772107743256) (lf 4093878299) (lf 4093878299)) (node (lf 4362592287) (lf 999876089398845452) (lf 4362592287) (lf 4362592287)) (node (lf 108203214755541699262988326) (lf 8560181047596826542106) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326251)) (node (node (lf 1351717) (lf 9150449837458353291292) (lf 1351717) (lf 1351717)) (node (lf 1925315) (lf 78074452492296) (lf 1925315) (lf 1925315)) (node (lf 13503584176538450182222) (lf 130854501072956) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3285391))) (node (node (node (lf 90169349832837) (lf 1116985075893731368) (lf 90169349832837) (lf 90169349832837)) (node (lf 104465350049934) (lf 1117015864433901664) (lf 104465350049934) (lf 104465350049934)) (node (lf 8255168603) (lf 9445426597056309575692) (lf 8255168603) (lf 8255168603)) (lf 70926889361469)) (node (node (lf 221203) (lf 138551888470140) (lf 221203) (lf 221203)) (node (lf 67623924883483) (lf 15034024032) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332690051153) (lf 999877188910399502) (lf 53332690051153) (lf 53332690051153)) (lf 1157564759124410560)) (node (node (lf 14832345229) (lf 7896161310237346398232) (lf 14832345229) (lf 14832345229)) (node (lf 8657575997) (lf 12617932860) (lf 8657575997) (lf 8657575997)) (node (lf 66527500754985) (lf 114360215797796) (lf 66527500754985) (lf 66527500754985)) (lf 3506491)) (node (node (lf 99517413499013) (lf 125354795368476) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989319) (lf 8707556831907562078216) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 130855843250256) (lf 2007267) (lf 2007267)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 136352529481848) (lf 13355901063) (lf 13355901063)) (node (lf 1466515) (lf 136351119769646) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 8560136003903971360780) (lf 53332555767837) (lf 53332555767837)) (lf 141304224522429)) (node (node (lf 10268893331) (lf 14362894422) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860085) (lf 9298276022413756923988) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305041) (lf 8707754993589701623822) (lf 15101305041) (lf 15101305041)) (lf 3178765)) (node (node (lf 14966579343) (lf 7822176177757792567324) (lf 14966579343) (lf 14966579343)) (node (lf 12027664488512300269574) (lf 16577790056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020815994978472) (lf 12616957994) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178833)) (node (node (lf 15503581351) (lf 11544100904) (lf 15503581351) (lf 15503581351)) (node (lf 123159329734856) (lf 999873890375516168) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712114405) (lf 140753461313646) (lf 16712114405) (lf 16712114405)) (lf 109964250251288)))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 548883) (lf 548883)) (node (lf 1044936279962468516) (lf 136350717116456) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976631495) (lf 8560226073697495678984) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956283625) (lf 8781650099156684619868) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1171595) (lf 1144021519816441908) (lf 1171595) (lf 1171595)) (node (lf 1466519) (lf 1135017069743407162) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811278492) (lf 8560280119092047478796) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 140203773386943)) (node (node (lf 85232590957988797898440714) (lf 16644595832) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103915996946589) (lf 9127223304) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132901) (lf 103364428267546) (lf 130307766132901) (lf 130307766132901)) (lf 3293467)) (node (node (lf 1843353) (lf 98966515908636) (lf 1843353) (lf 1843353)) (node (lf 1044949476249747592) (lf 7305541231908302716936) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590573) (lf 1071971067906097194) (lf 139104127590573) (lf 139104127590573)) (lf 3359079))) (node (node (node (lf 1597587) (lf 963877533244899358) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 12886310976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510256153) (lf 8117206980551277395980) (lf 6510256153) (lf 6510256153)) (lf 16980598971)) (node (node (lf 11745353871) (lf 13087801408) (lf 11745353871) (lf 11745353871)) (node (lf 12416622745) (lf 125357211287616) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 738668407033200654) (lf 140202833862871) (lf 140202833862871)) (lf 70926620958785)) (node (node (lf 51131384569883) (lf 954857689203769368) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341871) (lf 9530433550) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 8191345245313766752282) (lf 131407277777063) (lf 131407277777063)) (lf 3244337)) (node (node (lf 88255274414891845003001860) (lf 1008916278163537948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053962173263921290) (lf 8559928836122088685576) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 13503584176538181550126) (lf 8560280145480326545468) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359091))) (node (node (node (lf 2617319431) (lf 102266125246522) (lf 2617319431) (lf 2617319431)) (node (lf 4362461225) (lf 17047060606) (lf 4362461225) (lf 4362461225)) (node (lf 16846135515) (lf 8191093036038052151308) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658288700)) (node (node (lf 945853788618670227) (lf 1008922877850550356) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138001394393243) (lf 15302459492) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329681) (lf 8781496933888400261134) (lf 70925010329681) (lf 70925010329681)) (lf 1157563659344150720)) (node (node (lf 1302559) (lf 9150548914451132366872) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 13959299123) (lf 12953559225) (lf 12953559225)) (node (lf 128108608659657) (lf 129753378816036) (lf 128108608659657) (lf 128108608659657)) (lf 3375425)) (node (node (lf 6641602578041397330052) (lf 9298275991627431346204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989263) (lf 6936714436824497684488) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 129757136912476) (lf 2056419) (lf 2056419)) (lf 3441023))) (node (node (node (lf 9740061028098481635332) (lf 963865987097739310) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839366271999406669852) (lf 122055186694156) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104127525053)) (node (node (lf 10671546503) (lf 15033524320) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311901) (lf 136354475212896) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 8191291195521168441358) (lf 6913040483) (lf 6913040483)) (lf 3293453)) (node (node (lf 122606218043535) (lf 783720903631814684) (lf 122606218043535) (lf 122606218043535)) (node (lf 127008023060679) (lf 15972884590) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 13959299114) (lf 7449960491) (lf 7449960491)) (lf 3293521)) (node (node (lf 2751782949) (lf 8265006128515753967656) (lf 2751782949) (lf 2751782949)) (node (lf 14698586323) (lf 7305757404690416893960) (lf 14698586323) (lf 14698586323)) (node (lf 16980549845) (lf 8191345269503022563398) (lf 16980549845) (lf 16980549845)) (lf 1008913529116033048)))) (node (node (node (node (lf 1138821) (lf 1008913529384468508) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 837768498280611892) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1108007568553951430) (lf 8191345235418162102280) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315284712)) (node (node (lf 147335430619140) (lf 1008913531397734458) (lf 147335430619140) (lf 147335430619140)) (node (lf 1368215) (lf 136351925076026) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 8560289126291302236172) (lf 69825498701911) (lf 69825498701911)) (lf 9445881518900173848766)) (node (node (lf 120407060603027) (lf 17047249022) (lf 120407060603027) (lf 120407060603027)) (node (lf 7084401006900703232156) (lf 936823497270362120) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1062977070778040484) (lf 114359544709146) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457315)) (node (node (lf 1335331) (lf 900822190524940316) (lf 1335331) (lf 1335331)) (node (lf 647179) (lf 8559919828922833928200) (lf 647179) (lf 647179)) (node (lf 1135037413930598572) (lf 1153043558988234794) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309929))) (node (node (node (lf 872488965) (lf 107213927809064) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 116561655726164) (lf 7449468971) (lf 7449468971)) (node (lf 1549291054145634328) (lf 8781289767206029213708) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16846250171)) (node (node (lf 14026924169) (lf 1135014321366990912) (lf 14026924169) (lf 14026924169)) (node (lf 16711688377) (lf 1008922878186094676) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 7674584203072756809742) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002337)) (node (node (lf 51131384569869) (lf 98966247473176) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114341567) (lf 936847139119169562) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 11006197796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391797)) (node (node (lf 99517413499043) (lf 116558702215196) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906611405) (lf 6051225685288554807304) (lf 15906611405) (lf 15906611405)) (node (lf 139654017663206) (lf 127556637229126) (lf 139654017663206) (lf 139654017663206)) (lf 3408249))) (node (node (node (lf 4764852231) (lf 13423181963) (lf 4764852231) (lf 4764852231)) (node (lf 20401618984) (lf 102266258800686) (lf 20401618984) (lf 20401618984)) (node (lf 14967070875) (lf 990868890009813004) (lf 14967070875) (lf 14967070875)) (lf 139105067180253)) (node (node (lf 5704491033) (lf 14228676692) (lf 5704491033) (lf 5704491033)) (node (lf 9224227824150620029082) (lf 16913072252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838161) (lf 122055320911886) (lf 8657838161) (lf 8657838161)) (lf 3318163)) (node (node (lf 10551960982613777367054) (lf 6420178592157042720796) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231151800) (lf 14765416540) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835899593) (lf 8191246171619522560036) (lf 136904835899593) (lf 136904835899593)) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 95668115193886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 184724396580942) (lf 8117306057544056471560) (lf 184724396580942) (lf 184724396580942)) (node (lf 1728691) (lf 129757271130206) (lf 1728691) (lf 1728691)) (lf 878287699444989976))) (node (node (node (lf 1188972293469052932) (lf 13087653934) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 9002857885867424759972) (lf 1008916279774150708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218715) (lf 140746884644876) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513899808129212)) (node (node (lf 1253401) (lf 1117015865977405536) (lf 1253401) (lf 1253401)) (node (lf 106115557187765) (lf 9372063005305799114848) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772475619) (lf 8191345238716696985614) (lf 15772475619) (lf 15772475619)) (lf 3244303)) (node (node (lf 12953313437) (lf 109962706780188) (lf 12953313437) (lf 12953313437)) (node (lf 1035945575462789314) (lf 936857586157355078) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943843) (lf 15838576682) (lf 16040943843) (lf 16040943843)) (lf 3277145)) (node (node (lf 31338833158153) (lf 1135017068535447592) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698569875) (lf 114358336749576) (lf 14698569875) (lf 14698569875)) (node (lf 16443416757) (lf 8560289158177139441734) (lf 16443416757) (lf 16443416757)) (lf 13087473688))))) (node (node (node (node (node (lf 286725) (lf 878297595318222876) (lf 286725) (lf 286725)) (node (lf 128104447402149) (lf 8412724196293774934056) (lf 128104447402149) (lf 128104447402149)) (node (lf 14765695186) (lf 130851011411976) (lf 14765695186) (lf 14765695186)) (node (lf 2040055) (lf 8781641085360360095824) (lf 2040055) (lf 2040055))) (node (node (lf 110512261243017) (lf 963877534721294388) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515699) (lf 123157382692916) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 8781541968785162420236) (lf 123709890928797) (lf 123709890928797)) (lf 115457138711704186634616894)) (node (node (lf 10268893321) (lf 1117018065000661092) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021045) (lf 138555109113976) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328745951333) (lf 9445804900524521013262) (lf 64328745951333) (lf 64328745951333)) (lf 3227925)) (node (node (lf 15101075615) (lf 1135001674567352348) (lf 15101075615) (lf 15101075615)) (node (lf 114912455614601) (lf 999920071542030428) (lf 114912455614601) (lf 114912455614601)) (node (lf 200118431989860) (lf 999907975236206634) (lf 200118431989860) (lf 200118431989860)) (lf 3162463))) (node (node (node (lf 1204359) (lf 1116999920441557020) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 1135006073687605300) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272597) (lf 8707863076682223829000) (lf 6510272597) (lf 6510272597)) (lf 2056315)) (node (node (lf 7527046286980775231620) (lf 1144021520219095098) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639541) (lf 116561118134336) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 9445804899425009385484) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841345)) (node (node (lf 8043618172539877081226) (lf 1144052853146370172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808193998979228) (lf 16577036300) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029942616135) (lf 130852219371546) (lf 61029942616135) (lf 61029942616135)) (lf 3162411)) (node (node (lf 11208532131) (lf 7822284264148849655836) (lf 11208532131) (lf 11208532131)) (node (lf 1925325) (lf 6051171642093026263048) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 122058407919676) (lf 1957999) (lf 1957999)) (lf 3342701))) (node (node (node (lf 303109) (lf 963877533915988008) (lf 303109) (lf 303109)) (node (lf 91277957943849737030778894) (lf 1008922876307046484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6376104027) (lf 7674539165976971395084) (lf 6376104027) (lf 6376104027)) (lf 70926889558125)) (node (node (lf 1712265) (lf 123158725681248) (lf 1712265) (lf 1712265)) (node (lf 1531963) (lf 14362935382) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088606) (lf 891790796242894862) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224751809)) (node (node (lf 121506572230797) (lf 13423018008) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 1112503468176310308) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 103365099356196) (lf 1908841) (lf 1908841)) (lf 3473719)) (node (node (lf 125905692598437) (lf 9150593952646429409308) (lf 125905692598437) (lf 125905692598437)) (node (lf 6376005711) (lf 8117261021547782684680) (lf 6376005711) (lf 6376005711)) (node (lf 1007715) (lf 122059750096976) (lf 1007715) (lf 1007715)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 1409163) (lf 10134610055) (lf 10134610055)) (node (lf 1482931) (lf 9150593962542034059310) (lf 1482931) (lf 1482931)) (node (lf 51133398294557) (lf 103363488743436) (lf 51133398294557) (lf 51133398294557)) (lf 141304224719037)) (node (node (lf 1237015) (lf 1026938375871692886) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 9150548947436481200212) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321425) (lf 8117459183229922230286) (lf 15101321425) (lf 15101321425)) (lf 3227913)) (node (node (lf 10671546511) (lf 9371657643955939688476) (lf 10671546511) (lf 10671546511)) (node (lf 1859779) (lf 16577708126) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425576) (lf 8191345250811324891172) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162443)) (node (node (lf 15503532199) (lf 9371954882630858309662) (lf 15503532199) (lf 15503532199)) (node (lf 14027432137) (lf 9127149576) (lf 14027432137) (lf 14027432137)) (node (lf 8389566565) (lf 140753058660456) (lf 8389566565) (lf 8389566565)) (lf 878300893584719896)))) (node (node (node (node (lf 286727) (lf 864776899690758172) (lf 286727) (lf 286727)) (node (lf 128104447385737) (lf 9371954888128416448552) (lf 128104447385737) (lf 128104447385737)) (node (lf 16376365269) (lf 8560181037701221892104) (lf 16376365269) (lf 16376365269)) (node (lf 2039929) (lf 9445777915210640457808) (lf 2039929) (lf 2039929))) (node (node (lf 221195) (lf 13087703092) (lf 221195) (lf 221195)) (node (lf 2023609) (lf 8265006138411358617658) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811344076) (lf 8560226075896518934540) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358887615)) (node (node (lf 85231410240267290920763402) (lf 1135033563021803622) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139101174472885) (lf 1112473779482869768) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425509) (lf 10335109146) (lf 128108474425509) (lf 128108474425509)) (lf 3195163)) (node (node (lf 1843357) (lf 7084360458003596869660) (lf 1843357) (lf 1843357)) (node (lf 114362699792520) (lf 630578717441228808) (lf 114362699792520) (lf 114362699792520)) (node (lf 130307900350637) (lf 999913472794427434) (lf 130307900350637) (lf 130307900350637)) (lf 3375461))) (node (node (node (lf 1335435) (lf 878297595452440606) (lf 1335435) (lf 1335435)) (node (lf 129754989961380) (lf 1135009372222488634) (lf 129754989961380) (lf 129754989961380)) (node (lf 6510272537) (lf 78074720927756) (lf 6510272537) (lf 6510272537)) (lf 17114833147)) (node (node (lf 9961593105863866925062) (lf 1008913531800387648) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8120639529) (lf 9150593972437638709312) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424395685918) (lf 7674539167076483022862) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926889590881)) (node (node (lf 6241361947) (lf 8264898033328603856920) (lf 6241361947) (lf 6241361947)) (node (lf 8523358271) (lf 98415820488718) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563297027211302) (lf 8117504225823265783834) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457327)) (node (node (lf 55528894308389) (lf 9298023790048298139676) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925339) (lf 7305550239107557474312) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182190) (lf 140750105870396) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3309935))) (node (node (node (lf 1105927) (lf 1135014319756378152) (lf 1105927) (lf 1105927)) (node (lf 130854635823270) (lf 1135030262943416416) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376087579) (lf 90169349013516) (lf 6376087579) (lf 6376087579)) (lf 68727329366109)) (node (node (lf 10403111059) (lf 139651400097918) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1117015866312949856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 103363622961166) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506747171569856)) (node (node (lf 14832607389) (lf 8265096191712208519192) (lf 14832607389) (lf 14832607389)) (node (lf 11806492703664705601592) (lf 16577429564) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500738601) (lf 120957285662756) (lf 66527500738601) (lf 66527500738601)) (lf 3178813)) (node (node (lf 125906229502117) (lf 126454307012636) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 8781343808202534502408) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 140751448047696) (lf 2007251) (lf 2007251)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 138551552737404) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 138550143057966) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 108861046964236) (lf 68725987057693) (lf 68725987057693)) (lf 139104664527069)) (node (node (lf 14429659287) (lf 1117010368419266646) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 123159664394326) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821469) (lf 8781541969884674048014) (lf 17248821469) (lf 17248821469)) (lf 3195149)) (node (node (lf 14966841503) (lf 8264898035527627112476) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 15839158380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 891816085010481194) (lf 1925227) (lf 1925227)) (lf 3211601)) (node (node (lf 15503515783) (lf 98967321215016) (lf 15503515783) (lf 15503515783)) (node (lf 1728595) (lf 1044909887320309768) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 8117504250012521594950) (lf 16712114389) (lf 16712114389)) (lf 954870333587488792)))) (node (node (node (node (lf 548899) (lf 954870333855924252) (lf 548899) (lf 548899)) (node (lf 1044928033423917192) (lf 138549740404776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122609976631447) (lf 8707800026287440527368) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956283577) (lf 9445732885811436437596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269899) (lf 864793392365174842) (lf 1269899) (lf 1269899)) (node (lf 1564839) (lf 1144024268998164538) (lf 1564839) (lf 1564839)) (node (lf 9298154428528259072156) (lf 8707854071681992327180) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445881521099734106334)) (node (node (lf 85232590957989897410068490) (lf 16912572540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100905971885) (lf 12013600776) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644005) (lf 7305757414586021543962) (lf 134705812644005) (lf 134705812644005)) (lf 3490077)) (node (node (lf 15101075609) (lf 9150395794262824747036) (lf 15101075609) (lf 15101075609)) (node (lf 127557309112456) (lf 7674476113383164837896) (lf 127557309112456) (lf 127557309112456)) (node (lf 130307497500845) (lf 1153035862406725674) (lf 130307497500845) (lf 130307497500845)) (lf 3408231))) (node (node (node (lf 1597603) (lf 1008913529518686238) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1116998272247857216) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 8190993956846249820172) (lf 8120868889) (lf 8120868889)) (lf 17114816747)) (node (node (lf 783713206178758790) (lf 1116998270033264704) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622837) (lf 136352327729216) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 6936714440123032567822) (lf 140202833862815) (lf 140202833862815)) (lf 14167680482238421270592)) (node (node (lf 4093878285) (lf 1008900884732313624) (lf 4093878285) (lf 4093878285)) (node (lf 12953575611) (lf 936847138313863182) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 8560280126788628873242) (lf 128108608413863) (lf 128108608413863)) (lf 3260721)) (node (node (lf 95119098552483) (lf 13423050780) (lf 95119098552483) (lf 95119098552483)) (node (lf 14832771277) (lf 8707502788712033533960) (lf 14832771277) (lf 14832771277)) (node (lf 131407411994799) (lf 114362497499206) (lf 131407411994799) (lf 131407411994799)) (lf 3391859))) (node (node (node (lf 4764803079) (lf 107214867365946) (lf 4764803079) (lf 4764803079)) (node (lf 167130062766120) (lf 1135043457082949752) (lf 167130062766120) (lf 167130062766120)) (node (lf 14832853147) (lf 9395585036) (lf 14832853147) (lf 14832853147)) (lf 141304224768237)) (node (node (lf 3556974611) (lf 1026937276360065108) (lf 3556974611) (lf 3556974611)) (node (lf 138001528610971) (lf 1144039663100477540) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510321745) (lf 108861181181966) (lf 6510321745) (lf 6510321745)) (lf 3162371)) (node (node (lf 52228882915351) (lf 123155503644696) (lf 52228882915351) (lf 52228882915351)) (node (lf 141300197728441) (lf 13960110160) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608659625) (lf 130852890460196) (lf 128108608659625) (lf 128108608659625)) (lf 3408193)) (node (node (lf 8412526040113757855906) (lf 9372062967922403770396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731087) (lf 90169080578056) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 130856648556636) (lf 2056403) (lf 2056403)) (lf 3277185))) (node (node (node (lf 1188963496369373188) (lf 1008901983371526190) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702591025317) (lf 7822284277342989189172) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861148) (lf 127552744914956) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872513900345131228)) (node (node (lf 14429708439) (lf 15033172035) (lf 14429708439) (lf 14429708439)) (node (lf 68723570810909) (lf 138553498501216) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181492323) (lf 8560226076996030562318) (lf 7181492323) (lf 7181492323)) (lf 3326221)) (node (node (lf 122608365592719) (lf 810742501396086812) (lf 122608365592719) (lf 122608365592719)) (node (lf 118210990497927) (lf 16577839214) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 14764703786) (lf 16040960235) (lf 16040960235)) (lf 3342673)) (node (node (lf 2751782921) (lf 105564391079976) (lf 2751782921) (lf 2751782921)) (node (lf 14295916691) (lf 8117414143935113560072) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 8560280150977884684358) (lf 16980549813) (lf 16980549813)) (lf 1026927927625547800)))) (node (node (node (node (lf 1204357) (lf 1035913683047833628) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 864790096044884020) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951382) (lf 8560280116893024223240) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445854497302812360888)) (node (node (lf 147336437276682) (lf 1035935129162006586) (lf 147336437276682) (lf 147336437276682)) (node (lf 2023591) (lf 138550948364346) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 8707863078881247084556) (lf 53332690001951) (lf 53332690001951)) (lf 9408965512754617893054)) (node (node (lf 6862900449933387776138) (lf 1135043454868357240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401697964) (lf 1153019920025387016) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099005867797004452) (lf 120956614574106) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195173)) (node (node (lf 2885984291) (lf 8264979100320919928860) (lf 2885984291) (lf 2885984291)) (node (lf 876635) (lf 8707493781512778776584) (lf 876635) (lf 876635)) (node (lf 1067481769849749676) (lf 1153049056546455594) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3178861))) (node (node (node (lf 73733) (lf 810740296400142376) (lf 73733) (lf 73733)) (node (lf 3154436111) (lf 123158725492832) (lf 3154436111) (lf 3154436111)) (node (lf 12691900407449786155032) (lf 9445372553860781031436) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 16846119099)) (node (node (lf 1712271) (lf 1144019867797536832) (lf 1712271) (lf 1712271)) (node (lf 12416524441) (lf 14228717652) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479638) (lf 8117306060842591354894) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304359002305)) (node (node (lf 10478164998020038606860) (lf 7822284261949826400280) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819325103) (lf 12013830180) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 891802890870800420) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565)) (node (node (lf 125905692565667) (lf 8265105201110486532124) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738445) (lf 693629112224530440) (lf 14832738445) (lf 14832738445)) (node (lf 131407344877742) (lf 129755660517446) (lf 131407344877742) (lf 131407344877742)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 116559776407636) (lf 9597689991) (lf 9597689991)) (node (lf 434227) (lf 105564793733166) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 999876089398771724) (lf 14698569883) (lf 14698569883)) (lf 139105067180221)) (node (node (lf 5704687641) (lf 1117009268907638868) (lf 5704687641) (lf 5704687641)) (node (lf 1126003273486450842) (lf 17047289982) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025212113) (lf 127552879132686) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 10671579287) (lf 900806797361922076) (lf 10671579287) (lf 10671579287)) (node (lf 581699) (lf 16577691740) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 8781541981979301953572) (lf 136904835899561) (lf 136904835899561)) (lf 3211591)) (node (node (lf 8412526040113757855876) (lf 13423067166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 22549241934) (lf 8191093033839028895752) (lf 22549241934) (lf 22549241934)) (node (lf 9224480056518695862450) (lf 130856782774366) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 878294296514854936))) (node (node (node (lf 11342520455) (lf 837768496066019380) (lf 11342520455) (lf 11342520455)) (node (lf 1098981675520925874) (lf 13423247412) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103053766869) (lf 7674737324360576057356) (lf 139103053766869) (lf 139103053766869)) (lf 9445872510601273245884)) (node (node (lf 204823) (lf 1135030260728823904) (lf 204823) (lf 204823)) (node (lf 106115557187757) (lf 9372081019704308629600) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504007331) (lf 8707854072781503954958) (lf 15504007331) (lf 15504007331)) (lf 3260687)) (node (node (lf 15100797085) (lf 954857689472204828) (lf 15100797085) (lf 15100797085)) (node (lf 963880284776317062) (lf 1112516664597741638) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16846282987) (lf 15972810794) (lf 16846282987) (lf 16846282987)) (lf 3342681)) (node (node (lf 57727112224777) (lf 1144024267790204968) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 120955406614536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040562678857908) (lf 9445732873716808532038) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1116999920173121560))))))
set_option maxRecDepth 524288 in
private def p32238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c76c84929e3709342e2420189923b7c1d282011e331a3478bc16d09852dd60fd8e708eff252c21c8ae088830e9c29985bc840301ac26b809905c63b7c350838107920e6c26483d9074a0ea46f483c316ea19b41ac816d029e130405b819b0926104405d823701fa1004603803d1e02027437a86f70f161d4c3d287390efe16242c382590882178c0fc82010c261f043de87b30f9a1e4c3e5850b0b8e195278acf0b01393c4e328813d0b1238dc04f4f1186a60d6c1514f0f87460ea4786c26d04d600e2785ce370b113c1626b8c929e0300f47854edf8d420e041e283c707960e741cd83a91bba33746dd806b1e0a0efc63a8f01016e08dc6bc80bb180200f4786809d0dea1e2c3d287390e5616242c3825b04b2088410f85e703f2080419482e90346142c1a78edf0f213c061e383c51b760f2c66e806b1e022d9c1e48ddf07b20e9c1d185bf0a66059c05d8181072e251c1bf8435083e0fcc55f4f01878e0f2c05a8cdc87030f141e383c907960e8c1d483c1077a3c3c7808f1119ba377c6e88dbb18ea01ac1c085331bb602ec6008f0d016e05840bd8d21026626da788cf0f077a3c1e1e584c9074e0e94783868d0986170405a84d719b53c3e1de84d71e0713746ec4f01877a0f1c7808f029e1b00f411b8f0b840639ba784c78b0e713c061de83c5079613241d383a51e023c1c34684c30b7a0dd40b68cd69e0f0f2426b8dd69e0b0f1c781c4d71ba13c061e483cb09920e9426084bf0d1a05b46714eff82da130270bc7770f0a0f741cc84749c07380c77f84d109ae385a77fce031c12132c7064e0389a6137426c8e029dfb38c473d4efb82ce05ac1514ef983c2388274dc78b0f493a461d784c0924f03cc20f491f8c120d0c74d469b8c121a6a48bc2c1043122fe13382b504fd0b6613482d89177247c48b88bb0d4622fa48bc6ab0d62249a45bc91712251be637c87c50dc522b645b88ad1d2223ea77bc28d051205e277ac4e309293bce0288ef1813a1bbc3e386e500ed1dae3b583a09ddf0274776c3dd1dd71bdc3a9877685b30d0416c46218c0e1882774c2c902622032207c607081d3b9e04e86f100f23b963dc86e68c4b181c3124ee38f8e1e82725c6071c953b861618e4a859f098408682ce8fa7098416747d18fa61f4276fc7cd0ead3b760ed8230916f22b445b4edb889e05640884ed98bde3a2a76bc1111dab38f4376440f8ac6103a769c0f71da30fcc2104ecf8ec21ee437e4ecd8f0e1f143b647598eb21d6c3e7473f8f7e1cfa3a5c7d30e953b2e0f2824d05120852764c34504993b1e0f385409d8b0ce475e4ec38a1a177a74cc6071d313b060ac8dda9d330b0474c4ebf8c0e3a6275ec1e504993aee2eb867a9d730d1c2df4eb791ea244c35a88b29d6b0cf41ae491b91ea1aa448d4eb38bee0a02758c13b18913aae1a18eaa9d5f182431786969d5b099c18782b10bee09fa48bc9170d6222ca755c09704d218ec1704ea98be619ea141c26705053a9e31786789d4b099c158827e91ff1cf43de48ad9d4a23fc35888ac9d4b1abc35a88ba9d4717dc33d46df8dbe1d62750c12b19253a7e30385ed1d3a0a2c30f47b58c0e17c415b861e8dc31b843da85c89d3b13ec2a0473d8f9a1cf274dc63b0d351d06370874105091e563e987949d3317ac30f4e978bb20a8a74ac5fb05013a4e07d82a29c5f09a4717492384d2182431d85de84fb099c13e428184ce0a0248fc91f12461a9c45b4e2f8c7638ba748c6b3123d2fa604a8baf04762fa2747c5730b11094e317869884a3094414b825292730afc74640ed81da042a49ac939086624d2746c0ef021507c60d381f08e131eb43844e8b87e6102a744c457024119fe0b1815f024a09a416d85d3054509ee133827a8cfb19fc2e5867c9d0f09a431a82de909b181c2f68950909309a416c484390922134219884292a7181c4a945238c1607a427f853e8a3b14742e685229d0b2adc58386a716113a0e2fc851a8f3b0afc10c46dd8dba1e72740c2b9043239fe14b835c9cfb0af43124e7b86c60e024acc607081f0b043124407880e173c20749558b96175c202472f8f661cba10dc26d01e238c210bc2170516086a4a8c2c10c45253e4a7895112aa109c4ac4e79858618924a9c2c30c45253e4a689530852253a4a6c42d0866253273bc4e7098939d62f6861c9ce703dc25e8349083e175c34d4e71808a39be04e82591cdb1bbc3e387329cd7024410f4e698f8a1c9a733c6f30f071eb43c14e65808207fc03c4e638dba1caa730c3b9006e00bc72fc57707691c8e3c587229cbb11642ef4e5b8cde177a72cc5770b3d1ca63e387289caf090c0574e55815e38e671c87289ca711741da4e35808a38d404ec08b013939460fc8e4f80ae01e2726c575047a087a725c5eb0c4102be04680ae9c931f343db475d8f8a1d72723c5730b0d391639387c50dd9390e02e80ae9c670d243178e329c830244057839b043d38fe3e286f8820f041c1514e3d8f8a1c3271dc70f1c731f1c37d4e378f4a1e2c37a4e3583661bc4390c7b90e4138ce30484b70d7a1a6a718c60b03ce0a8a717c34305c138b61a1863b05b938ae0dd81cb0071021e15f80ef0842042c0328087070138a630485bb1c4f07b42a24b05960a152c50a4e2583ce156c1ba85409c4703bc20f4e2189ea14aa70fc3b3075a38760db81c50071) (ReplayFast.packedGroup 6 0x1ac05b4f958df63e4e7c28f6f8086027279bc09d000202ba77cc5731db708ec11041a5834a0a1276bc63b06860b6a726c2431c8538860ac87b3001a02b24a6c571048616ca3ecc4e31e4d1f5e2998e7a8f9b01741b647cb80a21bb471f80ae8f8f15cc11d87c5815e003c735467f812e19fa3dfc5d31edd021e1f980868f73010c76b47b7878a0f7a3d9c08f1db51eb63028ef88f5317f420547938872253210ec0910439088e04882228f1b1814710452d8c0a14b2294c6050a5114be302852e8a571814295422181220882309c0911c99180630086128d0f180c34346858c061a121b9c35f06e5045e0478116821f023c0874115811e04521b5c35f06d50dc61af837086df0d7c1b742738a922b6a088c08f022102c604680b084bf097c13940ab811a02aa056c08d01590db61af836c813f022c04f40a1811602823a9c2691e6d1b663df86d88e5b1d4c39647258ea61c92385c7530e151c0e3a9870287431f1c1d040198f8e006238fc7c70e3d1c5e3c68716834b1ecc0d247918f661e4a3c5c7cd0f6d1e1e3e687ca8efb1f343c8477b8f161f623bcc7ad0fad1da63d6877c8db71ee436d47678f721dea3b0c7b90ec11c763e2871c8daf1f1436b47478f8a1ea23a2c7c50f0d0fc63bc83f087431da41d0471d8ece0e82142c74705091b663a28284834b1c740d240198db2006236dc6db00311b5e36b80189c870f440468e429dc3181c7704ec78c163b1a493c3fb124d094e30482529d3f154c74f4e9d8c163a72744c0971d1139ce3048e729cf3181c73c4e758c0e39d273ec6071cf9254630389508247025c091411f812e047a092c0970249049e04b812687070d8c1c1437d86c60df205bc095016d1a5e304869685c309a417042df84d20b7a34fc6090d3d1a6630486988243025c09043ff86ca0ffa053c093014d188e30386228c3f181c30f461d8c0e187234ec6090d39035613680d484ff099c13f45418c161502713c60b1c4d151630585448a7b182c29e453f8c1614fa2a1c60b0a850dfe1b1837e8a030d9c2804e258c1a3892711c60d1c451076306841c884b1834212441f8c1a107a211c60d084521362af884c8f131eb43c44ed7811604ac0668ed701411d6e22a875a8f5f1e2c3d74f918d0616ca77fc45109c63bfa031c06100c60a8a7c7c5710b653e3622884e30981392601f8e489f17040c3bb80770dd71d4c37546f78dee1d4c3bb83de8ddf1bbc3e386e51c93040c03b47438ca211da2e4c0570e25077e14285c91c921d0a0ebc20d054500860ef802103ad1d6e22985de8423084415146e98dd201da38ace630e291d26142875b0e911c3e3e3870e9f13012410781de9f0f1b947c2c7c70ddd3e0e0e382169f030d941da4f7f807a393a7becda50c9236ba716c2691c593dee22884909a6b10d423c4c4b9a6a324c09a8c4a9a6b04c409e8d349ef318e434d4f778ca216227bac03d04060274736825c813700f404d4f739cda096a7b8c68f0496170216ec26906820b72428c2c9145920f641e885b04aa21427b7c5d50afe15042e24f6d84d20b72790cf251e413dae30d86d29ed304dc09d8c8a8e771d4c39d4f6787e6177a727c2031c9d1ede3db85c89ecb00a40ec4f638052075238dc78d0e3526a621889a89ec30b2462d4f5f880611d27aec02b07693d6e3c0876e8f431e843e3876e9e631b4479885c09eb302747abc6f70ea61ddc78c4f5588a23d0a7a9c6e50e0b1f1c38246e78f721b9c03e4f51809e01e2769c60d1da51c1e3dc87069e9f07941274f4d84063d2e081807d807e01f216dc26905b53d2616182a29deb114477a4f479e8a0ed2768c60d1da13d162bf857d0bbd3d0e0b686669e833c44151861b0da93cfe10180789e7b00d41da466789d2199a210c28d051e108279dc69509853ce634685c09e6f18d416d4f3586ce177a3a8c7330f8e1d42799c4cf08ed3ca615c835c873b0e741cd8f289e6308dc1a5825a9e5f1d4c37b4f2d8e66096a393c7270f8a1cc23c0c7c70f013cae30684209e530b241104f2788a2130a792c4510d1a13842614f2389b60f92790c4e3077e053422884c3092212543498f1f8bea19e278ec03d0e193c6626e83e49e0f1bdc3a9877707c93b7e01e809c8f4b0f9439cc25d0e573c243ba470d87363c521c0c3a5043f183430484be8137026c37686ef0f8a1f1c38686e50222003403c411389ba135c76f811307020f1c1e483cb073a0e6c26483d91bb233946f68de11bd60efc63e806b16f62de41d383a507460ea40b684c3098202dc34986950836105405d8237049216ec1518c091b0239ec01e8397013a1bd43c587a50e721cac2c38259043e140c0f9819d0ace140430cc6190bbd3b7e08983c509ba370a389c03d00f1044e0898edf078a0f241e584c9074a335c78c8dc084031eb438941139dbe3c1c10083c907960e741cc84c9074a3c746718ccf0d1a130c0aa8165195604c404f86ed0f8a1c3408982c919893c7678383811dbe08041e4839d073613241d283a900d63c7426180b70d1a08dc6f48dad0176301c01e809d0dea1e2c3d287390e56162412d82e9044235fa78ec16d1dbd3c1e76f83c9079613241d28f07077e30bc78c8c7a9e0f3c1c76f46678d1a130a100cedf07020f241e584c907b202641008ce31e3a0f0a32dc65b0cce177a78ec3a50d1a12fc3368359029e)) (q (ReplayFast.packedGroup 6 0xf8a4cfc3cb07bd264e4c9899f05da2722899c3af074a166a840c5e52101273e2a689cea263348c66f8c7720a2376a897c60b0c1216f2896c0412257014403c512980da39ea578c05121d92b9e1d583b1052a01c47864ae5819a04b44a749df952626dc08689de929f413c3d9ce3b0f651e4e4a7879315ca10bc2158aea95cb2b9c21a8af08f2710dc3c9843115c9449e2aa8e9ca24b018c044512393f62b542a78adaa237100c88d51218ae20f2438e44af82aa1044257511f82aa130288ec1330892044288dc1391f56399c23a51198ede0f7a88bc7830ee60f8288ac447078e0e82844c0912111444e1e58f98893301741b7449389260e9424c511189ae0f72887ce6304413c2e78580a09d130514744510d88ba059426040f5889203d2885c4031f993f5e7eb8120a21315cc111510787ba40de81b876e86db015c1b651058d3a1a5c14485cb0c4116962b189508b3b16741d385a48d0b117409146318c6218cc1da4335866a1a12881c01b00520772880c23d044143fe1c480650fad43f61df814d092143ee36986d10bd6254271bc0450a1238da87cc62f0d7a19da87bc3371ed943d6353832f069d43ce196834ea1e30c6445f50ef8ee20f7a876c3cb07be1ddc05750eb8aee1682874c62f0d35439e1dc83ec9e67111c79950e588a20ed2871c045013943861e483dea1bf1a342e14fa59f4a42a43db50dd86921a7a86dc4db07b5436674884bf06921a6286bc1a103c639aa86ac4510981434e1d7859ea1a30514867c457092143362708fdaa1971ddc1ee50c99e5e385a863d0b107b943167728e48a187015c7244fd99fb21b8a860c133089211d285fc6070acd41162d2859f0c62411285ec66909de12541d7859aa177176c2c050b59f0a42d43b783dca16b015c37686f10eba3b9485a50b9833e00627c5c03f1f1542de08180e2a16b01dc217836c8eef1c0c3bb47258ae614242c390ab0e4a1e9a859c76d07b542c63758776a15f19a424750ad8ea6049a855c19f036542a63b087709c6f161c71b809ca14f00f4852c7b71dd73bac04e50a388920e82850cf930edd427e12c80b1213b38fc398509b89c2125284cc00f21053d1e1b18f46a12f009c04450958aee1702845c5fb2115424e0078078a12308dc110502f879e40ba847c5730e39423602e83d10159422e0e7827ca11315cc1d050878d1a16f2842c2430161420e2b98e6aa0ab049482a81209caf0f5c72b5081854e180283fc29d049d41ee83d80e2a0fb125424885f50c62177a83dc00d00ed0d0e31d83430d3141e63c38652a0ef1da43b1470987e61022374c0e30e121ba283ac0f7084508462b8858684130824108507387a61c72838c33f05b541be124824b054505d60ba8177054541b61fd8f2a9f7b0f342098fbca0d7114424750698dca3e147d05067882a0ffa832c1c10071418e2278110a0c3019c03482a29f4b0f3c7d2505f8052076a82ec41907fd416e1b18e5ea0b301bc15150578aee394e04b8e52a0ab0d043a942cd899e11ca165c23b033e39020efc2cb059a077a06bc19f0362035c36d5053878208a402580a6a05b17c4816505182b21ee2824c4132091413e1ea8159016141362778494a09714941c15049879e149c1b550478af641162bc85dea07b079481e5021a042390a821c5fd04f941062d083b50c86111423c503f8bf60a0a81ec1d503b2146413f503b86de08dc29285bea0731bec81bcf851f5540d6209836c9f6b15d40cf8fb48ed7022c2ba8edf1e5e1daa72dc3bd076a12542bd8e5aa0671d6c2ef857b076940c604a90258aee1454812502f8aea0e827cec5771f3940361ea900ca05b0adc310502b80660762808c1f920221722814c2b704fd409e1b78ecf1c8540962879014a04707e47c3cedf1f0e1c4a810c6fb203f3e1404e501d8406406e7f68edea033058405b501788be177a773c051007a080c7735015877a166c7c0c66f0cba1d6c7c085dea0270cfc3a94f7fa0223dfa377c03d02721bba808cf871dbd403e7c28edea01b0564056500b8cc6177a804c3bd200f19a42cd47c58dea1bb47318e3f0f8939167228612a00b3fcc37d90039f0a027a03dc1f9020601ea7eacfd5015d400615985fd04fd3ffe34f86d09ffb1bb40504ffb8c5e1a7a7fcc17b016d3fde1a1863b0d3d3b0e2898ec29feb13ec29f4ff38476390a7f8c6bb0cf53fbe11b82589fdb1bc47f5cee51e953fa61f9841e8ddf1bbc0504fbb87ae3eea7f3c5fd117d041e08481069fcb106c07d4fcd888e3f327f1cf2f01413f8625587890ec53f7e7c280a09fbb17d433d44418d1a11027dcc6670d1a3ee27edc68d097d03d6066812f022103c607880f500713f6671f80ac9faf058c09282db0ea6175c2e5840b092d3f5671c8e6a9fa717e42064fd1833e39aa7e7c53306f93f3626584749f971b5c37180789f93019401c4fc7875e199a7e2c6490b113f0e11d8fc10df602ba7e0c729011a15cc11d83a11f7f005c7354fbd8dc61d741b64e558476395477c4fbb80a2395a7dcc3af0b79143e0d4850e9f6f1e2c3cb4fb5848a39aa7d9c06b046e02da7d8c1a700713ebe22e86669f5b1a343684fab8272027a7d4ce3d0892045400a871c9f4f033408a4fa58a4e0dba7d1c05100ed3e8601e80a09f3f104c3e64f9d8a6616fa7cdc44f0f713e6602880ac8a1f143c29885009f2f) (ReplayFast.packedGroup 6 0x1eb62a587aca4a705dc1a380b682a30efc0a85251861a478a901c30f2405493e3628ee0958b0ad456250f18bee43c2287c57d0a1d249e3068926a3bf0ef48ef524d88ae24fa925c457028a1252924c5cf0c4148fe33a923ea48f111c25552458db61bf275cceb90b79490e22884e3092149060229235813a3e1491a436f878a0dba91fc4570292125a91ec14305a2058c08f523b82ca11740a18120a4730b0c31052378ede48ca91ac76f133d48ce1e591108f8f1db471f876f0e521f1a84cd099230511f623e83b48f93112c32ac6e10f92195279ac3651e69385e11485a28e17385c375870b20f548c6004801100f11c960208724a45f0104916c1f9234d48ae2f7861c8e4b07fc39252299dca1dc4888522780ae40d288bc475078e445a912c3e5244742c47a550c989ae3eac09c84032191407e7a5901f0dc948860ff80412325433e1df90cea43f07e40288041243b0b2c03c521b84760f2c1ef90ed0ede003c394908285971b8c71f86e50e520b2a720c23b1c81431602890c51cad48661f9841ca42f111c839521589da0fb2902c3092025120e241840691ff481447f9080a4270f040534fb186c601bc7d85035879a40d2908c139026e2fda907c51b077a103287ac69d123e0cf419145b98b720ed2329c6290ca643d2906c62b0ca90abe2f1854f055e1802905c0f702f148260c68324a40f0cfc1264759855a1784174862b069e194e3ac8652a40b179412f5203856209f62fb827ca4031b1c15e8e4aa3ff053c8f651fd8bd618728fdc62b0fa547e61a3869ca3ef0c848fac33f05c147ce19f85c0914b00bc00e902d12b2076a43fc87f112d20b60ac882c90ff21fc17988a4a3e339a471e91ef844208741cf801302293b56271819a822311240888ed5013d47b633684949237246c4895069807a01448348078a3d717f474551e9856617ec0e482808faf0e143eb405b8be247a202cc05900b61b628f4c2b70c45479e15b85f104f940ee1e8903aa3cb1a6c2de51e38bfa3a928f0c3b1075213b424851df8cea16828eec36306ca458a1bbc0f906ee3b4275ac2bd0d823ad28edc25b1cda02828ecc5ef12a51a46348816f09851c5622482c9231e1c5488051d783ce085284ed09d04b5475605d8ce0a3a70d3432686b685530964154825a82a305448d551d18792017412180af1c7e1db43db51cf833e184a8dac76d1c7e46d2389c3cb00a2080c38951cd807a472e04e8f850ede43828e4c6730bbd46ee22891baa38f07e412e51c5a1c237a28e1c3cb2383136c883409b8116026a8dfc06b007146f676f8c78a377137c26151b99f76090c8d851b7a30644fe71f913ea36b01448d650c5a18a1bf27ccc3d51f3146ce11d91832363427412c51ab809646aa8d7c23b04b146b68c18d7ca357089405342f9869a0be2880c575220146a685883e4a34f015c8c887b6a34b07e48c940d78122035a8d1c23b1af9468615a827a9cd715d40cf85b10e5a39aa256c06b0eea12b43d7839f0b593ea604782c90aea3ea28cfc0b919c13d6e7ad8476a33b135c2018abca33713446ee4aa38d5a2a8a7b2c01b1ec91cb639687b0a333019473d519789f614f28cac03f23270f2c02883df232342c403c471387be42c438942f98c9a0be28c7c2c9026a04528c6c0cf02be04828c5c2b304f5462610281a703a904460998110a30f11dc8c2ce67013d460e11d80ae8b6b146428885de895b1dd43b687af0e8a12b42548155082202dc1c182370a4a16d28c0c185016d45fe266913482270f7c08983e4a2fb0f241e38ddea1a70e94869452d89ea14b28bdc06b0a7239ea8bcc3c907c13cf60c790528fab025c23082d51e791f361e887cc8d0f1f5434351778a2a45d61e091738452396281dc05d1c7e1d7481d80aea23f045400991089f6f15cc1f087a10b0d1e367db878c8f9b1d7471f805d0f9a02b4208911ea1af435c3c6436f80ae0dba7f1c5150b391e1623b8fe30f0945c606983fea2df17d4204516d84061c4a8b5c66b0b3942be22884e1215d41660369058a19f051c8674a29859228a28b4c181098129de138897687c713741f14a4d88a212fa523c1311c41269e5268437148d24ee4d3893b01ba29da776ceed014129de06d8a76a2cf0144724493b927624aa49fc363076924ee49d80e1127d4596035837ea2c703bc7954f3d9e7a04928b0c0510796431e8638076a2bf006c82f515d80a23bc601e8ef0a2b742a41ef51598066076a8abc3d10f99269e495898f01be269a8aac3cb07b91b9e37386f09f3305647cc5153890a17d433b5151896e0d2434e4509997233842848cdea29f0efc0a880a6a29b107c3c94a1d943a45344bb82e512f5453650e82e705d6287a7ecc0511fb201e2100c0cd0086080408a514b8a6616fc126806b083e0e0a50ec979143a0bc4514514184d2099c8a05149829e0c8a517d1491472289c1728a2ea293452451482ed143d452617482f31439451e1e580aea28b010459f5143829e19b42495141829e0d643368320a27f1db41ef4e219c7a38fc1ea8e209fbf14343ad4005a09e253c37d80051fbd44f602e90eca27703cc01c5139875e14c42df420184021bcc0504ac98c1618242e24ac58bfa0a024a4c6650bf2124a4a1c943158a25142168948958b10c42178ace92872b144a1843915912a5617b82eb152944de2689135878e))) (q (q (ReplayFast.packedGroup 6 0x99c025822903a94e4e1139392a73f43843bb8fbaa36f0f2c02891b6a73b07e473851bf812a09ac1368363237d49b60a2926ca73715dc1de90e4a73315042df539781320322852c04321494e5606690b8a72709a41338675029e0c929c8c39b25351c9e0cf81f90c2608f439382588b9307e42e4538f82061b9a9c6c76f0eda3e1471f8f36a50f4a1c3dc538b844e0c7a9c4c69f0d954e1e02891829f13089c28a8f88a27f44fc7f9538587961f1c3db53839c724a5a8d3c03f0406469a89ec23b227929d617982e914e94e061cf8478a6ff07fc7a5537da1922d729bdc3bd20b53bb60218eec9f9309ac13683631f91266e4d782ed1335484e1159212a6f31dd478c526d88ae49b29bbc513206544860ff807c8017002c0089120a6eb0b246ba53738c863c529b8c0e30026420a27ec4fd0a7d4dbe2fd85de9fbf144c7ef5265a22a49929b6c173016d4dae02b936982063bc29b3c66924e54d9602b8e4921624382839d07318ad4d8e1708322a6c3001c841510b82723eac88586f2a59704c402280a0a09341243b092caa6bf010c8e5535d808a49aa4e6c9cd12e206bc4ca486590a606bc432535b81de108a3d0c7a10421442e3c1910aa1eb0d9c1d183ad0b4243d42cf535985020c7268cc12b1a313aee2e78eba821f033408751c9824e04840a182da8cc319848e44e978ba63a5a9abc2f3130d4d5656d8ad90a9a27ea9a9c13702562f029a8c5f9080a176c28f5315804240ac98a534f80ca0e1c1bf534d81a604929a5c0d308154d2633484ef24e54d1e49f8392a61b0bcc4c8527789be4c32611d277183a1354611467f8cfe04829a2c399073604540098222a16b0f1485a5343875e125a1cec23707394d061e48d0088f7193423d4f7b89be3dea99fc459098d4cf61c4837ea67719d41de85a2a673105c2605337867a170299ac2e1063d4cce133826b03a94cc60aa908ca65f0494996c0d30bbd4cae72586210bde125a994c19f221107c603481f0a64f05840934d2f827a04c46975325829e4c6a894d2d70f5e1dd487043db89aa0f6a7e7c5331f9e44a42de8eb9083e175c34d4eb386463acc18e532387aa1c72990c5fb117d4c7e82c841b07054c7627192e4a63713b41db84948b0b15c42c25319826e36d298bc44708e54c561838124a627099c134831ca6230f2c4cf877701614c3e1cf8472a61b11443e6530b8c963c52984c5d708154c1e1ba8792a60b181c30486d2a607190c980c6810da11f163e2809ca5ff405c0935099813a1bd43768e631c7e426297ec6fd0ec23e7a97dc7531dae1b428f8c2c91ffb04c48f88ffc815708dc0aa80aa8c070a2c08545ad8c0618142d652f9876e13ac1f6506b876e137c835451780d605b40bb92db0492145a373c1f90dce438a7dcc16d1f714bde16491f0a5eb079448b52f3828a4a2a978c3590286066a180c33706021d4a977c14508ae49ea785c1390c923c2a976c31303353e6e7058f9b1a614bae1e6926e968b1bd43d7928884132d145a38208a5d3153c4e652e78be6148296bc3c925ad4b960a78492a5c7040c09780e2a5c3093c06a8fb0a5bf138c2288f3a8a2f14cc28784e308a2106c20a84c30d26177c28b8618a5bb0b2488052db82da02da96cc5bb0acd4b5e2b885b0a48f10440aa9246a5ab3cac26352a789ae4a9c1e490b2a5a744dc8549034a5a3183430484c4a11f024484746198546075c30c8566a59f41cc63052cd82c23a22965c771226d4b261188326a58f0ce41ae52c5867a1a72961c41106d94b0631e82dea57f0dfc1c18533072d4af629d8382a127424c0d852178016485a839c09120e54aee0f981daa54f023c95352b989ae0f9284dc45121354ade2998382a56b1944959c5710b114ac63498640a55f08f412d52ad8b760e0a938c03303b91eb604792708f171e2c3cb87aca5571a042e252a9862a076a953c44922414a962118792a0ff0a6483f52a38f3e001c7349082a5431a3427086d2a53f033c01c529d84ce09ac0ed427b83860acc18a827aa5370f7c3958258a533082c10282a2a52f15cc7e852898aea4a2294ac03303a905de0bb929384963e5a948c23d0b654a3e1258177016d075e10381d6a51b033c09341f18a6a07c2945c457024549be047926ea51308f42d8528782aa3e5a926c3bf24994a1604a805f00923c32832c1d320c940ae00f902aa507099c13581dc9c4f389c1c2853ea50311240998476a4ff0e941d785a0a4fb182c306806b070549ee0b08122a4f30f241f15277899a136c61452758c160e0a819c3bd206549ce1de859b075e123a938c3c724df113c38e5073888e15d4839526d84da09a4092526b8dee0272934c5f90815405e2309016a4cf0e941d785a2a4cb1dbc8bf52638bee09fa930c3971cf5497e13a8020a4bb050c170525b8b96175428f525987060e4a92bc60d01ee0a8a92ac66b21d142fe30590bea31f0ef433a814f1de9043e095810e9f230f4c7c850f58be6147a329c6a70ca53ea609a8fa8a17b3abc87a4f3787963cda088c13302211d663588758a0a3113c828420182560802817c3bd21793c4e048902e91ff0f2486d408b81163c4a043c60d010d0a9e15388fe9fcb11248c748a59cea2292348c4e90d213e7e1e88f9e95cf0a4c573406d80da3f921f8c36107e14626024918889330f4424c514389de450a7d7c1651f5d) (ReplayFast.packedGroup 6 0x8ba849c2f721254d869b0809ca89f42844cf544d878e49aaa25c73328931ca47e854478b0651160518b56a3233c640fc804123213b361e384d507c23b342555443879642629c1cb3304762d225a5cb3704762d2a575c23b27063fca502d443140a11c4575544395ee51063518af8a8670d941d18495081950c64e2943113a14f9619e869a93a726f44e2846b13a5346631c8e5c95db310c0978c7295b3012468c4abd957a2b62502cafb08da2bb24b9d09304b925be1e593e492db25cc4b7846f08d625b24b9ca05141a11b44b9496fa86625baa1fc3b1075600e2a1ec45708a6035268cc2051a3150ee097812b193550e60919144859f0cc41675437902e20742198826a86b312c1f64ad58a2a159a4ebc6af0d4a275a139c27315a92b061e0859a957b2af4236847115a12af655e846f15812fde5e38b9902622fdaa19ca0108e22832625c3a5098527666258da6939736bc6d384d51b45206e40d882493931aa44ec49c7938e272435189caa57b01bc95e54318d5e274a40dc8150866206aa17c815104a10a440c4d19834e0762620c3a3075612424e1c9c3188204e468c4c4193863102636cc6d027236d2a16cda50272319a9a1c3a726853ac630386090d952c1628a856c96072c0c7be8daa960719343258dd495b326cc4dc846b1369284e16489788a7f3ec429f49cf93a2273c4b8427384e62b624dfc9bf1229270e09b812d1d6126fe2a7884a92cf284c5828b0292c711c423788d492c30cdc16d449f92c2127c4df84a71395127e250849f138525864b18961093a259aa15c3751e554b8e01f840325c550a6094809ea84f164433e54258afe0ed2a11c3c51dd94a060228eee9a6b112469a92808f431e84870542187a2455c9f78411075e3f6aa0fceb921d1409e02e83d1204d507630e8e750bd6166a3e3c3cb0f8e0f82a0dc729211208f4a0cc0172105505e0e193b8a82b41d4493841d07f2049aa09c6370d2d10ee20984d30875397e04a8e5ea82313bc3348492a81f17948409079a0f21ef2849c0410e661cd438f8ee521254f3660f93cd17b9307e0fd81f9183d50366bd82c91a452ac66a38d0b059234f2544ca8905ca2ac2a05c5db0baa118a580c2bd0c45284e5808a110a92284a580c54f0a9a2c026cfc92700720dec07c84229a7736bc69d82c91b3d502614b82890425501e0ac8fd8a80b05a40b79298a80717042de81ed0a815006085819aa18f015c86353ff8bea3a2a83dc24b016d289e3788ee50e0e41ea50fca2714720bdc50f4a2785ea0bc451353b9856609f290ac26705660a8a7fdc3471ff53a1690a80c896174ee47428b0b15753f2e1af80571f954ff60a69052a7f701ac96d4e51808239425fccbf9279f07e49e6c2031aa52fe65fc81fb17a94ee634093cea75f1aac9e6504d877a41320f8c20703e14bae1af92eaa49b025c9264e2783da389a3acc3290eb13c4e1af8f12929b0f5c4a650fd89c643f296fc511275d41b61e093b884c305bc96f40f381e641b20efc26103bd3bf682c8efc895b0f4c256507b807e41ea83ec3af20f94fe631b83b4929f0334097894ea7ef02fc6d14f5f89ae3d7a9fac1290e15458601f84d7020645829f9c6e31c914fc676b84c4a1df015c1e28e491dca43ba87ec45121f94fbe02e868d204f17042de82370a4a409a9e0c3cb27814fb67c2876f25714fae7c292369c8300040038e40a7d3090c79b407b808201ea9bbc50d26ed4ebe0d48539275d44b60fc912ca7cf090c87653e587be42c47d153e3807a49aa863c3c5218d1c2e01f84d702061c2a9f0c2290b3d4f7e75c824ca7bb14cc82d93db8b7a3ae47bc53d989e20fb29ebc38507d942161eb9084a7ab0a241264ecf9c863b3c8ab53d38d0212a27f0c1591fc14aa695481d8a7a3100c63953cf9d0a4f3c585c6ab16154f3e3518ab896171ac458553cd8d461aa455845dd852a177420f53cb85724b1a759c28906a20cfc75951b198de01746174e3ba36202ba07ac15901ea38ec846500f9f32403c37d53c980ae489c3b286eb1c914f1e0f28f10a78b111c268911aa787010c77753c189a20f748548f9ea09b19a48265117899a111c88b509984764262385c4030e154efe0b28e88a77b17bc31153bb82e6130a7d6c4e91f594ee611593b78cd643aa956c4b925594ed61e49110a15f0ef485744ff83d213fc2a04fe187aa104c7f091568e1317bc384478b8c0a13d43c553b38bba174420253b188063692620cc6b025e31029d7c5790a01180e14e86029da711447ed8ed31e494e8672b93938eee0f9282fc04920be02229bec04903b20acc94c8063253d4d161de866921d5487609980a0a28b0fec07980d49c6f17bc310410f808a38dc1cd926a81472dbc0878b250146030458b40a380e62d240518b3f228a3d7405c8b329ebb07e490e40a385260a1c9d080a30a2a08622e4c14b20a5043e5b78043021e48d4599410f821e2cfc7b786f11dca026405d8b17009a46fc2e48b50821f4ebc5b9857716923dbc3768e3d1c7e1bd4731804326fa0ef49368b3902564e4c5a682c923e24d14100810f046e0e7c222815504463d74007918316653d7604a8f5d016d4ebe5a493ad87924eae870876f24d61ca4135c0070c25028e13582670452414c05181dca753102c247521d80a248729d3c67525c94e963108566a747080c8c953a184d6)) (q (ReplayFast.packedGroup 6 0x1d6c30592589453294c52a86a914951f0e334867504d20a1c1488a490f860d745898b1f16222c341a68a289493115c9a349318a2a165449889ff809226ee3e18b16926318bc30481d30092012c011803b003a144428a858d0b2616542f985b512620ed43c3845f07ea26ec7bc94670eb6247c144867b1d7e27fc18e4a458092012c28a8c77119e2e4a4ffc18f13c306243c949bb8c8619ac33486bf02a6270c7168a1d1b4e34546d28c6717e6403ca2e93f7199d252e0a98939938626da49ac2970a823ae2498c6091a320ed2467c203039616342ca91df03a627bc2038a0301be0384498818912e11f0e1498073050e08645b5820313d91e1e306863328f51dfe2918ff503b51d5e1ea84471f8518b63168243000239ba39ed30f1f891b7e31785eb0d7619e202cc05925651b3e49a843508722922030c09700c24a7a2f2c45d277510262fc8e8a860715cca25427b816a0932043caa5010e2a0c36f8a4506060b8c2048ae305ea0ba44dd8a97117e09ec2e589ff04aa41c45304409a1e2530c4dd89ff05ce52fa181ca45010e2a0c36f8ae115a60c0c18b8fe70bc90c0e5228ae1010e2a0c20487bd0f0e2a9456986b515c61b3c2f08daf06060c5454b89bb08de483236fc77f15a5102656994c1154a2b4c35a840913fe2b5c5224409885a1024565408795c22b4c04385e588662b0a204c0811271021e5708aa515a610e44a586b50dbe10b456590810812179415680870e7a1d5c3e140878a8e233c12f81ad03f627fc15f91d7010d1f0e55284391296102435a82ad13c11b7e5708aa515a610e44a584090d6a0ab43e186df13c343cc0c089e0a98b0294118440985e20bcc4dd8ae308662b0c216848d0bea102256bc433055e2b0c56b81cf1589530e18b9416a98310e44a5440988120fcc56554bf84aa2a5c9028a608e9b114424a46f78dee027a24fc18d0306127a38bc7170e9952f682c8382a97707e4a5cc051079646caa5bc1f92365312628b8c48a90b043423794850e9a1c5c28b813ea0c3418405b54b581c203743f354b3857a1882a58c2b106160d72a57c60b03da0a8aa0cc5bd03da1702549caa115ba0ba4549471d8ae6024437a86ed1cc6506438e54ad89fe15041b38038a6d3192426d9368a13315dc2de4fd58cae166a003c23b213215cc00380011fa952ae11d8d3ca95308ec6bd54a78476090c6bf4a3b85da25da51bca37147552962bb83bd225e3cd43ad8e5ea947527c72f52bb924e1e4a0cec19d25753c1e78390e2a9430f2c77753698e1a3bba9afc4d125014d4e1e383daa3db2bd457b86b115593bce27791ec978f2f1c82645178a2e3bcc0958d1ca57f066424a4f59832a0222779ca570256010c09b8f591de540be2688eee9eb313bc68a809d1f0a1dbc89b811323fe3482779cf591a513bc61e384d51ddd2f361ac8fac978f3f7c81745178a2e04ac09c8bcd018e2f1a738c7ab1f212f365e6812b0a2e04a40638e71076e010c7798ef517920f5477850b59c7e15c438e80111cad3bce321870d1de342645df4bcd818e04ac276851702524d4c5e6867526364b941d78453076e49a42cd4e71817e2e9221dc61108752bfe11d8e708a2f145c52dc05126d10df6306860b06f9145e28b812b14b6347257ec64325652ace1c290e694b702fc65545178a2e295a52ccafd15fe1ac455945178256145c52c496f8206010c4b74a59a6be349a28bc10307b201cc09580431de6027477886f11f0a42d40278ee50ede01f49c782031676342c6558d1b1672348c95f8517226e348252bc12b0272347a51cc58d0b260ed251bca5714721a8c51b4a578d561a9c52b4a3b94b628ec3588a58a93f114c1d89376a93b117c2da549b85620ae40ed549985ea3a3aa4bc6570cc63cd2a4ac65f0ce23cd2166c4470c920b32a25d44b04b13c7e3188f1ea9270a5c1448218a9230b84190548f8aee0ee4a0e51ff88a247faa46c45d0241441e2669106a91701941c48088a91307e48dc517b872e45eaa43c3f90972118aa42c62b059d520e15c81e5042552062ef80d325fd51fe20a8382a8fb11641da547b87f216d2a3cc4db0792441a9fad3f520a551de1dc8e58a8eb184450a547380de14ec73d4e6b847a39aa7e6c4d728e60f92239c4471f9a0bd423954738406488a5a2cb4501391d1e121879f0f4e3a6c02c87470e761dd44a6825b0d5a45e2a38c5731eed51be3d78f9084d709ac04e546d872e4592991c65f0bbd1226046932288fb122423e546b8d7643a2a34c2bd0c3d519e19e8f78a47317bc91c502986323a8a2f8c5f12051046608c82d8a27717c415b828081f303e489d54659cf2254c2f586d0a8c7504c75785a08ee7007c09045a988260e7c1cd84d10ee61e2425485a9226e42a6854836a8ee71dcc89b5461890a1012a2fc52525ad517622384cd0f09516e01e9459a43a1bc43839457819a4b8a993c26904da4c9a930c06b24c1299e271816d1e4d1f2e3e58ede8d0f15c42c3879f0f4e38fc7978e5700020272316c24307ae38ea2d6c6a30d4a299a197c085043101661e485710f3e1d1c2d687a70e7638fc121894d1cae02c412d82a9065e002c25280590c5a1a1aa2ac3c90ae216b471f8243129a395c058825b055218a4197800b094a0164343545380924a72a28c4f50f2f1e5c3be850a96e70d3412d4b4996e608f45a4422f835a) (ReplayFast.packedGroup 6 0x2dec48a4e878a8e0eb41d1941d1d0e2452776c2c116bd3a1e30881149cdf18243178f3488d711ac40e4b7786c62d4c2938b769a3317b428f4b89922a242c5bdc54d10952de66f28d7b048a337a5afc3ad07463afc30f85ed0b352d7614385d10c3d2cae42581af111d2c8648c89150d6222d2589cb1311f12c7e0c7890096272464357891496232474355891491132224356889495c715744654ad784764082565c3d1000d2b0e1d683a3292a1682509c6930b6927fe0528899913220444ff82eb282e220a463c5fd050523160fd8be29187216c17288528fef182c14d829f0c123c6a374c3ad074614549f041158dd2373c08a8c7d0fee339405d8c0906c6429c6e147f78dd2373c08a8c7d06c6370c1e2805d1b023e548c141158fee1ba46e783631b860f1405c8ce500ba360490d91831bd61bec829870f025205040a6814b1a5237646d780cd08920b2408a47f79ab21fdc63e80b90182339460480411eba36023fbcd5906c6370c80890e318121bb405d8e3f142633923f6c19f03f23f2a374cac30dd2031c01b802306c61fb446188d5072640b4207855d110a21140ed88c511ad1fb61b180c718122b0c3f68393118e040c01b80230fea10cc3ff902d081e15743f381db0fbe23143fb48c7818e0d8c5618dc30fda0e4c1d5836522c6231c20991691bc1231e01b802311ca10cc477902d081e157444381db108e239c462c1af1ab11fb64638427086a23148ee87ec9587139c1b28363083a370c6f0841307d62312374c401018e0d8c0628c7d080e291409481451b8630246948057007a033408186e8954b10bc21687fe91ab235446f88d186ca0d8c21c842d0fde458c4684a4587560d94203840b0bea4c6a509cff31b0127fe408889905de22f20e6c09508b650920dec1bd039a00e24f4c0652679268e83b843c9337311c0978c8a92ef266c17282f3134524ce4bb935712f524c614a828702151f0e04b845726f51e1e224812f1ebd1e16201810309ae10f2363c14302ca1a122c6c6890c8111ee26d847a89631ddc870449f84da034c2da41cb851609fc8c4415f82be4a3200dc933031a1e1449986c7093e24c433587c30396012c00d860b16562c8409d89ce80371e1449986c70b1a006c24f8b13003a008c2c984b1076a1e1c1f586570b6a0fd44ddc1930f2524ce2ca858d0f86006c24f8b13003a008c2c984b1076a0fac3c2866b03a6012c982893302a63a1c50e8c66893f1454024801b093e02fc1cb449f893e26ec49887850cd61f0c0e981cb0096008c01d801d0b1a164c2ca89ff027a028437886f31dca1e0c820820300fa037c4f449ffa85a333c1019068893f1e1433587c3009248443c2866b00922fcc58c8b170036012c06483eb154a127c60049bb8f0a19ac3e1804b004600742c685930b2a2d745af8da5026e0ed44998e871aee054c5098d1e92631f0c28a8dd313761e14335801b009600ec28a8643027227fc5b68da91bb62b5c6e483eb16d6127e00e858d0046164c1da87850cae19ac3e1893103a6012c2ca85b508be0fe47438153093e28724ffc51516d62db455249bb8096233e28a8c768f0b012c28a878518ee1e143e18515119e04e46e948cf8a2a1e143e18b6b004600742c685930c86374c5b68de71f561bcc3c183b50c623ccc2da84591bb51e163e18049004600742c985f30c621e1433d88cf16311e16011801d0a2a16342c98595076a1e144ff89328f0b1e142c9801d0b1a008c1da8445158629144dd87c3009200ec3218a5715c62ffc5658c0095c71f0c2f985930046007431888cf0cf526ee3e180490396008c00e85150b1a164c2ca83b508ba295c57189bb15492b8e305860725a205ec4e74a458be61f0c011801d0b2618c4522867a9587012c63e8023003a16342c98ac328fa18c45bc8b7b0b692b0e3e18de122163762499c63329391e1600d80490a2a0e5c1f5801a8963006c0248515072d006e0e58023003a006c28a858d0b2624cc571878509d22b0c14382931d7e4d5474e83b509620dfa561c1cb12662b8c3c284e90a2a16342c98ac316211e160e58ae315c224cc3e1804b003e1e14335865709e2511c2da8a83031e26da541c1291386117c82a47858f0a2a0c589c04b16491e1649984c90f8600ec3218a8316c61e145ae4a8383962b8c49885110a2a16342c98a83161a14f4588d41d26a92c36a0c8e9d0b792b8e57189330a2a2c342738dc8961b24cc3e18049009600ec28a864318062c345c48e1315064f246fb4a83803a006c2c68593150624fa586c4c918ee376c3c2c44702721e12499c5150b2624cc58683ed1b912c364998ae38f86012c28a8c772192374a56bcc7715ae376a570c60b0c0e4d5256bc13928b92b2e267878494a71b1ca3449338f86164c2ca840712660fb451e84031b8924ce2ca804912621f0c52992010a2a51944998407233924ce5ff81031265294e3e1840703a6072c02585930b064d541f68a5301462afc2018c731586374426883c714fa03847764ac38c162a96011801d0b1a164c1da8631152f11642da4a838f0e0dfa530c45b0b69294e2038dc508062afa524d4a719c51f0e3e18023003a16342c98a4908fa0fb2524c6690a2a39d43e181cb00460074288858d0b2617cc1da94470eb6182c9aa8b6c8f8717cc2ca85930b1a145400e80490f86006c28893470f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x479a400c56b119a224c08c89bf1212213c0d78d4f100248e420188e090030d9440085ef0809200640080df11c126fe1b389be8ad704641b389ff0bda15ac28d49ff806e008c81681db119b103c46649bf8bda1482490c86f1133208c08c867d063621aa439c5ef08150c460cc818d062204641d583a306ca21cc33e8191092121ce08a8b1310e6064c47c88dd086a1ff2439c3ab0bde50ca188c86b05c60eac01a831105fe0c4c4118125114624640c181991072521447c481d86724cda3e6c7fd01b6223a357c1930111157e4df89048577295c57641918bea102a08cc1151d0e064415d81191b92157c5b58b6d292a0eac1d18023006a06340c18199242612540908c771ba6348c26d81331039157e74382bb03220eac01a8da9031a060c0908d23025a208a08cc1910f9a0ce40c98e870576046408a855f1cfe1aba2afcb6b16da07cc011802b292a2b0c2af8b13044e0fac9e7808918051f367438363057636f40c883ab006a3d7466f818d030606640908d2310e637243db876d1c7e1f34760908c90e73a1c08c8191057621cc5b583ad07460d9c1b180c70b7e300c7998541279e16841138e7e90e70aec7438de510e6226466f824310f922664398f5d032121ce74382bb16d62db40c88119075a0e8c19c8251049e39fca4a80bb18064f3c11385a0857706441d683a30576166c28994b30576064478d8114857721ac0c8920103220c4c73f811903e6165485f83ad07460d9c01b802300620d8c2b382bb0a8a425419c92c729620a1ca4d8f81111e24141b281af1a9e100c8b788dc857704640f98595217e064418983ad07460d9c018833d0c5e52c41ae828705763e047ee888f0ffa037c46e4191832222d242dc073071d21166d193751a3920f60868d148ad7157446641918ad606441a58115075a0e8c2cd882f95c62c82403c6b30d6a24822b5c11503220d2c2b58b208fbf3d7c49086b5120115ae08a8e87069a36a40c8855f875a0e8c1b385a10b36089c68c41919d0e04540c88b6d16d652541a68da88323046408a882f0322099c2fb855f0ad63cd43178b108ad70d345a7455f84ce0d2c0f98317292a182c14d829f0c124264127883c832320bc08c81f3022a157c0c887df03e6160c011802b0ad602241c59445292a182458847df900e525458c81f9168115ae2c1856b292a031ca22456b83e6182c041856a832304640f9855f105e04541d683a306ce00c40c88845169e1f7c7c082551b4a136442d84072762065446a485b804600ac044838b017603046d18ccf18ce4e341f24845869a0452420c42911c920be08a83ad07460d9c01886071c960a1ca4a8f81069a17ac1b2840527622372403cb1703f22cfa3efcbf303f2351a2afc037004614540ed4191869a2d3208cc55f023217ac30383ad07460d9c1b280311c9640b4770828705821f7c7c08841080a211208cc1910abe046408a8365100e0d1c87489150d6a23e425a88ed085219fc46e4807822a2c440c846af817e09320c8c191116919fe2fa94608abf06445af81150cfe212a08cc84b10fa04640c88b5f022a0eb42af86af100e181ca4a85c116911abe01586090d5e525405b9382900f2c4445a46af8b060eb430486af292a16fc1498fcb28891abe1a482528abf06445af8115005629142af833b016e1abc40389210d6a1aac48091511251201e08a8f5f0d621a9c8a889248d5f045445e88b90d461abc4609151115d04660c88b5f022a046433fcb210abf0eb41d1855f0b350cee52494a7047a3312103cd770476336a08cc11516be064408c820706761d4c06094088677046408a8b5f0322081c1d180230cfe0cec0bd80a68677045419d8d6d10fa08ec05c8cce8dd30b04725467f875600ac01a8127016e21ac19d8d6d199e345411d8873105e0434052880686770d344ff4207875600ac01a822d06761ba442d886d27721ad4355886310e23b5c7198857024e02dc4618ab11ada333c57f8c66823306445af8115041e226476b8119212a02fc7f388b4823314541068e85040e083c1d5802b006a032405b81190cfe0b62742c3ad074600dc01182291d0a385a44ccb5f041a14540c88115006e008c776889904523a1693181dc91333bb41068207041e14542c183ad0746167c44c80bf116a0eb41d1820f075600d480881271fce16fc2ad90e71d0a063c7e15011875a081c1078fcb0b7e3f9e1a68dad17e646e46674fcb86ce0d8c2a2855b212a38cc87348998056511406480b71df63fe45a7834d11313bb628a83ad0746166a522c3ad074616fc2ab859a83232d7c4258191022a0eb41d1859b0abe3c6a374c3ad074616820c8c84b05722d7c0c8835d062621aa19dc3ad0746157c2cf4191875a0e8c1b3803100560a6c148833906760cdc7c09495016e3bb4374820f240200d41d58127019206440c689c3148a50da0c8c1911f87270c4114eed85220a6ca4a82b9052e21ac10980c104592d7e5af8fcb1dda0d2c7e14eed822a2c84776884a9f972d7c7438b6b16da0454a4a8da9069a3f0e42582b911693e560c783269ebf1ac435988fc908b037c4224b5f96be04547438b6b16da52546d4834d116a3a1c6d483ab006a0d7419d8337024e50344514b5f822a2d7c589819916413d760158183016d38eea548e3a9e670d9c1b1860b0a82525473fc28b1cfd3c6e0cc8b1296f7) (ReplayFast.packedGroup 6 0x226e90f8d8e91330a3c14d835c90af0d8c1c6838f010a159a420c8c310ad20de1b1838e890f0d8c243483596562412417c3ab0d1612fa300c515105d045642086d3022917862f08837093a20d22f0c4a1094e2392156c5e1055a41e430048958be639ba418c36706c620c2449c5f70bbd222631785eb1fe1221690288a29083241c45a44338fea23548ee8433108119fe1b2867e910717d41b2848d081916ae48e85ab1215220614f8293292d21ce479842d11d1213e0e7884e8fab0eb41d1859b2116168217fc3ad07560e8c1b38365006a04943ea82ff10c6177a437c919111e0bcc45a486d875a008c018802b006a0d8ca0c94ad0b79213e1b3884e90cb0d9c1b2826726dd218e30386090d9920f620788ec8a9324544858549120920ee121823d199120c60f3855b0a811ffe146829d04311fd646a87f5086e10d447e47f58fea20c43ff47f18fe220e4472843911dd1fc63fa87ff085a1fc207bc3ab06ca0d8c20e8f2b01ee130a41cc431085e23f219ac5ab066920ce1d790d88cfb0a5433e483188662342417c57b1fa9201e0a78ef2900713848ff48018782385a3f7c6a10cc11fae1618e8c8fd30edc7bd41f1849207c23f3c5eb14a51c86133937c81af1c8406b47df87a24fba3eec04326151f360218f0a8cfb0a3498f4209841e0822339c3a720f919861ec8e028ad71384769448b8bf2483a243c083071d103e21887fc823304643f3880b01ba221208cc119102e037c3ee4311838e1472183c33705620bf41ae40db904e036c3ff42b586ca17f42064119a96a221406d87ee814f103c09480a7060e0ad408c84870622101c2454311822a046444c840f056a1a9c3ef4119860e0c4408a8119113a22d228dc51718ce04b462141198232029c2f582b50c0e103c094831107560e8c1b38365249e12140c2932b050e3cd43308635025200d41d58121127615ac339888101b61fa208cc0a70bd6103c0948119075a0e8c33e86770faa1ba2183c2b506221f341838883117a029c2078129023204541b38365090e2c0c19089230bde146a3e6c0a7081e04a408c83ab074617ac3178e6f0cee0a1c9954307814e103c094811907560e8c3e69239092e1fac1838dd508e223723f5c40f056a1f7e05387cd2472224c07088e08f9b103c15a87cc890f0eac1d1836510e6125a183c40f05ea1f7c7be42b5a05a029e08a8311014e2c820c8c12907560e8c1b282bb0f52125a053c40f0252046408a83ab006a121c0c882670bee0c1c0928e6f0fd61aac43188a7014e0aec15a8485100610dc47140a784ce17dc73781290746008c05383170ce6061441d47eb84ce17dc737840f02520c4408c81150746008c46086a9115e200405383170cfa22fc24287eb086e22a2400c311022a099c2fb8e6f11821aa44578035081e04a41d58119060e04941b2836305760ad424284e30fd622a420e842b115506460c888988a3703844544191822a0d943558191081e046428d867d09161f7e207812902320eac01a86e9024a48ec48f46e982520e8c15d91ab018a02e43ef86e91baa04bc69247df9aee04bc68746e986c61ba46dc8d4f15d6336a374c363025e346c65593851a39146e207812907560e8c248851b02520eac01a848b1c660484716856b0ce62204070889a8ce70b9c41e456b90620384419451b87560e8c094849106ce0d9401a86730916182471989230cc2048459c8839021a228a245c8e301c22252243c40f0622045445c851b0916121446f8487022a103c18888b90a36121446f812902320eac01a8307024a0ad406e87fe856b17dc133812907460d9c1b282b5117e0a0433091ab167604ac59343078bee18d4183867889170d948b781190cfa103c09483ad0746008c2b587d509160c5c05382ba8ad7237c08c840f0cee17dc243448b91be121e0708890881f0c4408a88230ad622642078b210916121c28dc90311f9121e08a8311104615ac44c840f1642122c35a88f8881f1ba444c856b1046046408a840f09161b7c44e440f881e121c1888119022a0d9c01b8023205a146c0ed46e9881e04544118889090e0c4408c8367006e008c954851b8bda20bc28d4487890e44ec24388990ad6208c08c81150dd21ac4400811509160c642fb8ea710c51ba608c87df1045121e41181190dd2121c3efd4c510d9121e37488cd0a062424411856b022a22643ef84870bfe0c4408c836706ca1ac4355892912462194403831e90cb219443749098dd222642b58823022a122c483c8f912071ad448a4865829a08d2431c86312061aac47e48638d6a1ab449246e990c62194374884a913b247435688f89113181c2b5836706ca19841438e4a90cb218c2f588230ad6122c46685031132046408a88890bb22cfc33c831b10c922262f5860706ce0d943308f350dbe18d444481af1a8e0b9444e86ad114d218e48c88cd113215ac4118863111e0bcc0d7814f1a8d233644c856b1046046408a88cd06ce122c48492e711e21ad44834909937e2412466c905022a046428e8311105d15ae2b58899862222d2438c56303b515ae41181150ad61acc0c788f890c7212c207c40f119515ae411856b1132046433e831b022a21b435a86ab10c621c487c85f510c210dc0c587e2913315ac41188010229213e2fd8520900f0464a624801900e2c7a2b5c823113224842b58801062a)) (q (ReplayFast.packedGroup 6 0x4543048367004600c4015803506c614f4a56868905263cd4153818d032604620f0c0db07460eb405e80a70b36030c08a86c30c120eac1b3836316d6064429e86891e6a0a9c2478dd3031a11aa0c8c0d91215045605e858301b2232c05386a106ce0d942a385130aaa248c486890f1116227c31582ed281d036e05e80a70d96030c0c7822e81870ac41d683a30b420c2c3ea40bd90d6232c1b380db07d606441c58083017a3a0c3fa40bd81b6064405e88cb01860e2c04283630abe04546de8c7719be2b2c6bd419181b603640c8890d11960fac479836506c621cc21c91630ff106460c880db11960fac30584331196036c1f580a7018a2c94119840d1171064606c80db11960fac05383ad06ca0d8c0c88bfb0426078448685bd0d1a107443941e186c62d445a980991196036c1f580a706ce0d940f086d50cb608ca0f0c09906c60d2c0f08f751b790786465883101b60fac01b80230aaa078476e42139dbe1bb471f83631b823eec05f8cd68323036406d88cb07d60d9c1b283630322242c4188e270a8a212c14e865903263cac3f8419181b603640c883ad075600d41098bad093240ec3b286ed0e06027c846812902aa048428b4213817e036a0c8c8cb07d6036402b8edf007a1bb4378875d1dca0dc441c807681b7232c1b1838f03220d8c06d80a5055a31bc1e2915b0322036c052836311960ab463783c50106036410942ad8252232c0418363013e1bb47c2875d0ede43841568dc107ca029c1b184d109ae36ec6dc818d25410ab606c83c506d62a941ee40db855a232c04180a707460d941b1811901b6102c20385f52136107441e419181b20d8c6db819118e2030405c8bfd19b2015c1e884990eca1c0c8c18d7483230d8c6db82af017633640c88498855b232c1b182ad071e07840608c71031e1e4409c8822855b232c1b1838f0182029c1b182ad18de078415a83c709d236ea15ac4c927850ab61e288cb010603640f084c907ba1db43ae8213881e0daa0f0c3650f5210ca0c8cf930ebd04564518de281b3232c1d683630a4a078406c81911b7e0cd46f181151b9621ac4278567010a0acc0e18c051aaa084c02b807b03ca3b942df87712389045608a80d91196029c1f586d5056a10ca0c8c115075a0e8c2d080d907460eb408a859b039e40fc06c83a3075a04542cd81cf0a42219431385fb0622099c053802305c60c2c18a921305fe064408a81e1014e1a844138811055a20aa290c3a3075a166c1478e94822b03641338525014e1484188866b292e0a3c5b6827d0a2a0454440452181b2078429283351bc621ac4278115a986159a06cc0d9014e04540c7858a822b03640c780d911061484053866b0cc619a408a80a510a6218406f81890fc504561d5836706ca00d40a9818d02f6045449181268a43036409481e10a4a2dbc19a8de30a42159c43580a518f215242d58895031a04522d5c0a70b17063436a454986c636fc46584c907d6508c6e5452183c20d8c6df80d90252232c0f98085180a00fc02b80790dca3e147d08c79014a21aa19ac5470a922dec28e81c710d50c462a48547119621045bd82f7810a3e0a06cc1e11196029c1d5836706ca00d41b1822f16de2dc46df82f701fa121c041887d180a375401f805700ee1b94387840708d6196c6d5813b1016205c06c8d7d20aa3f9469242f783c208bc5b88b6f0a4a046420388cb06ca21f41f5840b0bf2215a117c365045e046420582a7875a0e8c2fa85f90b3508be05388cb090e020c11786570cc624c40c993051e6908be4658487014e064c36a40db81b622420f0c22f0b060d9c435884f111e078429085f911ba037c07087fd0312208a0f0c583045e2454435884f06222dec42581e1111e029c35090810f761f443ca8503035a0a9c17b86430b161e9c39d8335116a19641728884866b149405386a106961afc12d891d0b560cd42e3852a85ef223c48c886f05ee063441143119196158418842af906e232a117c6e90a92149446580a70d4221ac48a89050bc613d4117850b0efa1ef415790811096223c42b81c3113908be117891910d61ba42a485830a4a0eac1d181ad046a02943e085671b5222bc32884951ba51f06117886b0dd2160c0d68235014a208c48c85251196029c1d583a303e6021445786d511f212541a5846f1b4a2ffc849825c8f23029c2778dc4845f1ba42a485830a4a029c3508915120a21ac27a85e3045e159c4258b6b115e0abc3e087910a1606b441a92030bee39bc08a422f8bc6029c35094c3111e42043e08791045e142a374c5830dd222f2461d3b308651ba6053866d075600d4435831b0612208c09286e8917b149445e48c18176336245ec0a7115e22e61ac86d4915f232c1f588568a9314942a44881875a0e8c2cf486d814e19ac5a68b4f292d21062a380a7075a0e8c1b3836516f6168487a85f30cd60724440912f10da525c35f892310822d32440c0a71102151c4658b77292e0a1c19748aba0e631ca43ec3ab074612542068c408cb321f445a440d814e0d942fa840d0cb23cd2207c40f122922a63458f2b052a3cd243ec25510f9229e0639346856b0eac1d19251092a0ad2243c3eb090d11b60f285be88d711ac470882b08da2402235c96308d6205a451c36706c61524763855e88670d941b1843311aa1fd447e842722c623ba44ec0c50459) (ReplayFast.packedGroup 6 0x1fe440b8cb9008e1fb43d38bb8902f205c65a47f98db6030489e87f923a235123fccd7f0f2e2f9a36dc3670182024c36d8cc51972033404780c1008e1fb45d646db8b161b6c89e8d3c8db70174066808f06be011c3fc8047078a35e45f381f9280d0eae023835f00ba1c841cf86da86cf09946bb80b9227a336a132c26507560d9c6928d0f243602e46554367a0a604a406080b906ce1c2c5d2480b8296484a132c0c10756202c13280b91951099605c83c504ca2e9240bd22f175120469178bac87570f141d5480b81820e8c1b3c36722c22efa1d1c3a3246d1ff602390b88e23487c6aa43ab87560f7a1b2c36522fd1b6e09680cd011e067c16486db0e223e9a207c05d081d1fe67f9819f24891fd606080b917590c5e11d8d2505920c5c76d8ddd0ade13da3f8c4d50e711f8e2778bba8f6705545f684111f191e563348eb1178d0dae2c180a3174a2c3c5e78ff3178e162c71f8bd117921db49a9415b8172056c1e28bad04ca32e20adc3c10f2a1ecc1b583c502b60f7a3d9c05d011a0d7c5eb80471fe61c840cf86fb1c7e15d400c876d180e03348bf8bc30b7230023cacd3d17ce52243d987948fab486c6bb47d1888a0ed23d9c5770b4e056c8bf915509b61ecc3e8921f1aa11f462bb8363207635643718e5082b702343b6815b1c7e3fcc69e47c19aaa487c6be47bd8f221b0c33d8531210d1eee1d2869502de131a3d9cd790fbe36023d4c45b07691e9e17f8ba88f2f52243938cc48f2b015c6bf8d5719c60b2c728436f9fe63172157c76f0ae63b8c7238e8f0c9e1db43ae876f0e520abc1b7479188b615fc1da47879fe6318a251c23d2112128c7c7477d87823752318c23b18ad0ab61de85770bc244bc1568fdf0c611c863908ff28e8715dc803473b9a86162c6a041fd8aee44bc0fe4739a35201ea390c23b28921bea38bcaeb17cd1ba611e90828daf007c84b46c9999e32ac7d48cc48d87148433fd12f1cba0ed232dc3e10ede1ca48e78c5685f709c432682fa8cb3023c85146318cea166a0ded0372465008e01181bc80c3008c03041cd80460732313c0231471178e0118f1e88fb008c23e40f1804603c207cc02301f117860118e5e8b8f008c6cf45b98046415a2d5c0230e41162e011939a8ac7008c9bb455f804641922a4c023250914fe01190328a7b008c2dc452b80463c32290c0230c6113de01190e48977008c72d44b18046394a24ec0231c550ed601183b4890f008c70e4039804600e2235c4bb006910ce1138fe2884f434c82a42ad80460ef472f949f05590bfe17f87b6881f1ecc806440d84760c5a202c44f1fc10eb626a8b730e560f8218bc2c9089e056482786fb0e1e1ca418b811686cf0d9c7f943ab8ede0e8e3c0878686e31dbc3b687291c7e184c0078e5686d712c47f943679c7e1db491943659c421db21b1c5770fbd0cd632684db1eb64552199ca41014a26da18bc01304390c568449118862318fc16f430b888e133423b42ff8ede1ca48e7421387fa16d20fec0230aee0f0472f80932736084ca4f8531158240240f1d41f2131056e020805706be1db409f876d02b61d74302836e82b702340208057078a0d7c3b7876d0ee238fc3ae8ee51c8642341b7836d00f2078c19980eb03fa1b643a487190f3614ac27b83a1222a11240ad42f7867a1afc874417582ea4182167c45121990ad61749108855f13d43cb90d6855b08b486942a7869a097213ec03f09ae040c8634265a4523942131c3c7280d094e858917e845f04f43a14213804615dc04a83bd294640520f7cf23069a1ce20f4c5bb1ff507863bc8736835f4f245cb41919dae1b4a09fc26304ca1b5a095c31704f904660f385571d39045604b84611e8d03de1fc83fb20b614fa06dc5f91ecd036601183432736247a061c12b0e9647ea05ec10d027e1c5c16740a7804607a40f78038806f1aec129403580463de49fc869a8063448c74e93548057010c28b80a08047029c015802311960d8c1f5838d0c2a0d9401884ef080900c601880231196121c3fe842b11b900c6053802306c60d9447684e90839008e05e802b1196029c018855d0c2a036401a8023006e23b447c8365084e1ea446e4023817a008c1b1826716a24a745b18b3f0826030a01ac0d90056181c053882f006a3cd206cc02b0c0e029c1b28363083a22a407b403191960eb41d583a300620d8c453838c817b00ac4658363010a158c1c940378056181c46580a7006e008c1b1855d0c2a076c79a882f017a352c6a8841311d902f6053802b0c2a232c2ae83650186102c05e40c3910e239c0d78846817b2cac478842711ad00d601588cb006e008c13382870ba2188c2d2855d03b620d459f402b91960eb41d18363017a00d40c8802b07d6166c2aa838c805700d401586d5014d00d601580bd01b221b401a88b10186099c134888b05ca227a061c0d9006a030c47980bd014e198c1d594971cde183410f891111d212745b340c381b200d448680bd014e160c46583eb0cfe511446c94970c1a10a44744035817a029c33485831196182ca4b944507d6230a015c0bd014e00ac3648669006a182c0614035814e00ac35f80d9122202f433486c9006a030e4619496806b0eac306821f16ce060c2f0402b817a232c1d683a301b616842cd80c3022a078401582f7171100ae06d83a3075a02f4053859b0186))) (q (q (ReplayFast.packedGroup 6 0x4f3c0fd8bda90d73a7405985be90cb02fc42b4861a79e25c20b8c5b90d3605c483d8027023d215e00c8c7090a70a1c14982192665212e2f081cd152d20d614b8e9d1d7120be279819a904f089c72c4811a7b617823fcc00717cd09ae7c2872904d51efe0a7835103351ede97b86ec8f5304e498c47738a2e40123a1c139200900663db876f1f0a3dbc00c473b877a48fa2d8c227267511ee34987be86df089c8b5436d831e2a6200cc73b0031040690d8c568033040400c83c50ee6015c61792d30b620f7a13ec3bd0e85040600c827d02020db423d410184fa006408083c527820db464b8c9306c6326c1b783e286db09f4919876d1c7e00641b6427d80321dcc13e8c728f0f44cc33186c28ee700644238b928cb31a4c81344a3899a4c5a23dd21b18b90dbe3b68e3f06dd0db67f98c568203006408083c507be1db471f836d00320f141ef87711dca02ec8618ba086db1e1c61e41018202196400c8811003231e4870876d0eba1dd43d7876f08f60f141af836d08223bfc63a84a318ad11ee05d801908f60d7c1e2936521c21dbc3948ee30ae22e6495392b5171a2e440b08143171e506c11e8445104e088223dc019192e11ec05d8b9e88f700641e287b70ede1dd43b687af0eba0db4208877302da11ec630477380320d7c9678c9e820300640808773187a00644254773820219668e88019185d16c600c83c50eda1d743fc8c748b53007c8ac4101a1de0402293c57b0f5111ee2ba823d1e2616cc2228681098d040629380bb0201056e2ba9290820311ec1de809500320f141b48ba10cb2056c5cd918f08a2299c5c883b5171e0404340856f171a16cc39692dc82b700640ad865906d2233c24d841309a216a41f285b10eea51bc5d14659847a2e3a2d8c4ef26924864577447b817616c400c83c506be0da45d08b99173605b4870876f0eea1e043d78b8f0aea08f478986590b6611145c68681098e3c5c07984e9247652342018ba308f62e422d8c0190b621dcc63d45b1803220d464c45278b6220bc05d8019078a2e845cd85271dfe438420890a8905f02ec00c9049174116c641780bb00320f145d08b9b0a4e43847d28775009e1ebc96d82370b6215d45c7482f817600644178ba08eef1ddc7cc484f814e52b2425d13d18c5211e05d8c2e90830b2442a483da896315a080d18f028a040241cc34920f511ee094847a906f11541da483580321dcc6394831a79230da417cb9922fe111c3b78f13171d20ae0838e92904f0b1c09148238cae1b3240bcf850e5209ac69e47738b520f1426b83dd0eda0d7c90b92d282b742943b98019185e056c408c0bb17251fe69618efe8fdb10449e947e3807a3bba3b9d0a50e77006489e8c568c0b115c0a2904c89f315dc79c4499a7d6438a1b3c04509b6528217fcfc71e7109061ac822c847f1a347b5415b803248bc627413f88ae3f5a075c80b030a1dca00cc0c10172056c17f8147027e414c0a88019047e056c27180eb19b908fe0ad82ff028e414c1df8457078a12543218ce107be1dbc66281a59dc63a3a09fc0c1017200644088cb881d702e407582ff0172056c0a38457077e0f141ef876f1dc64f245d58ba91d1e190c32587e3092903ae9e48bb680330304075801902b60bfc0a39053078a44fc6bf8d3d29122f9a075c01902b60bfc0a3905308ae413406083bf0b72160c02e8093078a4f0489f8bed0e7646446ce401981820062056d34b20a9006600c836905fe056c1df8093015a0d9c9e08c26815b0da417f815b077e024c1b393c91bb900660ad82ff028e115c1e2805d07be1db471f80ad02aa048406580190eba455c2088f8d2782300200cc3c500ba0f7c3b68e3f015a1d748ab80eb09321dc4772876f21da08fc120921b06be48bc00c4101a77e138c0b2868501e64fc200cc605011a00fc7d1813f0032040427c81a48f833ef47284367a77e13dc271816501e63a420adc0c102b50abe7f98265847642720adc2af06ce09940ad81410172414c67f8c2120a646dc6cd42af8172099466d921b1aee099606087c1055e056c13280b90282414c67047c182b609940a09053055e458460242af855e02e43e091a717591f068d3921b17cd0abe0ad81ad04ca02e40a087c10fda09440d683c506be0abc1ef876f1dc64ad4667833b198a089418a8e8f08d225d23f6c5a7055f0f141ef8bad055e33123e0d21b0f6745845f347ad81a6049a38bc6950b811b6e22384cd1eb645fa0adc0c10db602e40ad88108db702e40ad8cb886d7473c661415b82b61edc02e8f8a82b7056c90d8d3d01821c5a0adc15b234e030436d415b86d61eb40ad87c08f5b353c3d3d21f1aed056e039815a86d70304602815b17fd0c5e0418acc85ff43bc1b380b905fe030418b80b9029a03041df83c507be1dbc771876d06be0dac5d485731d1e1eb43218ef517650dae1e283df0eda1d7471f805d243642348ab900d0f650c5e5d2921b177d0bfe18b8d25062e0d9c0a680c107b20da482982ff0a8e0e4410b8bc3040627ea17fc0b905fe0d9c0a69053062e00fc1b5922d19510dae687921f1a150bfe1b3814d20a60c5c05180c101262ef45e58bbf05fe2f3c0fe836a8db744f45f3431786ce05341df80930db6054482980b91b5633846be8ff31c720c5a36dc0b90db6030460287119afa1c4467046db8172033404780c10db6) (ReplayFast.packedGroup 6 0x564a55931088e7463c63a8c4f18ee13440fd847307c9210625882fb0f8643fc42088910b160984424822d10aa490455848918796228c42b92411a8e342c4488d5891474d746a84841989e31dc6338c4303f6228c63a8c570b16098442048a387960564318909e913f05a403648318bda188a17dc2fb1062336c39d8cb891374af4151483185f60f2c4188499246652ac9c6489182622242418d35d1a9d0bee25890ff05f630bc6278c7718fa3c640fd84738eea3c248d78c5685f70bec20784b121fe30bc6278c7718e631d462b81fb22fe1cac8d742fb896243fc23982fb0aee30bc6278c7718e6319c62183cb03f604d41b2911118ea1dd479c8f091fdd11ce2398faf05f7313c63b8c7318ce0bec63e4473989e31dc6398c6718ea44dc0fd84cd0ede1dd43c08f0904ba4f4423944b1808e36dc418804718de335c6a5804521c63e143b784b1226e36ea258c3bd0aee12c468d8d73047647c48c78da091230f2c26a8e21216521061168849108120c602388311b6d21b6116859c9063011c6378cd71a9612646dc47c1a26e37fa3c4ce9d0b851d3e146841e8e774fb48714721878e0f2c674470584760b2417c46ff844e15dc1b7866b161a0c9c18f868924b9128e3b7878109450be609a82f925ee1d3a372d25b106a1a6c58640f181e20a8a305c06301a200e209fc3bd028a04fa255c35909e5103e3358bcc8667089c92f42a18b32148475141e18b3a434c85641af87f2118a07ac44f0c15011e02380f520a645dc0a681e081eb06bc07a80970b160cca07ac2a10032311c0d782a1003215dc07a83bd09ee025462d8c331fe608ec37d870f0e52103c8c78da2881f04b47b091ee835f0a8400c81af19190abe09a8c4684131a2436541af854200640d782a101ea00645948047017630cc2078c4708ae0514826820919220abc6d1889f0e750abe1508019017630cc1a682af18b5103e02e83cd0032113c0668159201a103c37d812d0e1e368c08b8675044e0b1c8a4834b04ca316a023c0470665125e2988864811f1e447618e58808f0a8400c83bd008e023c22b85b90bc232f443684aa85070ef414185fd0cde125a047c04705420064418808f0dca02e465e46e590620a84023808f0aee0ef404984f7017212ae00c8bb119ea015c3e0408f80320d7c6198c51172e2ca4623805700820ab40478c8f1c9e1b949ca8c5a808f0ef415080190e0a16e402383bd0b7200646e3845707a200640608145209a3144648841309a6316c0cf8ff30e4208ec37d86ff073e1ca43c484ab043a055416392f28e0b15dc1de82a11062224404984f700321c14609889b1ac91c1638280191a39224600c8c51172e487c62d4831854222423b9c22b23bd0a8600c836905420ccc45188a70ee6115c9368145231a108c1048830913f100444f4831803220c244fc05d003240d43b187650ed21c0c7f98d910876365a418c369071a371c2098ac68413115c0d683bd0aee143c28a859b041216c4337865d265a41523b9c89f1062228c00c87731b1e414468948a7913e229a458c949115f114c205470580ba1c12453c0191a9a336402288a69153519c2e048a795ae35d2451c89f06660ef400c8577231e12c46d18cd91a3a35d40989004913f02ec150489da0620ab244ac3bd0bc2115413e85110a32529242bc22d26891ff60998d34854300641508bfc8e87392c14490e88c170b2410042a180ae0ccc04c8e490dca3e1406483bd0bc2115c28b8fa08413182c150829b0c0e2d1c1048ad48cff05bc79d433380320ccc6e240d783f2460c16580d70df90cce00c867f066603d233fc67f01ea3eac3788ee50032430c5fe467f8032230207ac1e100321d0c07a8c8b22ee358c0608c11243e36321d5c7910cfd03d63a1889110ae227444a83ab01ea01741e8808d00320d7c8c186fb0ffa033490f8bc487570f0404981e10aee00643c8912f076a11645ab8d1d1d86167c6ba822b0756368a44ec1e122ee00646a6489583c20f048bb80190b72011e44a8d75008e01741e8801906be460c16586fd17fa07e406bc0d700e9224606088568e8700646e280190e86227444888a3017232f45d8889f195d228e448889d0e8600646288b97188e227e0fc80cd02064b8c7a9807c913b00644488857078216e405c8bb1279233d244ac01917b64f246b24891803221b605d80c118651d0e00c81e122ee31c2382d2fd20191bae623815919190d8e76b909481eb006468980f51b1d078600c8dc50032372438281e110ae0064199c7431ae90786382805d00320ccc6a681fb10da368c0f08dcf06c6371c7cf876501821bac7328bfc90db030400c886d06d20e4410b822b13d50cce829812906d203041c88332911f2dd46a64705803237242c187050032336400c80bb1efe2ff2445c97d031a28c2443c31b25d922162df81e510c9220ea0583b4910318bc35e867a8ea31af487441e1869a193426c8611054e078435c42fb83f604ec153834d0ea20bea132c265230521969ef85be8e0b21943828c3b0032031467c487d906a3de2382c70510ca0314418c01919b11c164328c35187221f45c5803f1c9e1b94382883128ae30b2418c87d1716006461983b90b7220c243ec019018e30ca436d3cf10da3052439c0950a423a8c33d85cd0bd621bc763839304e521be0ed84ff12cd219605c886490db)) (q (ReplayFast.packedGroup 6 0x3b9489080dd0c86499c28181b281bb337438d80dd0945094e2bb853327b503860708253008e0bec5fd42538a020384023833501d2160c0518253078215dc04983b508b21e44020850101c2011c430912f1d862b043de8663114e469467881f903dd229e668921f1add218602380e10a02335c02093a3243e3622129c50101c2011c12983348947128c8bf4253808e335c129812b8256361a19acce7243e3612095d21f19d1038617d80e9078204ac2dc850103d603845f983c10b72024c82d84450b06028c5ff84f9066a07ec0f78c08866b2ed45e58c2b026a0cd2095c2fb01d2140445381eb042e038404983c120b60c44467886103f602964f689f3014a25c417582e705de27bc4fb8a17056204aa467cbab1b4e2f045fc8be510af0f2c0ac885683d7024c1e0905b0aee07aa453c50101d2160c05188a70357024c1e0905b08be11842bb8533225e4f6c76181ab1581229e07082fb072e229a461c4f31599229e10b89fb03f6300a430cbb5184a2f2c2068bee90ab3b5c8f982da8357198c0d590168f370a2c29c886482e3024c1e0905b08be118493e85771f3a14cc761824b21a62b0484c82db014a05c404983c120b602942bb85950cc61e6a262c16f0d2a131241ec6b305d236ba070c0e10a0203a404983c120b60bec2bb81eb107901be0378864907b085c1cb93cf13f513e62bb912f01260f0482d84590f2213e434685bd283214e412685df0672198c36685ed1581141628289f48fe30e5c1bf41eb9f3a14cc3f681eb10c91fb62999099070618e4a4345f999b637446ec847180a21fc2185c34d0f4903860748583014615dc89780930782416c22f846105f60c2c0708ec3042e14043f685f30bf24f3c23887a78f4e336a238c39713fa11c44fc47ed8a0203a404983c120b615dc89785830146038480b84fb0782024c82d845d0aee117c3ccc8650dcf0a7420f92bc81c303a42c180a3061615dc89780930782416c22e82fb158214040d590170cc617d42fb93dd042e4f3c50180e113dd140605c80e8861715dc89780e901260f0482d845f08c211742c180a305f614042cf927f1d8617cc321901722f60c2a280c0e90126160c05182fb0a021b9c7c180a510c114063cc80e90aee44bc04983c120b611742c180a305f62b040d590170cc617dc9ee8217014a27320d5c5390a0206ac432479981d2024c1e0905b08ba160c05182fb0aee02943cc85950f36198c2fb87ed1f3a14cc1258f7921311fb610b89cc8f3744bc230867b202e3dc429c85010ea616fc01980b5023d1e660748093014a15dc2c180a305f62b043738f8310c10c2e2bb912f0b06028c22f90171d8613ec2df82370e360f2c02880af0df61bf43c08ee51cca376c1858dd28e37336c36d8cdc81d303a438d8d4c8e770d24874471b81d231c407482fb17fa07e4022901f17f91b9e2bb912f0a2614342cb8529a02e416a282ca0d0d4e283a12bc06b203103a60748c4f01d20bec12b8bd6855b0dd475c91e481d303a42c180a305f6011c2828529172a011437382ad246a2eba373c2fb008e14142948b9501d2303c8718b751f0a2fa43b7858b226e3032294c2fb0a0a14a45c9452f869a13543d2452981d2160c05182fb0a520bec06480e905f614143e180950b160ef42f0844510aa2f246128b75046e4a1a282c0e90b06028c17d85050a530ab406445058a0a4f3c26892248a0b233c12b80e9012a162c63a425785f60324074858301460ab49e7901a81d30bec074825717ad10e61f290030edd095e074804704ae356c6298439197e1c4c6a98f9d046e2bc221cc0e904ae314c01e944d01d2095c62980471ab6359c9fd82371dbe3c047c28d530ede14cc84c868d1e3235a212bc0e92192313a074c2fb0a522ffc12b885501d1095e074825700a2408a12bc0e90a520bec02385a704ae10e406480e90e76229c9fd443983fe2e145c390e316ea3c1c37390230dea3dd4007805300aa1b74155832b1c6a1d24282879b087214bc2a8425785f61cec074852919b637449fd82371dbe1bd47848f0709923c0c022868d213217942998d37183e36648f882571b6a0d2c33586d08a534324074432d8266112404d40e998e603a422384cd078e234439d88cf00d645fc3b68745065a14cc3f69098865b45fc3b88ee5279e3d2a074c4d711a207e439d88cf107a160c05182fb24fa01ac05480470b4e31dc7ce8533049642641c18c7502da3ee433e8693096a12e420a906f0bc23b0c46189db1412159c50382bd058613d44fa892f0a520cb407487990e360572461d483058231f48f68599149520f6468883d118645fa3f6c7ed0705235620884a8907b233c39d88d103fe31d49fd8237272220f2468c2fb1725233e17d80c8919b136c39c48c38ee23b949bf473b91861cec02382fb271e302a39dc73b1185232e7f792da9187011c63748bd87964444858912c84a7094c89648b584a63992453c23716e90bee05d82fa91470d2c9804891881a35d2420c6811081215e11d909e908308dc84a44b184764e3217dc0c105f511ce67b8e0b1a6205647cd42fb85f6336417d84b121fe35346388dc903f62bfc6ba42fb85f611cc420918f185e32e466e8855878e4d72420c47309620bec3e1884110ae32e46678cab19ca3d5c9654841985e11ce25882fb0f8643fc4208473231e0f2c45192411a16) (q (ReplayFast.packedGroup 6 0x20fa467c9c713ae27244ea48cd813e328c88b8c9a916b116c95848a789aa136c6118c931e02384a446c06d09e5218652c93af15f61a9c55748578c1a49d241fc1471b5d208e93e87f6903322cc172888c8fdb208c80586cc8f7b137426b8e188f4f2a4c6d18da71b5e1354566473980ca44bc432837510551c8e3918a8915351c8e39182f305da2a3a391ca7305d229e238dca8b160e0bb454e47059b46369c1e391170dee31aa37cc2d710a917e62cd859d0752008a2b1c28b034e10c40ed452f8b76498225ed257241612f4a0c4501a83209342e044f9884e368a267ca75151a0b9454f4427884e369a251c6d50d12402a23bcdc91bb6445c6e942af855e368a23ac2a3072e51ca218c7ff0862086219bc353258e0cf484a421d9b5e087419b4471868a1a540f7434586920d142e0446da25e3ca41ad8f11086338c4236421d8862087464d4431827a04c469c44278daa36bc26a91ec87471b54a188daf066f25dc4cb898f13321d644c643359b8a371c32684cf149d0abe69782af19150c4680b812085f70d9468a42f98b26006c7548521005e0752141c987147625e2138c68d09d21b4a131c397136d094e57c8af50d562ab210ec135189907fe4b892e913a107be2de8375098d07ae412881908621f6a0dac1370276326a0b8cc7d1bc24f146ec41479446293c1798a328257109c2ce40e9869628ba06bd25720b20dfa052c0a505c2029414483371d2a0c9a052c32506460ac474a403b80760bec5fe803b1a9a00ec2808cd9243e35d2047c05107aa44ac37c80ae8077023c023803b1a95023e17d803b008e2fec04780e9014a00ec02380d70b06028c0fe80930b161c840958cd703f2010490f8fd902b2344206bc0470076023c07480a50b06028c0fe80930b1615dc09581f9028e115c0208773209a464c668852f19e1029601d80471a9600ec074808f05f6011c0528bfb20da024c2c580b90256335c2388dc2814b00ec17d804717f60bec02380e9011e00ec10b80930b16140405280d71b6637f46968ceb081a3622052c047007603a4049808f0b16140439082fb042e029406bc1ff072227ea052c14708ae010410b8db319d601440fc8d89050609c441f80d6807703a4049808f0b16160c05183c10aee416c229803b04a644bc2b1827c807703a40478577249a024c2c582fb014a05c4115914f00762f5c05c93cf1aa20f1c6859407197105c62bb82fb01d2023c049924d0a0202942c5817117be2ef45ea8bd3081a2e9a0b8c0e901260f0482d8577011e493417d85010622029410b858b1aa20f1c0da83de814b0bec074808f012615dc926858b014a02e460181fb175a30045e1885717cd03765e1840d17cd0296074808f012615dc926858b014a08ac836933b0a0602e406e81ff008205c41e381eb1a1e501c66241eb83fe010490f90ab19ca1c8c3ba935282e335e490f8cdc81bb01042bb924d0126162c0fc8cdf1bb6098c69140a585f6085c28080dd03fe03a404983c120b615dc047924d062202940b841b399ba14bc67241719ada487c66740dd81d2023c28082fb042e15dc92680930782416c188814d01ba0e5c0fc896b13e20bac173897281bb334c90f8d70811f011c06e8d4b01d205c4836822b0b06028c1e0809320b606cc04782528367037417d81b317ad05c606e8583014603a41e0809305f6011c2bb81711ab62d0c5ec8d4903d602e465d81ef1aba16e43c883b51a1a116469f8ec304760b2456082f90f7a198c6b041ef80a20f2c0f7917e83d7011c06e81711ab60bec5ec80e903d632ec1e5805107be07be3b68e3f230634fa0f5cbd91a920f042bb85e1042e4f3c0f78d611ee202940d5c63f05b505c62c180a301d20f040d585b9043a05c40f5421d81d206ac2c180a301ba0bec280821d17ba2f545d383c10b722ef427c8bd30e0a2f8a10ec50101ba0bec10e93cd232a32fa10ec0dd0a0203a40d58583014613e49e78d4703de35620d5c2fb035603742808ba717ba2f7c5ea917f0eda38fc3ba8f090ede1ca41e38bd30476460c12d800f043a0b9c17486da835703a42c180a3036605c40d581ea82e3024c1e0905b00d605c43f641b5a79e1dd43b68f091c7e09640da833504763e646844335814a32da0daccc1047635020d9c50101ba354c65c80e1807e4e8a06ec2fb008e06cc5fd81b301d2160c05180e10456037404783c10b7241b417d8047042e0e446dc80b902960cd40ff922112d604bc65641b383660bec5ff82fb01d203740d983c10b7214045e183a3175906ce2c180a301c20374074822b0366023e1e0857701260ed422c912f011d06ce0d985010f4d06ce02080e9078215dc04980dd076a11142dc80e120da08ac0d9833503fe464c6728cab09b61ce4791812f001e1dbc3b887810e3e3b9423a84772242190c06f92670a0606d219accdf1bce014446641b385f603a407080dd078215dc04983b508b21e441158583014649f493085390bbe19c42d040dd85f6011c06e8bfb05f603745ff82fb01d2038406e906d01260f0482d8253180245fc3ba8f090172300c0fd8bad235e2f9a06ec0dd01d2011c05c872103f2335c02891b31ae5037607480e120da037405c85f881bb03a4070906d01260f0482d8253008202e49e780dd079601449d18e3a81bb01041158ce519be337426d88b507ca003c3b787710e3e) (ReplayFast.packedGroup 6 0x16a42cc92ff024e16e42f593db0fe20dd48918e03087109de06b8153012e063c0bd818d01be00ec96f8577260a198c32b8faf04ee012403280bb04f602147e4837f202e249c474427ba5be15dca2990170bbe21543d64277831e0634982817b02a600ec96f85770192229c97d94472901035e13b80df007609ec417820b010a02ec06b833706b9035e032837f082200ec024820b24c608142bb912f03e626dc4e180971f920d8c06b844508ba066c26484a9036a0c2c7b447a98f5204ec64a44a99b46369c1e383e10eea1db4784874504b22104254482f81be09dc13d80c904c6524c3a98e8124f6058422e882e91c326ac4d082e5132910e66e4843918ed0bc653f82f1154109ee13b80df00764b7c13d8049010a24e4235c0971f9223ea13dc0df04ee00ec96f80c929261d4c13188fb02c209b408f427781be09ec8fe827b01be23cc2bb827724c63a8c14582890c5e11ac2e04277807623cc03280490112037ca29812b138607fc13d8277080e15dc0ed81a7017621941ba8793033236a41a688e084f700ec06f88f30092514c095866304f617c49318ead05160a2405d82711dee09340cd8881212909ee01d88f328a615dc06f866325be0124095802103b6166401781a7127e0eac222827b1112188c2e0828908d702ec126427b938607fc05d913082574b7c04b88fb04f60a84815812a84f7025c2bb80210b52166482a8fb10a42215408f834508d609ec2e048fb8aee44bc3318657202e215499748f987ca368a479c0c901be15dc01d92df225e229c3a988ef84c6224e0b0927b023e117c319826d112616a241fce03107d047608e893e91c324ac4d489ac91bb26c44d786a313591ef622e84c685e720a440482f3101d1be646b8da31b5e137446e83e488db238454a8a7105de2a0206bc16301ad037e06f8065007601242bb859b0b3a0ea41d28f0f08da02ec37c8153031a05ec0c788e911de17c40e1808911e247b470184c106ea259c3de84d91c0923c62038de7260e259a477c153019e019442b85a9010a4a641bf88ed9e76249a474cfb1024e3b5c42a85c105ae093237cc46d007616742bb859b074a037c03280490df217c42fc81c3011223a44e181ff1bce50c40cc8da9069a26aa474c5f101a623640c18307024523668c688d90336048c2798ed703dd2366203818502ca453237cc0df017600ec2ce804900ca15dc2cd8f0f074a0ea41b188ed0aee00ec06f859b07520e9402480651e1e02ec1b189c3011216a47d8840710ca0dd4215c92d137a10ac4e0436380ca215c0248577231a04942d49299068a1be40914125824204947d88ec906c5229e1a2929288db00ec06f804900ca15dc2cd8f0f074a215c2368153031a05ec0c786d50da217c43478ed70d1247240af88a688db00ec2ce80df009201942bb859b1e1e0e941d488d906a606640c1835b0cce11b42f885f923c64aea236c1830176019423688e911db121c042914506fd23a60328049011216a47d8873888db4634090846d0b51236601d859d0aee166c1d280df00ca02ec7d688d90be217e40e186cd0daa1a3c76b81850246249c4e192bd049a239e4d5897104aa262a46cc0df1f5a00ec02480650aee166c78783a511b223964e188e311ae0f766d18da709a20f72471ced723e621221eecda31b4e0f1c1ee88dd8ede3e1404f8c6691b33eb40328857231a2364368868f1dae4a642d4812491b346340c281230242249c42a85a9257a0b5c1058e96914f4a642d44277994a38648648e0e843b261c4bc89850eb225ea06fc03b019249f4035809525be15dc2cd859d074a037c13385f10046070c10e88d911ba054c0c68ff9019e046c069823720de09dc2ef8641116a16ec4b38de723da229c6e448dd8be22334a1889c302c249ec183819a91b317c436a86cb031a060c76b94390fe10876035818f033206148c0821d119a2c2c76b85bb024645141c148cd9b5e06d4297c1ff1bcd087603591810a5e1b3206fc59d0aee166c1d280c900d6025401d92df11b208740a9818d02f6063c7fc932701be07cc24392f50236034c466852f1615233611b8153025249f493085bb0bca19042ef8dcf0bfe100412c8e6d1199037e035907b0aee166c1d28153025200ec2d4812723923b5c2e585bd0bca187406f465393962bda23bc9cb155a194c57c42d9950a24f421a8a8681bf1fc41ba91231c0611dc4a280df14f9087646c85770b360e9401d80c9043a0b640c18e811f2e16a49638121057a270c0ff94311bcd0b66064819b02da05844e182d911ae272c4e2421d91b215dc2cd83a50b3a00ec064806b012a160c0cc8185230241ec46e848725ea238c4249145043a0e0c2dd8b0a91c715dc2cd83a524f63b5c5858daf036a0e5c46fc9b9261a269246ec5a90242098a46cc5770b360e9401d80c900d63dc446c8153031a05ec0c78ff90daa4bec97a85a9024d23662bb859b074a03247a18f710b3a00ec035809511b2237424387ff038a09b42b1846d122e1b5246ec03b019215dc2cd83a51ee23d0c46c88dd030616a409089c310920e5c46f88e193722674176899091bf0e5c6d18da709a226d246ec0c903360584131c9c304c523660648185072e459449381211271235e4bb898d13320ba44c748d38192060494947f391a623ec21b87f28b5b29a42d68a6a91a3380c391483f90c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47208dc03b01ae089c1b694470aee046c1a8835506b2065c48f9208832f44bca0c82a30412061c0cb888c84130e5c7018acc8237035c01d8227064e050c18f811b1c5e063c368411b81ae00ec1e0811a823b2c2c0af411b844e0c9c0c782270b3a380c73a91ed02bd035e01d857701ae08a41e0809320b6414c05c804b0b06046ca2285191046168429085b507fa3ec41fa83f903123cf43c988890b82093414486228237035c1e091730075037e5188a2105ca28aa06bc11b0076035c28c8b010076035c06f851902363a942bb881d032602ec0c1811d138606640c682091cfe0d7479482870426098c17c8147050650c46d742638aee207428c92df0b2e09341d588a920b5082601d80d701be046c2bb881d0326066428c8ea50176060c08e89c3031a0d6c1048205065e511c409827a8413019402485770112084c7e4820923120db439c4209837e165c2ca82090249084e203881a824b019442b80491f9200e4109905a823b012428c92df0aee025c0908fc9074a165c13d80850249046e06f80d70236047210ec825102a10dc3ed411b807601940249321080e146413f828d0be2215c96f8577043a054c0c780970242157c2c980d3093e046c45a914c843b00ec0e4806500924c84044851904fe0a2414681cf0be2099c42b858305f6157c13182a5138603542eb867b1eda0872152c06510ae00ec28c92df0aee405c06988d884c700ec17d8289051a4b7c2c18263138603542eb83fd1eda189c10e426381a6127c34487ec823b037c03288570076035c28c92df0aee04740c489530102020c0ca818128e60dfc13182a5288e0db417c8107062249fc79d88e304910a96024851925be15dc2c185970b2a04844e188e30745098e13886d30bba1a3c083411d81be02ec032803b0092035c28c92df0aee098c08e815302f6063c04b81211f920e942cb8125010a12741bf88ed04f5049604b836d11d1047601d840700ca215c2bb82a5288e0bec092820b010a12748cc837f04f60fec08e8927228a16d422e82d70245049601d918900ca01242bb808906da0be4432927f06ea04944e1842a854b00ec024851925be15dc2cb85950242270c47186f884c700ec06f804901ae146496f826302a605ec0c78121074a165c2c986d50da22544344868f06da4722131c0df0176019401d80d7054a0beca238263010a213424e837f04e2249a17dc09705b3270c410426380764624203806510ae012428c92df0aee02241b681d510ca00bc1ba82630b26195c361846b05be270c50e8da31b4e333c17d8da484c715dc93f812507fe238c13142a581be00ec02480d70a324b7c2bb85970b2a04847d688e484f7019442b804901120dfc0dd80f92531092646884f882e328746d1412180ca215c04b8fc904f5037e090818d01bd057e0b88dce828f3b5c28040df86c604842bb912f0076035c28c92df0192063c04a806b1ff20924a238153202e189c0a385f10abe037c08d849f116a13e40af83351b9d057e33091ed02e1051e06b80c9012a00ec96f8577225e511c28c812102a6405c313827b114e063c0bd836302be051c5178ed725f6312c701415f81ae032404a803b25be15dc89794470a3204840a990170c4e09ec453806b1ff206240c7817b06c604a42c18da302be3b5c42a92fb1896175c19b87050916187c16c8653054a17a423b415f8a32405c2bb92ff02be127c1b6906f116a0b04213436d803e4a52131c58d0b690786a4982b90861048601d80d706c60324a238263012a15dc897851925be405c0b0927b0c4e46340908ed703c2007c019836d0be23a9458586cd036a260a1b6c1d505820ae458586cd036a24cc6d743638aee00ec96f80d70a3244bc2cb8583288a09ec0e881bf019202540358039228a1fc219bcdaf1396194ca208af484f7025c29442779ed2368a10dc5a9023d06d60da8dae83c3215431d82d728323a5a0bec4cf02572a4453d82ed157104761a2821a81bf1b54365817d1dae049c946826d1e21035e06b811d010200ec06f818900924a7409589c3010626da08ec0df0aee44bc06b818900764b7c06488d303021d4c7cb82490f3a23ba06fc577225e037c06b803b0b360ea41d2811d009201940418fc928e60dfc0ca81930302041c79d8e230bae21543d3411d81be035c0c480c9032a06047cb82490f3a39e41cb88cd224650c4077c7a918d9037e06b803b25be15dc897819301be198c32b88bf01de0124032808101064a740ed802123320dfc2ef802f0b3203da077c0df0cae198c2bb912f00764b7c0649447032a060404a806b1f2e177c124879d0042254c2cc86d3127e16ec1fc838281bf15dc897803b0b360ea408e804900ca3f24041947306fe03bc0ca80de823b03240ca818100d63e5c36886d50b761fac1c140df8da21b543478f4881af09dc06b8153012e063c0bd80df007615dc13d804900ca02ec0f0811d0416434c93181dd006623a20f0c065007601240a9809701120cdc93182a1051240ac0f04337880e00ec0a980970aee00842d485991f625074983886486170db455682e5150d09ee2bb912f04ee035c0bd81530252037c01d80c904ae01ac45382490ea609ec3ff9215023a078400f9270823b025c2bb8599023a121a13dc03b288e15dc897809725be09ec2fb82a120564bfa13dc03b288e15dc89792df0042) (ReplayFast.packedGroup 6 0x477a08dd49b04c20d72078c81d0a01035e01d80f1024a08a403683bd04fa15dc3e1858301ae0a1c14980a316522d7410c859b1706145c08d848103fd046e01d8229077a03da06bc0f1024a01b42bb80d7077a046c337859a823700ec114806d077a4b7c08d412580da15dc1de859e81af0a6c06b411b8eb603de2f080c881e300ec28c806d077a4b7c07b829b05221d6c07840f78076146403692df0b06035c07b94450eb503de03683bd01e30bec9bd40d78aee0a7c93e824d159101b601d80f70092035c11380f125060dbc032885725be049420381d30236062c036869502de05a42ef8415267d05a62bb865f05a622d2036c049044e4a0c56c806510ae041c1518169083601b41bf80852055062e13c86710bfd05fe4d38936824b00ec07880d706de048670184f302fd04764f389e50d46278a078c03b01ee146407880d7044e4edc2c1811d0c3e062c0908351024a511403288570aee064c17c9299127e05a4016806c824b089c0328857009215dc99982f9127e101c0cc8183005a419c50984c2824300ec06092df0a320124090806510ae160c09281ef288a08140328857017615dc17c893f005a0b5c32f85b5082a0a9441584b70a0107be11393b70aee4ccc17c893f005a00bc0ea840720ce16d432f88b50d260c1445d82631009049601d804900ca215c96f85190242089c06081ef037607249db85770b06168432f8125005a0ec475b867f05c20c746e78081010a05ec051806d1df907be11393b70aee4ccc17c893f005e075420385a11d6e0c64131881a831700ec06b822701e24edc27980d701e200ec11393b70315047673a811a81e300ec07b80650092035c1d483a50b263c3c08e80f10a32089c96f8577081e39d408d819903de07247ca41ef80ca215c024818f032a06141938323011207bc2af892308e212d4068889a8237082c13a835502120b12078c0f7023a00ec06b804900ca3c3c1d283a910ae103c33f811b1cea1a4c2da8415257a130408380f102d24a6415183550589047606b811d095600ec28c828301ae188c08e83591c060bf60c9821285070cbc08e4213880e2bd4574843712ad047601d80f7009201947878593074a0ea428c8857023a188c14184f30d9a084c344868f080e00cc0d385b520ba0a8a141c03b0a32047406b86230b261b540c5ce0302ff089c525411d8b2600ec06b822704ea0c9c0c7803b01ae164c1138275064e0c7c144811d0da218ec92e411d807603dc06b82750416380c73a8317058903de01d80d7044e15dc0bf859f031600ec96f80d7044e05fca2380f7023a0a0c147c577225e167433893228507089c20a92bd04320a0a0c5c17f0076035c113827522060a3ca2380f725be1674338865f0bbe10543f8417f81ee00ec06b817f0622511c186417f823a03dc2bb8593288e44bc0bf881d065e062c17e432f86aa035a0bfc577225e511c2c983a5023a03dc0bf818b054a0bf682c87f0854b0d1434a84c6831715dc897803b096a105415285c10b6a0cfc45a417f81ae164c01d822704ea0c9c18f83a50752146408e80f725be15dc2078143031605fc73a8397058a101c17e84c706fe248c01383fe85fb12d48a285bd06f6127208ec03b01ae089c2bb811d05fa167a186c30d01910c462e4803a85fb035c01d85c9023a03dca2382fc861b49f442542fd807615dc897884b01910be622c8a60854b106c23a41d38f6a2564010411d8076035c08e944701ee0e041d2822725be1674338865f0bbe105495e84c1098a05a4151827522061fc2078c2750382074c078411d8076035ca2380f707020e9408d86950d2616d420a92bd098205a4151835501ae00ec07b944702361a541c086930b6a105495e83a5098205a41518275221a164c113933482370e942bb94191896170478b8ec881ef0a9401d80d7044e046c9db8577288e03dc2d1865f061e4f9408e802081ef00ec06b9447054a089c08d93b725be15dc28c82f90cbe006c18793e5225e07840ea85bd0bbe00a401780f70fe1047615c811c854b00ec06b822702364edc27982a485f7178404980c8854b035c01d85c90076035c113811b054a4edc0af42a58076035c113811b0aee167c01d80d7044e046c9db857705f2197c00d8853225e0a942da905b07f251b401d801b1016032217cc11b0076035c16bc22721d50a964528eb684f70a944e2411b8076035c11385770236197c2c9866b04f60c3c9f2802128320ae410c427b81ae046c33583c10aee09ec87488a701910a964e886b5135509ee08d80d70cd613cc13d4283874a40ac24183fe84f7035c08d857700760f04a23866b0b260e94113827b1d7e04740108319262a380c1298263138909ee08d85930076035c1138275220615dc199866b25be16f47018acd1c4a1fc2133c2670a2e266a133c26309b613547508c4884c750ec104c51718990476a4987ff043238c40f285c482370e941d4803b01ae089c2bb912f0b3a046c13382750382074c08e82fd061a207482c80390fe245140c18122823b00ec06b82270b3a046c0e981c104ea099c2bb912f07820ea408e820904271a2434785b520b200e406883fb113508261e0811b0f6a13cc0af81979c0647b208ec11d00b61b3208ec7b50239046e01d80d7044e15dc1e0944702360784a498431064e0c7c160811d123e063c36a411d8d9a)) (q (ReplayFast.packedGroup 6 0x51a42e589610746264a1eec04700da00ec1138dc31b420c1c1a683dd123e10648f6818f084b2ae44d582ef152110663da84f30e450f76023806d0076089c6e183071b7a36841a683dd10c2063c46e840f98de04f46dc43dd869a183c1ee81f3054e1cdc78487790eea1ae432683e51bdd0f763da804903b613fc27985051556152c55443a39b7204ec6d0438194a228cc3538a4e86f7145c640812f18890d16014859c863f28bc9c58da0860f1fbc6db4029807601b40238029060e089c0e78da11b8636f448f834d025606340c1946703323ad473f812328621c6c74e82af0fde1e942a68af282570d34095430d871a0ac2182ce9d06090ac6024912501120ac47b1430780da0e340c543058aee2192109c3fd0bbd00a6036838d00da00ec0238e750052089c0e38dc31b7a2c2c73f8030805300ec0368e75008e00a40e482130332380c1048dc284270c1c6d08305143e084c0c788de860f0c9c0c782131b8500a6023806d00762d4c0598e750a3214440248029061a06340c1819903260ac418386d7224a4bfc1a8897d060a0abc4ec84d504110c360368e75008e0c7c6e1402980920754014808903260624193830c865f15dc58640b381660d141de8577065e166a1b1d15f06210d169fe803a865f00ec03680b3008e032428c8511077a17845a9875a816701b41ca80b2862f047c4e142d39906135463f41259be2136c6fb40b3816600ec169812500da011c18b833d0b3a089c7948336862f02cc01d8577024a20040cc82d300da011c1978227060a380c10440b380760b4c092806d008e0c5c19780b303860cde8918dbc816700ec2bb8801019201b419b80690166457ca49869b0baa4e6219bc03b044e247c036804706220cd654984f8865f04942ce4317807615dc092880105a601b40238317060a0c7e2798212862f00ec169806d008e089c51b8dc2860b37cc6fd8c891bfe0c146d743118192063c8c0846d046e0a0a186c4f3107d0b4e03683951cfa0494169857700da0c342e585cd126a1a6a186c03b0aee20043da891f271601b4023861f05160a2434d85d50a8216fc11b8a9305050c1609e82fb878e1bda169c03b024a074c3da822700da0b160af8126850736cc6348f0117e909e60a9819a824f00ec2bb88010192166ca0c85c1074a245c05a85a9024e252a0afc5770b3a16f4a0c82270a82175442a41258076049479e822900da0e440af4213810e08249d78aa284132b4c56886a3159d062e279815f9c0628fa092c04700da04942bb80c9012a20d4586869b006a175c2cb818b072206340cc81931fa6057c55e821309a637d20c5c06d0aee20d4586869b0bae247c02381250722062c5498da083170c8c7e98189031e10743c94125807615dc09283c104521682092c06d1d3e15dc092859710220322092c03b0a3251a43da806d008e15dc586891f01ae0c7c6d040f981f2109206bc7b528d228ba036c03b0b0601b406b94450a66426431785771d7244bc28a92df024a19f434681d70ace40b42f5915f28fe177a092c5770a663ae484c912f0a2a3e7496f90e90ea251ac35f92d9094608340eb84192979035e2c1944500da15dc01d85150a66426475c912f22ee43fc96f80d70cfa1a3434981d70ace40b48af8383082a18640f880c881af01b42bb803b0a2a166c1d48fe30a66426475c912f22ee43fc96f80d70d12032408ec53300d607c41c18927090e159c30d8615054610642ef40d78a663ae434d85d70b961e642998eb900d607c41c1914b124e0a3424393a480db160ca228577023a035c032885700da049432e866f00764b7c2ef841508a2162c0169067090a0a94260848d257a19a4452867501261f0c083818305063adc096c12d03d504962c1944500da0ef401d811d0b1600bc01680d70f864b7c2bb918f04c2212445a845109c6123c77a826100ca215c024818902f6227c7c69299053e036c0ed411d8076035c024806d0f86160c08e829505220a4c05185491f922e0459e8b37169605e4126882c823b035c0328857007601b41de92df0aee049408e866f0cba3e043ad85df005e019402483bd031a066424883f31d5a0dfc04281db0b2a075208ec12501ae019442b803b00da0ef496f811d04fa14643ad816e823b01b409283bd023a05be0c692be823b15dc036803b08aa035c032885708a616d409287c30b6243dca3392df0eb602ec060818d0332060c24985fd245605a408e8dcf02de04b44c9411d919e062c08e82090a2e1bac619420989ba146c4e3412581ae019442b806d04f219bc01d92df0cba177c09282090cd20ec4017802d012a15dc45282c505a612140ca83ff05f6021446442fb80ca01240ed808924c60dd416bc28b10c90b4e75b8de7119202144b3837511ea244c21688ea858b165443342839b5e3adc242819511b6244c21b87fa84f301b413c803b04fa4d140e78577024a1f0c10488e30762024c826812905060f7213cc06d077a15dc13c859a853f47ac247429b81260254632823b187d09e601d85190412049403687c30aee187413c81cf11c622dc6d78283903221fa13cc06d04330ef487542098076035c032885700da0ef42bb92df1f0224fc0f7c45508a616d42cd418b831604b609682088317137428b84d3191905be2688de082d3272c47c876f1f0a319c28d809e824b00ec0368577044e) (ReplayFast.packedGroup 6 0xc341059493023243a475e85c2861b15dc2f0887d16190c163568aa0841715dc0368583008e017c01481c1072236f40188297028d070675f8289028f43a4586406989b613546fa405f81462df2014c06d0aee00a402f80690d1a207458691331e861402093cc691a2e04cc6d840698aee01a4093859a80d301a405d812700d2017c014857704161fdc012803b0a321444024806d0aee018c1c686ae80c7081408c8ec508f6171434a8062824f01a405d812700d200ec036805f00920ea42bb881d0b3a52c41138f29014d049e1d4803b00d2017c014806d065e165c30486950d2616d41048193061901a62bb81270b36049c014814700d1049e01d8305077a01b41ca805f1cfa011c09391230b3a089c0e0430580d200ec014806d065e1a4c30485b500be049c34a83bd074a0e5473e8047060a0a2c1aa803103810c160b6906103324ce483742f98352076a0a3c06d0076011c0a341278aee078202fc02900da00ec2bb805f0d1a1b443668b0d283216f4270805b06de15042e685d5071a254c4a8885520be049a031c0630bbd0a961e586f6820f270c0f540b382a6235a02fc03b0aee041c40080b3009200a40368047225e166c2ce83bd044e0a9402f928f05f206dc94c8061010a238c0af42f980da041c059838d0076167411385770b360ef4036804705f10a96023806d007615dc08388010b36167401480b3225e0ef411382a50d2a3b5c1c6804905f206dc94c806102bd0be61a2912303810a962bb859b074a01b4a0c85bd0a02150414c82a50bb63caa083c06d071a041c05d80b2841700ec014806d008e15dc1da8b5305f1070e2bb809307820eaa083c03b005215dc897806d161a1a4c2da88350166070c031c20b040a4a64a028063020e105c06880fa8387011c03680b3007600a42bb912f05f2070c2cb83b51b8639d445b41c38aee44bc58686930b6a0be441a90eb060a0ea43da81c305160ce60188dbc8387012403191250abe06540c083fb098102ce03683950165057e0a98da1138626744dc82e9134902ce01d8577016620040148069012a162c03680470b3616741d282270382057c0f994930ffe070c21881c50ac60b0413985410bb6175416d82190b764b6c0278a9306232fd47c38c68843305b496a415f808e01b401d80950b16167411381c122461ed40af41c19c0236cc6fb864d15b9057e023806d007615dc400859d02da089c2cd83a522be02dc11b8283038200ec1138577100201b40238f1702be0d8a0a3cb53109502ce03485770076144404a80290a320eac2cb8a4080d300ec0348229019101a687583c1019100a603480bb00da0e3401440a7a2be16a40ed884f034e2192014c311005215dc01d80b3014e20741138147008e01b41148da1225e09f40348049043206dc0e1929900c2054c236431180d202ec03680290aee0ce41c6831086730a2434789350d9a17343114311808e01b401d80b30452089c0148577014e3684897827d00d201240a38311036e070c94c806102a6270c46b4311866e17c482f818908d90b1614b833d06721e22053c029007602cc03481c7014e01b41c6821980da011c10c8ae116fd08661ad8353043200ea053c06d071a029a07bd43f07fd029e023806d007602cc01482271b42073c05381c10da1029e6d084ef031e0e8c46f4069807602cc113802900da011c2bb80692926070c0f084311b420b0436686d51dae01b41c8818f08d901a601d806d0166089c1148029008e01a405383911b4203242bb881d225e44cc13e835b031a060c0cc906120de4634424846d23c617c455e91231bed029e034803b00da02cc1148029008e15dc288851903a2165c1c880c9012a22542f0912f161a36f431c901708c60ff43609355014e00c2034c04700da00a40598069072203dc02d833681ef00ec8af806d0722089c114804701ee1b3436a8ed7062103de01d804700da089c6d0839104fa03dc0e0ced7152503de03683910076089c1624069807602cc2cb822901ee00ec014886300da15dc58686890b6a02cc0e881bf04520ff4064943f00d221aa059c06d0076167405981c106ae146405d8ea506090d5e0e0803b0052167487583a90aee44bc0368835065e1a242da80b30412011c05d8dbd060a17c436a838d009200c40ca828b22490c168c48304838300ec014859d21d60ea42bb912f00da20d419786890b6a02cc10481c106ae0b4e1c682198092064c89242098092082c0dd860b2531070601d80b3009200a42bb912f0b3a01b4875832f0d1220d41e083a9268a011c05d86ff038209d40318039093e04ac0949362825704ac6db8db91b761c84883412b990631fc6408c3106ca3112059c06d07222902014c0b3018200a405d80b28053011c03682190076089c6d0857700520ef41ee812b016606640c6816f2496115422994670fee16d410482d3068a233c09884dd1a5508261c68e7d04110f766f98c8919e2362c11d938d0f810d163da838d12b239e482f412b80520ef42bb8047007601b410c859b044e073c6e1834513960d340958ab9123e1a9455d43459b8639d4585891f0256106210cc219005302cc060834500520f7405943178b520c5a20ccda318d235bc66884b111f10f76023806d0076089c0248dc31b7a0c1c6d083dd0332063420c8427067a52c4794886e884f0e8c46744198f6a))) (q (q (ReplayFast.packedGroup 6 0x1df206cceab01b104d67588f40824f0ef47c04125811a42d208dd3e501e103e601d80290a2a45dc023806d01f209f46db8d731b86335c63783cb04764e341f140f9808e01b401d802922ee03e46db8cd718de368420782a481f300a401d851501f2083c023806d22ee089c2198f890632434c98a837b130503e601d802922ee032206fd02d1c96083401040818aee078a031c127027a04d2014c04700da018c2c1805f0052020406f85770d7e03c206fc0bb00da018c2c1804700be00a404086bf0aee2c343f381248103018c07c8271008e01b42c1805f0052018c335803b010203e406f80490cd236f46dd811b0d7a0e344648273030a063c27f85c715be2b1c25383a312bd046e023806d0b06017c01480630cd215dc01d80811b7a03e406f804902364c14369868f25320e344648273148213fc763859900c2220a07cc11b0b06011c036805f0052018c331895081bf046c2c1804700da017c0318029038609c40368391023615dca498583008e017c03181c108620afc15980290cd600ec040865710aa070c06f81c5036e36f41c8809504e63b1c2ed80f90722250c6d0818f05e223820e1d4930ffe1aec16089171c6207942e1411b808e01b4040811b1b7a0e3489141c18aee00ec04081c30191046e0408583008e01b402f802900c619ac01d85770d76046c02485bd09fe17c40ed4135826a311208dc583008e01b402f802900c61aec3628577007602040e1866b0cd2190c0648f71283216f484a87530a8208dc14185f1004216a42cc85e10722046c2f281531386051e4ce899105ca269208dc2371b7a502c05a811f025236dc08d8c0b1e02320208dc6db1b750206036838d008e01b42c1805f0052165452040638076020403180a7831a414a031c06d0b06011c02f80290236018c04a858b014e02043f38577017604961c881471b79046e2c1804700da017c01480630cea020401d81250b160074017811b0b16160c023806d00be00a42ca838d10b904962c1804700da017c0148063010219749f2857701e1018e03180bb0076160c023806d00be00a403180950382073409241c180c602ec0368583008e017c0148063014e049604087e70aee0e44092814783c2448a053c5930619018e0408583008e01b402f80290076051c064804900c6082c03180490aee20740e094b1014e00bc0ed4063809215dc28885190b2a2c340e6912f0d2600bc754830f00c607520e6c5770a2214642c983aa828f160c023806d00be00a401d8081019201240a381cd0417081415c8219044e4f2c794833d0416170a10cc577060a0c3c40e835c839b051c01d804700da160c02f80290102032402487e70382089c73f8dbd12ce21bc2a085d51d45051e023806d0b06017c0148081058a051a08cc1930561020601d8081023245d2079c2030659021e16488a08103020403680870b160e344644087810e02ec0438583008e01b402f8029007615dc0e6820501e6089c432820b9d8e06e62e685d50cf503ce036838d023200ec0368087039a08140248305010200ec0dc85770b3e0ea4869912f008e01b4024858300be01fca02803901e61eec26085ab031e0dec4db41cd8076160c023806d00be00a408c8087039a01240e08dc3014e009475b838d1eb1029e11385770542029a0e6c5771d7e3a64144833311121402043c04700da0e4406481250076160c023806d00be00a408c8081010e15dc897912304e61ffca4981e71d8e48542ed85cd0baa19ec11390d322064b6c2dd8218824b37c46078e01190a0494095c3e5007a3baa043c7b51d7e3a642f58333004219ec2cc81cc810300ec0409053029a00ec04090530252160c023806d00be00a40958643010e082c060808084173cf41148e990415021e6f98dff0db637ea040c583008e01b402f8029025615dc040832f012a11f46e180bb1d320e44a4990e9010d0cbe0408583008e01b402f80290cea0cbc09540818b06011c036805f005204ac08c803b0102089c2cc81c51b7a0cbc05d8872865f370c6d080c9069a02145504081810202ec2c1804700da017c0148dc302563a64279820a810304ac08c8583008e01b402f8029007615dc0648049040a0c1404085f70cf6175431785410b790206095804700da160c02f80290cbe40a427980c91d32370c70182530e7602040cd43058aee077427f886484170e4451f8a430d6a28c2095c119007615dc09581c387824f82095c119008e01b409581c301760e4419b41c382560464036803b008e03240e082271b8636846de834d156a2adc2a789f6838301242bb859f20563d941d48ad9109e2192095c583008e01b402f91fd005104662c1804700da017c014803b0aee144428c859302560eac04a81c1023222120e0c03b0b06011c036805f0052006c2ca85770b26144428c812b075600bc0ea87b5161a1a4c2dc81c3038219ec2718eb71b85070633a831906f62082095c06d0382046401d81c90b06011c02f8029041616540958147060a021406f4305923e0cfc2e140df81be3682043c087060a094a095c04700da160c02f80290b260c3401d820b018219d432f8147065e48f4095432f96a6127c09541c180da0e340e0412b86f604aa0e0c57700da160c023805f00520704197829706710cbe023806d0b06017c01481478aee051a105c06d0b06011c02f80290b26) (ReplayFast.packedGroup 6 0x133c21240639b52184455b8a1504aa29b2030c0611cea0d140644061804e01b4064402980c2029c0308029007606640c68e7d004e4b1402f88cf04ee00642134061805200ec01380630782414c79e80c10452518c2d081410b3a15ec16f85190722018419a4063810200a401380630d3a504c34b82970512172c31c85430c3e032402f88b7076a165c05b8967010a09ca05bcdbd00323722031c02900c603240148e750689020e6d180191b410206014803b004e167428c80810d3a3fdc144827f145e0c7c00c8da2810300a40e98062805300a479e82291c06292a030c0d71b5e272c1c0402980c239f40144061807601840648081010608140db802700920194042919906fe13f42cd83a90b8d020e0248e03004e01b427991ed00ca020c47880888103009c03080c900da012401d81bf0b2e163c0e381cf1c0613cc8f684f901020922041c189036a2712040c0650102020c05a829706823fd40cd8383124e00e404b8152816b06ac424809707690206032919901120dfc0c485c7036a0bca036ce7512b21ed4024806503b6148c30e86250706173c3a740619c0613cc525404799ca37846ec83651a5100ee01d804716a600645ad404780761724113859d0a32009c02383bd23be053c9a194630766411c915838d00c20d44064820902310186113859d071a009c8cb8327161607249aa8e011c36383c9e08d04808f00ec02f804706a2089c2e4803b0192020494c802704a201242ce81bb00c2072428c946906a2009c962859d031a0c9417085d71fa606640364081808e0d542e4803b01920d44169406d804e50c41bd8267140a00642d68cf30486381a023c2270076009c2ce8519008e0a2430f805f161642f40c78196808f00ec013869d008e018e585805f9b8600646e74047844e167428c861c8077172401d837d10ae01941cb403b844e167428c927f02420ef48ef814f26860ecc823857b092a0fdc01d835506a2061c8e4905905c2157c192403b864e157c03280c88053380c27982fc804f011c036802900761454287858300be03e401180270d1a02542bb84e902da3d0c6258786804f00a401d806d0b06011c02f80f922ee009c2bb8023225e07f405d80b500c616642dc838f06f6054c4db4063816a03e401180bb004e15dc0148063007601b42c1804700be44bc0fe9177071e02dc794808103ae033c0af40b780da011c01d802901f215dc2c1805f225e07f401180bb0a2a166c1d2838f02da45dc0138b050ad240b42d4915f25b616ec78b8da10332063c46f948d06f502d607c80bb00da0e3c520406384961c5a013c03b0052078c1d285150a1e01b42c1804700be089c07c828f0866008c2bb912f03e202ec0b6838f01be2c142b2820d004e1a542dd8174804f4254263824b082e52ba011c06d0b06011c02f8283004e195c014857701f244bc01d850f0cc6177c8bb851506de008c1a581fd03e202ec1ad8f111df6019c068819301f60fe41c785e10b322a0c44540278aee00a401d8515050644cc0368583008e017c07c836f0046207489781f101760d6c7888efb00ce06340cc80b7231a21240138eb50b760e3c2b2402781f2019c014803b0a2a44cc0368583008e017c1b7850f0aee44bc3658641071e368430a846d0bbe03442fc402381f202ec0368583008e017c15080270cc600a42bb80f9225e00ec28786570bbe14541b78f7103fa45dc011888900c616642f083fd0169018e44481f10a1e018c10681d71df6019c05b838f1c521592031c88920563d9496c8ff91506260a011c02700da160c023805f0542198c014857701f244bc01d850f0cae177c28a836f10aa3dc40fe91772132425403185990bc20ff41fc8023016b0864040c09503ae019c2434023812a186c2ac8da1295e019c01180b501f60624541814680c700a401d806d008e1454013836f0aee0a8432b885500c61b4c1c78da1146228ac0c782e712f9018e01490990ab22902013c0f901760a8407c8029007615dc0368583008e017c89781fd22ee1454040818b1d76370c18380630c5e43a476b873b1d4620e48af8027009e440c0f983110b321784231811f031e0c2a031c06d008e00a407c858300be15dc89781fd060e0a8401d80950a1e145484a8253049602d40c7875300c616642f0852108c6224c08f80cf03ad018e01d80f9054200a484a824b0ea645dc0368583008e017c2bb912f03fa0c1c129818f016a14548698983024627640318bf7055e320401e944c831703e4014803b0aee01b42c1804700be44bc0fe8227071e062a040c2a101f200a4040857700da160c023805f012a44bc0fe85eb0ab20a8c33d85210b322902151c029054200ec28a822701bd0a8607c80bb00520a0c01d806d05461b541c78b05041a0a82151c02901f215dc1418f7100763f8c219850f00da160c023805f012a44bc0f885150c3618541c78da10546019c15086d125f61a242ef80d10046121c23685690b763fe2150c0f900da160c023805f005215dc89782831ee200ec0f882a30a2a166c1d2843303fa45dc0c7918d02bf21240af428381f202ec07c80290aee01b42c1804700be44bc0fe838f1c06230a10cc38f1609082e96088e283fb07f444e40eb828203aa018c5470061074e73a81d283c7145441340db8c1a036a0e6d48f0051071622c906683870f1439041c1877e)) (q (ReplayFast.packedGroup 6 0x8dc84182a90442004c0d081a307e2077a022cddd008a371c044ccdd243635e2022c0b91b8e011463a8dd118024fb476f40459bba371c07c80bb008a337202cc62d03e60162022d0ff07120114024820f291606546ef80591e0a2b3202cc2430d0e140c2b4852525ae1eac3d88f850e063cda022c3cb008a31546b38d6b09ae0222022c0fb0486011478290e30d0e18b437a850303e61ebca2f8568808b0f2c02283e1165a1dd402c876c81f7328424c8e1481f3371c00c8c830176070c07c8ce880b3016478487af28a903e60038d8681d708ec12c8feb0e69037e2b98e8f04764a8c78a40d5847a09ac796404780d61a0c1e384d50eda037c2568745046e14947cb84af070500ee0238dc7008e00ec06a80b918e90356023802722fa377c9d58d78808f011c06a80eb0075011e06a804701ae35d2075c0b918e1035601d86a1004e035434e92c51d5e47e405d816b1f2e44141c78adb15ba1ac455040d5808e1354341803b15f203ac05d80d481d713540359181046e0f9406fc06b09aa0f4c34187750eda12b43d787450a4a3e441c1839f11a9035e2ba823d04d639c206ac38f15bd02961648a98808f020c01d83c709aa009c05c93c318f500ee0238dc7014a0f4c34180470d42160ca228cd9005200ec6a640a5808e020e0138dcc808f1a840138583014600a4023808301ae03040528da71bbe0d3406a8cc1176607e412e872b21c10356121939f17be2dcc399872901a9035e04186a10b06028c01480271bbe035c67e8cc10792436c3b7872901bd035e01386a10b06028c01480470106377c06090e10ede1db43948e3f1f762f7c06ad1cf17d9020e02386a10b06028c01484d5078e020c06a80c1014a035c075834d07c21dd478492af196a09740fc8ba881d732dc5d587271985035e0528683078e135412180d707c21dd478487af0b6615d45b980c117c9035e8658fba814b05341e0867504561dcc93f859d0af6125407580a481ab020c34180470d42160c0518029004e035c06a8683078e13541f0876f0eea1ca4784877b01f20d348e992af199503e61b58cb681af1a0c35080d504860f1c1d68da522fe1db40608e3f1f762fca06ac3c10456518c52a4083808e1a842c180a30052009c67180270182020c06083c7180e01440fc91b31afd020e1e384d517c201441f2876d1c7e460c6a240478d42160c0518029004e020c06a8047186e317c1b89278808f1a842c180a30052011c041802701aa035c66090e30dea398c06fd1cf1999035e1e486a1004e090c6a890e325021bd47848b7304b6272c359867504a229ba06acd6b1942340426e804481071a842c180a30052009c04180d509aa0f1c940865a81ab009c3508583014600a40418c4f078e13541f0876f04d632d41e384d501130f84042c76d1c7e1dbc7c293e881070f1c26a8d570106135463d8045808a5282041d2811879011e3508583014600a401387ef22fa0f843b78f85008e31d48718d50808f1fbc01386a10b06028c014804722fa0f843b78f850eea1ebc041802706763e442ba90e318ad020e40b8c4e808f31ec6718dd706ce355a01dcd750aea09147da872d0b6500a601d9053029a00a40a08129008d0206367817e808f011c6e740298076172401490530782009c0a68ebb031a08a479e8eaf01a2181c2f58083208900ee01d80808107145473a407f925a274421b89bc80c7260c51282eb145900ee014803b0cea0ef406480271d5e0224031808500fe017c1808199031a060c794928b12360a645148487287a03541fb849080c700ec04480290cde19d41de80c90092009c75780630a2a2c142b3838901ae1644041834d01be39fc75682f90a89037e06888b308f9035e0e5859f0af21512031c03b011200a433a80c90092009c7578063060206640c681831cfe3ab4945877f145216544b3816901ae13742398c8e81af271454c82eb150d018e01d8089004e00a475780d1032a009c0148eaf0076022406884850cea0944031834d156e250421b8aa681a3094c06886b50d5a2c22068c25315761aa455b4089805219d406485f10112083c74c40898c0e032402480290112145406f81db0b2200bc0d49014811319bc30e403b8076064c0c1818d033200a418080891d7648040688f29053245bc8a640d19d5a480470180d1062e2712068c0271d5e16545144089804e00a4757803b0332089c1aa8ead01923e2475f8a288077009c0148eaf0076032402480290bd6022428a820f01be089ca1385990be219ec0ed8633005e0ed2044d1fd005101b6301879c80d3050c9a640618286048a02fcaa115b61aac56f403b9c0613cc12940298052022402f4029804e00a428a8061077a166ca0983af1fc608a421980c9041e00ec041816f069a2c2c1de859b15722aec3528aad031e40b403685a9027e4b02030c0291fc6009c114843301a2018402f808304a206640c680691b9a20ec7018a6480d30064034840f138903460148433004e022402f8083069a094419d8a5e811300a4030cfe30452032401dc38900ca27a4024820f01122c1408492491c4500a601493fd00c200a41de803b113205bc067c3bd075e07ba030c0610103009c0408dce816f319465380a7187d02066f6808118f9029e1b890e0810345f49d58d8080c300a40138061161622dc30486970bae172c2ea853e80db) (ReplayFast.packedGroup 6 0x1146e780fb026233640a18dc7048613bc1de866924963ac42c194451a3a2f1c09480048287008c6e6400184860f5c2ba826b0f8a1bec00040fb804604c46e68cd91b8e13bc1de866924963ac42c18dc90286511468e8d75019e103407d414384860f5c6a68d1d03f6056484f41318352371a08ec2410da903b65728c4c81bb338c6ef90511a4d02b61908323044e0a02052c18b271101160228147014a37ac06e80ad08ca07048a18119100e17bc45740ad808a051c05280dd1b5602b46928d7d081a467a056c0ad1bd5037663c8d7d1b960f1c0768ce101760372076c23b271a44da06ed3e3180902c62b983c7226e1dbc18a8729002e088a052c0ed0172047402283c7028e03b409880a501620b8c0a683bf013211948a084ef100e450c3368359023211542298eb10da217bc2ef80dd0676094486e8ff714de262c52e89dd0c5602f206ed1430bde0efc403845506b219b42778151029a1a3c1708321158a0adc0cd862302f244e414e8ec8814b04c408e8045078e0294058cd2919ca113c0ac80b11b010296098811d036e01140a384ef014a0cec12884d114c9029606e84ef0416050c6678cab198a13440524143878e486c1ef87771a1d03765d680dd17e504c608e814701da0efc0db8457026205444038d591b023024a5d8ce4826304740db8045078e04c46048ce51b5e01440b48d808263051c05680ec823b051c07681b7008a373c05c8cd90386047466c8bfd038634747cc86fd1dca01440a8807b1a99047668e88911b4503b608e8045078e06dc0a38131028603b40b883c709de06ec621844f09a223dc0e5c31518ad06ee28b82fa81db053c22b816124f64b3416380ed1812360463e85730032370c76f8f970dea08dc88740ed89de03b20a1c11d008a0f1c0db814302e330249f18c7c8287051c277811d02e20112098c1b7019104760db8045028e373c0dd8bfd18e23b7c37a87af0dda2d5c5ad84ef0396082468e81310cda0d6436886811aea15cc9758db7023a37341e99290823b19b427783590da2053c04a868f0d120b840a191490642143c0e7811c826334742278bfd18e23b7c3768e3d0dea398c6d181311aea211488f420989de06ec0a2845702c249ec96680ed18e2368c09b82331dae256c4c084a11311072e27781bb17fa31c476f86f51cc60824106814f039508366a68d75108a4ca2104cbfd1a9a07e42778c71028a0584966820901db046497882c301d908266d18235026e29dc8c58968836f03040db420599ca1f1c6c041fda4fa2d4a0dbc0bb036e01141e384d107c21dbc7c28f6f185e07ce3e38c5683e3335c0f7c0071ae5077e0a783c709de450c3368359023217bc3688ff706422b1415b819b0692482c31189e918de4d7c6a541b7918201141ea80c1036e31c20e5c66d06b21b441188e2f0645070e1df8457100e02b20d2cac5259106464b08190815b05341df84ef08ae433c9258665015901c614a829300e214aa0b4d3871caa099437d82e90349051e02281471baa05a40e18ce11b9630141e391110ede3e1405c91bc8387372c6ea8169180a0f1c8da911083574e4c7dd416982d2030463c4169a2163752000c0011cad051e022814702d2070c6bb81ab0172336a001c2030005070e0e1804502d2051c06080b922fe1dbc7718447078e072c662908928e221a41128cce839713343e387b28393335c3e38d72800715c4005800300f1070e0228169028e45fc3b787751dc61c7c3948f090386030405c8bad1972331402081f9033e51c4747825d221206c466786430696071e163826f02960c820e1c169008a13340a387c7018234f445e8be6835713443e3416982d202e40a3416982d22ff46e2804519b201443ab8d7481633f0411d86fb0161062e36a833d0d9505a606081478356051c0228169003231ba0b4c3c70032441c6dc414782d206ac022818b18e645fc3b680bb185e051c62b418b82d206ac02283c7278a02ec66d80071aed05a60d58045031631cc8bf876f088e13341e38c57211205a447b418b808a06ac1e3818b17fe00f4817418b878e1334223917f1dde1dbc004803d21122f9a092c18b024906ee6388cd907aa06de0038d748357011463881a9a2163712001c003001249920cbc2032461062e4a684a52109061e89b81f9244505fe8b292471f2d04d69598643026905c62688233149505a63949089002e420c06481851f65059e36a81e90da5058e32188a282bf080c7f68fa0828f111c2b98757002212220a1c6d50da2016c3449490824304f48c2822e823313bc33688b880c3058c168806082230c740b8410980a21d5a07dc8071b4503e61ea800680b3132c56640459bba371c02c80f90192371c02280191b7603e46ed806b18ea3784600803d1dbe04ac1018f751e023e1c935870d0dea13241a58237001a190c36e8f9704ae3fe436a815502ce348407d81110926374207dc06b0c1e15447f4904a81f303046ee8dc718ea02ec66e83cb000e35e2022cddd1b8e011402cc0b9011101166e38045019203e487f838918ea337402c8dde81f300646dd40459b8e011463a8de10176300476f8f850ede1bd47318f091d363cbc01e80191b7601ac2778b65239a49ac0898ddf07320e6c78e85330b0e190c2f38383249634846bc80f90926450c7fc839d1b4d03e6208840107e6107c07381671f2e)))) (q (q (q (ReplayFast.packedGroup 6 0x53477a90fd0126070c79085e305263b2486f41ed82a2070a0a1c64b069a162412d86b70ade050a0efc7472565023605c808c81b7299c06d8efe83a742ec2054029859e0fcc22884ef043e1a34792826103a6199401441d387e63ebc3468fad0d960d6c2f78f450979036e22883bd012a0ed42bc8527004e4fec20a8347208e1a647a7824f215e07b42f780db0ace49820e1c3bf029a3bd487e84e308a2024c10f85e30ad607061df809309ee15f40a690fd09c63bd433985e3082a0b3a0dec14f248506ee00c8bfa836f0b1c848417d998a1c9465c41798826268a0b8c16525e505a614480ac828f13a40b84143846e4aaa09ac525070610443c240b585b618f405a400ba76a1dc43b38ee50ede3b8c3b684d70e16100c0818e491e96110c005854f08d21612046ccef004e33b200ac449011a0f242ba81350df61c3c1d080151fc904d60288245228d034ea46868501a60db481582d526dd04c69198ce082431a84022408b81160e7c090410f8e064cc206fc6510dea1bcc74d878327023dda05bc3c70285020e2688dde80cb33446778cad0046331a024d21b028d001e95e89271f6100160038027000a00ec05d804900ca138c128833b09ba2992032c0c1000a012400380bb004e01941e48251010630bc6398c57067623fc04684db0aea21ec3b78a650742063c4c5840708ce298a041c005000e009c05d804900ca020c6628cdb04d61dbc47f4083800251e46bb406598f643246eb404981be019400380050076215c05d80270d42020c05b80c1077a463c27184511b46094441d834d10f2297c29383b50af220cc20a810f00923f240c684ba821f08b450d40b7818202ec04180b718e2336400380bb1076001406f86a10002043c0988f890712083c8168b048263089c01386a103a609446c8861114d9043e6d18277069a3dcc04f40b7810602ec0878cbd016e30ca087c0df0176020c087813118a20e248cc852507ae39ac62d41318262020a087cc7119b2090c4478dc88107020c00340df800e009c002803b01be04d4060918f017600640878c3119de33441a680d5198d043e00c80c1021e31bc0008147803235ca09ac005000e00ec06f918f1b460d3406080bb004e04d46198cfb01aa332209ac005000e00ec06f918f1b460d340418db70486427472640df800a037c00380bb004e006406081351862339ca3c8cee826b001c013800501be00640608c6f0796006409a80012386361209ac019238237e206fc0bb19b2001c0608c71010600040a38d8c816f438c37a8e63239e3322042c6c70a2d001e060800680433a3c6624007800e00140108f1923aa31e43b78f85013a1db471f87291c8235f2010c007000a008426e81f3108d0086003800521423c62003c0c11b9623046388021000a1a8406f86430c9237140a78f6f0dea3c247318d750476001c77c825b07aa0b1c1a586b31b8e0c84271902d23d900ae26c87cd073e446a010cc71000a368c32580de800b03040158021000a02ec01380b7004e02ec6728ded00023602002c00509d200ac01080270176021463d8c2f02fa090c639918f077a11443348c670d22492c62b82511092310c1648a5c810b0014010802b004e02ec0428ce307924eac6624085933e1dbc7c28085008643240508dd7025205a2087c0191b810086015802118f2513c8ea4021805602ec0108c7d289e3392010c02b01760084080c101185d00860158019000a13a40bc80bb036e11440dd80650d22513c59980431ede1bd47c28e9b0ede008466f838913d243fc73d841b026a338a010c0bb1666019442b845109d2438408783df0226338c65c839b0e1a200c79282cf280a161c32182330a060a7c01041bb817606a20dbd44f19b504d629b81348353335c1e581f082f300ac05d817918fa06f46724179800a13a4232840702f200aa0bec465080e05e620184d715d105c60b292f080570304015416988a24132015c02b18e1058e36886d51c5a016c0be4147a072058a015c02b01763364013814682c700047268d82828f3734098c0011ae903763218bcc805731c46e7802b0262384405d80dc82632304002802b09d2058c0a3851702621bd47b741639b4604dc274809f0dea3a6c78487af1b9a090c959894d02c6096a0acc70913a5051e1ac84e9013e1bd474d87af1b9a4acc981894c8263398c3d786c708ba059416384c31df21a044a68d948057372c0a3800500560d647d6866d1b8900ae05d8cd9000a3ebc09886f5005504c673180051f5e04c20a3c0050176051c1ac8fad0c86372c66c80df81be35d20a3c0051f5e368c0a38d330466082c4288d92828f02ec66c8465000a3ebc157809f0dea398c098cd75108a3be207dc2f504b5037667c80011b2500a67a28500800b03040024023819a1c52002c005008a008c0148c7d18f631d405d84d1185e0f9412193a10eda004471f904f18861814455402998e2001605d80fb008a008c06e800502623372002c005008a00a407d40dd877a37b4277866924960372014c02322fa160c05184d1226e4a043b7876d1f0a00a4a148146805300a46ac414780320ef42c180a309de19a48268eb12496033c0ef8d0b1972291c6a3414387964d0207dc045004603ec66e8ddf026300046bc40fb800a011401184d1026203ec1f24131a216375a07dc76f04d6442c6bb40058176) (ReplayFast.packedGroup 6 0x52c22091aa80f302340d680b90a8e0cec5788cdb19c601e4662408d8172020c0fc8041232607e4020801519b633142b9819f09ae4ae43d2876f06963b8c38f87291eee3a3c0d89109199e190c0e34083802a32e490d8d3c80f308f400a83c900324ae43d0929b22521dbc0fb80911dc6179c74740659c8e3a3c2f386e9251206840484049809202e40044049803200540248cd6809700542c183d90fde0112014ced10981002600c8015001231bc02580290351012e01e8019011900a600c800918de47346e08edf1f0a1dbc00c92b91e3236e47aa8dc2801300540048101002a00240148edf1f0a1dbc4cf93e3078e3372014d1cd1dbe3e143b7899f27c60f940898b3319c63c74264864325723c6466d8ce508a200a4247401183ee0242004c06b00ca020c63d92b7082214cc00a858316460f640258c750242249c1e3913709a231f43b787750eda1dc47718f090ef63b940a18c6718ae15cc7db8e8f1f8a179c3228c73259a053c621844f24de3b34058800900220d8405e80790f16207a025c08300ca31ec03592b70a66012c00a8b25003207f49fd841b1f7208dc8378c7d18ae3c6426e85730ede1dd477187291e121dec7478fc50442096c0a1864318e60b1c1a58c67029e09d41904083802a3b7c7c2876f01064f8c2c183d9078e048478c8de08107019400a93fb1dbe1bd4784823704b605b47c2876f00d602542c193e307ca044c78e86430d66029c29980831f721f6426b8dd8814f13240b68ded09ae375c22890d514ce200c925829f1c5a36b411980e880cb019400a858307b24734023cc75008e0112048d4510a5901968e680150ae20f2403593fb046e44a487085250eea1dc41c187af0ece10442d9868114ce1e14639404b803200541ec804b18de352c01e808d00ca0322046c58307b236ec0908ef11b85019676f86f11dca4e7411b81f9007a3d4496d404b802a012c0328c4f197200f4a218d3c80cb07e49c78c2f079601448d98c568097012c0328c4f1aae3b7c2998f850ede44dc78c8d511f723562032c06b009600542c183d903f2019463d92b7082202347cb93fb04ae055463a81211886083463e408d846e0c0c62b4065802a3b7c9ce86f5046e3c249fd91c71dbe3e143b7858307b20f7c1f283c71e3a04843598de080970f2411540478792011c1ed40158032012c00a8bfa8097012c00c80151b7d012e00c801507b2009c6e080650096006400a93fd011a34fc8db80b91975023600c8727291204c2032c3d9004e006400a8dc10792006400a93e318dd012e1ec802700320054048804b1bf24fd400c801507b2009c0258df90122357c1ec8019117a0232025c091003200540258d85017246dc673404b814e0244829804b07b2009c00c80150172202c0a0939f00c9029e00a80a6826302e466340a78032029c6a5409187b2009c00c8015035600540bb8019026231646408c83047a15d48bf80910edd05de1ec8027003200540bb81ab9bf243246434177802a0f2400c81311902316495c84d70eea1dc40d587af0ece30c40ad86810e161e141bd841102da1ef2098c3c900324eac8648d84814f1c9c6b94015802a3014098801507b2009c5d68c07014e2f9a0b7cbad1726301c000c00117cd04c605c8015180a0f640138b93180e036e9d68be681471a3479c85c3075e0dd47ed4083a55a14f2011c203253500561ec820f0106036c00a8d7d19c208ec1e593870e0238fc784876d00463774022917f1baa05445b98daa8047036c1078083002a008c6f48b71014604c46ea8151038104c66708d7d07964e1c71f876d0261008e06d820f010600546708d7d07964e1c71f876d0e023c2437d87290476169c12881311baa05440a68dab1316440417392ae802b012c04983d9004e0f04829822910160cec0a68141004645f40b7801519c6349c4a78dde802b00543b68e3f1f761b220b7ccdb1aee37446d2840d1a3d00568bf8d7919ba369c00a8d2080470f64013833b04a2149c16f8177004635fc6d6816f1a4d008e9da876d1c7e3eec6628ccf004632aa0bbcd771b4a347c0b7c2c91431036e05c808387b2032410780a3010631e476f8f850ede036c6ee919b2269036e10780a3010631e46be8edf0dea4eb46f48f850ede3c2493e93fb02ee08dc780825b1bc60d2c29983e50cfa132426e906f047e37aa041c3d9004e020c06d8c7b026b37949f18f0122fa08dc9fd40db810608641e483d921c21dd43d792890a4a4982041c3d9004e04d463d803d013a3e143b780db22fa020c1f040db87b2009c93e92b901b6375a09ac515026a08642ba823d07924eac63a84d107ca1dbc3ba80470f5e31f40ad8681012231cc1de900909de19a41d7816f0da1024639480911f7e445210cd1cd18ad04d610c83c900d649f41ec80db27560f7c63987750ee21ebc3b381352511086662b927d07b2036c8648d76841f0864388822307b2009c10742238f2e07e41ec802719c652e46bf4219817201ac051821918f2355487181f90dea3e14784876f226e232c6ee421987b2009c10c917d044608ae1158c4f275634f2115c0410e4e472c62b4223a2fa31ec04187e284330f64013927d01b64fec11b8219257243846eb42198eea3c243b78f851dbe09640fc8c4e841f32e49cf8d56841b113c76642099dc63c243bd814283e713743e341f1877e)) (q (ReplayFast.packedGroup 6 0xea0e3c3af27b501a622f806882ef05dc9db41c382ee078a0e0c17721d506ee0bb905a836f117c8b841b3a8ee009a0d8c1770bc106b68738026835705dc2dc41a99cc2009a08ac5d3022906868858dfe833f076480081dc832f51c409d879f0f4639a43839370830f281c9a88a0082ff442c6fe417d8f9630720bccb9d193a321491384030206132c0bc40778ca21ff403b40cb81960334744807c82ef0ee4013417390ea21dc21787e482df137c3a6414389be1fa42f1874c815f00640b780c50126038402883d71c921b8c71f8143015d05be00c8c2f218a2e4a0a6d27727e5052663793c918e904fe269843c8223492c868866f08160fdc09f4003800604420a1c003107505060018844826b000c58d41318006368a095c003172d04960018c90822f000c60b411380063822080c0031c1903a60018c1281c3000c5fe40dd80062d5206dc00316b103260018dca817b000c6db40b780063712058c0031b8d029e0018dce8137000c6e4409380063362048c00316ad02360018b5a8113000c6e640838006306203ec0031a3901e60018bc480cb000c707405580062faa029c0031ae9012e0018c108093000c60d404780062c72022c0031a9901060018c708047000c67d402180062ec200cc0c7000900561a182dd0fb100361e1853c80174db40a48173036e4a2a001c00307b20012004c66909de123a001c0030376000c00a800b175a0f2c00487f917250026001800918021344001800b175a006400a400980420efc001800b175a002458b8b19002a160c0e0880317ce07cc604400b8006003460084d10006003460083c700164f0c5c9400d8006002c5c98009004200549fd8f55046e30245f384dd0019002e00180a90fe900260018015180e0f240048c0100462eb400591368013000c603802100121324011816f077e05343a6864300062eb458a81df0029008e0018c070172036c5c9400980060da460383c922f21dbc77187290eea3c243d7800917cd00860018bff09ae000c00a802100062ffc05c90c9172500865d680198f8e2f9a006c3e50ede3e14394936080171dd43b687af1c7e0492004c015047a3edc8e7928904b2152c032400380320024005800318de36f410193e30e263c047c383c719ae08dc02792db1b75000e00a8003007a3b7c37a86f11f0a398c772876f001a00841018f7527c61c4c0958f011e7e438403e82ab0e1a2cd4598832b001e014c02a82850e821acc3978755048e0ad41a7402180060034004896f19bd003600a80031dbe1bc477286ed1c7a1bd474d803d0042080c7ba93e302563c0479f807d05560e641cd83c70e1a08dc195800d00a601542c386b31f2e4fec12b850702aa2d845b28d210136045c3a4911d05ea1f3c906402180063b7c7c2876f0012008489b8dda8043008400a80031dbe3e143b786f51e1200f400483d927f6498401185b70b76374c93583e526d21c342648de70c863cc2010c003001204d48e680038016000c617863115e1000e005800918ee080c00a80030042008c63a83c707be1dc4772929b046e095c621844f032e072a011c00907b24fec93085bb14cd008600580150b060f6463d8047001200541ec80208007002c0048c7704060f64639800318ea0f1c8bf84cd0eda1d1494d8237072e05fa001c00b18e6000c63d800918ee080c00a93fb046e315c12c85730e663b8c7bb8fc51d1e319c06e8c7c8007002c0048c77002a0f640018c7500434fec93082370a4a44a2001c447002a0f1c1ef87711dca000c3b6400b802a160c1ec80b90046053400583cb0042080c910921b07be1dd43b687711e1238fc772825d222601f41a5815501fa3b54041804502a20a9c6b640218082002e011814d077e02e40058009002a160c66f8b33040600840a88cc50386333c66e81b3078e13bc1ef876f0eea1db477187291e123a3c12e864305d212548848445002e423a011c04901c2008a024c0230083002400a921b1af5008e05c8cdb00123f3466f40218012337c0be80148017002c05c8021079201040a8814d04a20cec4c58023002a0f240048cdf16d236a46bd80510e8e52641324041801200542c18217279e1474508939f0a11008605c8020801702e401090e10eda38fc7dd8cdb00120054870876d1c7e3eec0058cde804300540488ce2801300240248019002a160c1ec80b9004236ec0908dc309aa0722010c0b9009200542c183d9008201e4299812101120084025815109a244dc90d82050ede1dd41048d6c8097014402480b901120f1c02583e10eda38fc8a39161040d0086044801519ca134489b876f0eea3b8c784877b004205440a18cce8043339466d864900410226044801480f3010405c80490a8e005405b8079011a01449f38091a43635fa046c1ad0032005467191370ede1dd477187290f5e0194662407999ba4e7c6ef404181720124041818703f201048c98cdc802307e40084049801201e404881510172012400a8583011a14cc0f8408d812611441df808d0769024605c809300f2114402483bf076a15bc00a8583012214cc0a681f11dea201c3218015010601040fc858923263a6c9bc8ce48123024c03c8451077e0ed400a8583011b138c87e814d0e9a17d429081d280f3005403c87d522c201e605c808d009201e400a8cdb198a15cc95c876f1dc651c47e28ccf19ca) (ReplayFast.packedGroup 6 0x73401381dd018e0e4c027818d025215dc1dc825500a2082c27681c10b36073c03088ad1b5e0214045887f02be34ea030c1c1004e0ee42bb859b03a244bc1da80cf038e0de4295404f807e009c2bb83b904aa014406381dd09da02a4027865d0236018428a8075003a00bc0398eb7013e36ba03ac577004e44bc1dc83b5204a071c229847f052a24c42ac914c80c302a401f80270aee0ee412a8051009e197408d80c703ba13b41c981cd25be01846d78075013f02140458d29201e3782045c29b01da328a042cbf117a2103461440758aee44bc03a812680c307341c980611d6e01d6498822a809f13b41dc931b0b36013c2494073a05a21c2030c577004e44bc1dc81cd00c23adc06783b480c315dc8978393039a4b7c75b812680a313b41dc93a70cea053c98d859b009f114c9344009807e009c0ee80c70aee0ee412a84ed225e02a4114827d0cd24d140a7818d0312090411686d50d121a3c28a85190c460e4c143828b019e16d4126800903760fcc0b9823b02c635b201fc04f018a032402780c5007e077c022810300ea014a01fc1df00a2013c04881ed016e018409880530806040c01f823b032d0186027805103be02440f68407016e02a41128073029646ac1d383a502a2101c05b82250a1e1fdc030807d08060212039c073072e100c51e4085825e25fa030c165231a01840eb80d280a3022c098808503a6014405880a707aa0d341328052811f4f2405e408b810a022c027808500a205440588053008a0f54a5b408b80a2014c05b87570161021602780c101c101de7d7802b009101be2b98f14809f099c051804f09ce09bc03b8c05007a02146ea808b1bd6136404780a91afa01bc56b8dbe811f37ac6f1861104060a7a045c03d00a2139c7d78d25026648743768e3f0156043c8348dbf04060e146f1408584de01dc60280a304ce013c27383b71afa08ec04293d71b7e0f443e540859e02378a03bc0a304de099c02784e70212023c03b80851dbe1bc477284e722ce021660484d90c92292c0458af717e60c6c1848085138901de2738faf04ea0524028803d1dbe1bc43798ee50f063e8c0878d1b0ffa01dc3218bcd1b41023e08480a304de099c02784e7013e296c047409f8212028c137804f013e3b7c37987830de23b940a640ab81560fb20a6c03d00a23ebc8ae8ee71a461ff403b8643179a36a204fcfaf0a2e027c37a8e9b1e122f9c11d8e8f04b6190c1a58fac8213013c13384e7014602a4084814d00de088a0a6c0a304de099c02784e7076e4f5c52d814997f62b2c5f3410984de028c0848bff1dce374a084c0a304de013c133845101d63dbc37a8e9b14b630245f385731d1e1f74321932517e503ae79282cf02f60862047cc0318121364075404f8146013c137808f02123772047c149011e3e7c3af8f8515963b7c5f341499b7e0f5402e8f9f0eca1c0c8d64109841e36ea047c3d503dd013e0518267011e04243eb804f21fe03e437780a91ba20f5410387ca8213031c0848c031bc6376c6e980510eae35ea084c0c71dce03e6600910b17fd03ae32486110419023e051826709da031c1db93d701d630146ee8de3040600f48d1808e81d7099c27683b727ae031c05180eb1dce35ec07c8dda81d7300407c8be68147099c63c80a301d6139c637810918e6043c1048c7d09b2192457b86770bd617d42e78af503e610dc21481e322c62bba084c26718f2028c0758c6f015246c4063814d172503ae075810918ea31cc265840727a22ba2084cc7501d631cc6378f9f0ebe1e042788c7d27a20b32075cc7509da0edc07581fd02922e4a075c3b709da31bc63b80eb18fa031c1c992f881d73e7c3b1876909a610ec20090d1080a310a051c267021202a4273806f04ce03ac08480c71726139c6398b2518ee080c14784d918fa1a3405183ed13f60e9c0f090fa8147139c05182370406098462b428f972631dc10184e7164e2c941478c7d0c220a7e505895915e90a3e273868d159a282c05187ff278e43ea084c0eb18e631e413380c7021103ae13384ed018e0edc5c993d718ee080c0758c56850b0edc27b42838c92136439e406fa7ae0e9c03742779386239a13ac44127ad09be063826783be296c020426184b21ccc39887350e5238fc7728e41225501be299806f0fad07c604b81f10c4d097607e8401086a1fca12ac09708ae0ed2129c5bd06ea2932127c027077215dc0d9831b0b35092e2bb82310dca089c0e042498be613ec28f4247896612e43c9424591ae36ba121c5131d3e0b5c3104241804e15dc2de83b90b361b443658555057a20c211fc5150b2a40fc50e4235845a0702118cb0d106a43a2117c3851f9d08ae01383b90aee0ed423e81c708fe4c1c0d64229804e0ee413e866909d61254458849282132e4c63a810918ad088e6dc8acb1aed01d6028803f03f20b2c03a4219876e1fa49ff816e841f2b2c6bc40ab874e13943468f39015650d2087c68d09ca043a106caf523fa2bda087c7df28420ebc3b2810f098508262bf8658840b137c1c383ec83fb0e2c1f641f395d20fac55f41f188be11842da90d283c7251c1f5895683bf001407041d98e0e07620eec4ed076e0fb209dc13b03b102be04c80ae800302a4057824300320f5c3e5800083b300fc85b41d3804e04820e5c4ef0f2904562eb811480130ef400441c98936))) (q (q (ReplayFast.packedGroup 6 0x2a42ca82490036214c0f8808b02a603c403a408b807200fc00380090aee02a432f809f0236022a04fc03f0aee009c89780390b7a09242ca80c70036214c32f85b52832425400381cd0012119420380a90632093414c82892926042c027c1d503520fe4027408b8aee009c89785bd04921654063801b10a607c4a0c8075212901fe232911b00f7101c9e889b280eb1194764824d05320a24085805d83360fac15d89b6807300fc2bb85bd0a72001c0e6800908ca02a40e0803900ba08b2030c18f0359017601f8027077215dc2cd85bd0a7202a40048465000e073401c851f0bf6173ca0c9095080e481c078824d06420a64144841f269e042c027c18f0f2500e601383b90aee166c0e09419212a44bc28c81cf044e030490380f1049a0ed45858291202e06d40598dae800f00fc01383b90aee4f6400380390aba028c2cd4039807e009c1dc857700ba06cc2cd866b045a02a401f8577004e0ee4004846509e2001c559803900ba166c17b866b0d120644027907526b6505413c404f800e00fc01383b927b202a42bb800908ca101c27880c71566016c02e88650ab6143c2cd86630cd600e4344912f0f2624c445f85df0b52013c1ff405d80121194203803f004e13c41dc80c7000e2acc02d80a90aee4f642aa886480b70a7430192a4800f00fc01383b90aee02a4003859b010a00fc01383b90aee001c2cd86630cd64f640638393001211940548075080e009c1dc93d9018e0e4c01285770b36198c32b866b09e244bc96f805b0b7e219414581a703ca4af4373827f03b60fe400e81ba80b70bdc1c984070a760dd40f48793031224c43ce85df036e09da012c02707724f6427890990da60dd44dd4007807e009c1dc93d9018e0e4c278800908ca101c054850300ba1a24030805b0d7617b42d286c10c460704143828b000e01fc76b8025025201ec07c93cf20d101ee6278c7708ca4f440fd8c750996061a012c465080e25b45fc808b11ad001e2bb8027225e0ee496f81bf03a216d40038865005a00941ba80f680c302a401f8027077213c49ec80c700ba0e4c0048465080e01840e081770cc601ec03a408b827a03bc0fd8c4e80f705dc0e08577225e006c42981f102a6270c03d85bf10ca0a2c0d3903c80f70bdc29d837503d21e4c3ce88e680c31a2401383b909e215dc2ca86d506b2060c0c9818d0f26249c76b811f138608740d783b480bb15dc1208085007303c436940098012022c01f80270aee018411780c7007236e402e903b0dc631cc6a7807b01f101860458039001200fc0e68061042e374c9e694751bb1022e01c8009080e00fc01383b909e24f64063808b013e19ac05180ab045a06ca027c2f70ab614c40f4804f02a609da055c03f0aee02a42ca855510ca180c040409f804e13c41dc93d90aee07042cd855d0239022e01c803f004e0ee406393d901520e4c045866b0cc601d2045c03f007202a40e0822d00ff009c1dc85770b364f64063839309e20d6436a85ed0a3e1e6c3114039801200fc0138577015200e4030807f045e36e41e88d7704763fcc37e87611f3e05f4649407f815200fc004803900c2027c2bb8027225e0ee40e68dd300fe02ac0d6818f01a6448c139949303ce43a404540d38b2a3aa42ec852103e2270c40940ab801202a401f803900c2027c0e68dd300fe3aec2038027077215dc1c986e7015621941ba80ed1d76034c4e181ff0ffe1e741f5914c81a7025c2908ea310aa0fac3c9879d0302086a055c02707723aa428c85d90a420454055407f807e002420380a9007201840e6809f0cbe15dc11381b30462006c89786710a22214c2ef81f10212034c0d68195030a063c0cc810f123e01fc02f8262821f26dc4ef8c4881a7034c1ba802d07620ffa084c5770b7a3ae492a40d3807e089c0d98027077215dc05483b5038e0fe41fe83790abe046c069831d01db0fac4f040d3923e47d484a409f8aee009c89783b90382166c11385150a3214440e881cf037e39d406083b5013e06b40c781851272405c136901704d2047a04fc09f0725030604b80ab82a60b6204fc3b5000e118431f863902a6270c0788b0b0489018601f80c7004d00e62038027077215dc27893d9018e00e428786010a2a070c2cd86630146018404f83b480c344bc027815300c1028e35d855921310186897804f1386118c1fc87930c06064c43281670ab6239a01cc0270772031c9ec84f1080e0e4c96f80390cc6195c3358027018e13c42bb808500c206ec04fc09702a6270c40d4061a25e013c0a98060810b198c2bb86bb0c464254a0c93d480c344bc02789c308c60fe495e879310ca064c3ce816711cd013e80b845f052a24c48a64039a5be101c01383b90aee07042cd8241044e14640e881cf037e3b5c3448007012e054c4e18829101a202440a82ed2761001e89783b5000e21941bc80390a56084a004c03f004e15dc05481dd001201440278061046a197411681b30aaa021484c40618aee009c02880c703ba0e4c030866f00eb15dc11681b30492147c43285db0dcd0186013857700a208d2027c03f0aee009c06381dd077213b4054804f031201841c285150b361974246848100ea06a400e80730f26108c14c829d0d36022e126909480c300fc013804f0312031c0ee84ed0aee0e4c0e680610cba12341568792810b3ae434d4061807e) (ReplayFast.packedGroup 6 0xee406381ab0aee00942cd802d080e00d44e18263038619c40688eb7009a00c40388603092e0eaa01ac03f000e02a4004801b005a101c01280270772031c27383ed0aee09ec01a80310c0600e42ad886480734b644734035815200fc00380090036009c2738ab30aee409c6e1402d804e139c0d58577050a014410c8eb71f1a36bc0c0812c804b009c1dc80c709ce0fb42bb8555213216fc75c8025080e00c4301824c804b009c27383b907da155484c8577050a014406c874d1d6e08fc6d7401b8aee1a340788270801300fc00381ab004a00b402e803f004e0ee42bb802d0b3606cc0128407000e139c1f680c70726006c0d5800903260c4c12389c3043a06ea004c03f005a009420380070aee009c1dc84e707da031c1c9801b001206ac018806d057609ec2974031833639cc3c9402d804a101c003803f0aee009c1dc84e707da031c1c9801b0d2602a4004912f005a06240c682470f2606ec20a83751d6e16fc4328de7052607942da8843279e2312016c025080e001c01f8577004e0ee427383ed018e0e4c00d8693015200240d5912f005a064c1238793037610541ba821d0fe616fc43282631d8a0a4c26c88430b6a4f32016c025000e00fc2bb80270772139c1f680c70726006c3498009035600b42ca85f31d5200d415d827b0062379a01ad313004e0ee42bb821723d24b7c18e8eab075500c647385bb139d00b60128407007e001c01383b9018e139c1f68393001206ac01689d304c613648f6402d804a00fc00380270772031c27383ed072600240d582bb04f63762012c007007e15dc01383b909ce0fb4063839300361a4c89780a9050a014401680250366166c116866f25be00c40bd848d1f1a07141ba85df05262192018c03f0aee009c02882850772139c1f6801b0d2a02a400482191f1a4af40c18181049a3adc0f581731b5e04dc14d4025807e009c00384e7004a06240bd8f8d081241ac2ca8080804b00fc0138577000e0a1402881ab04323e340c0851b03d5006e27385bd04a60dd42038793030239da004c02701d61a342038024800f00fc01383b90aee02a4003801b001200c401a87430b3500d60138577045e090a018c027077215dc84a90992832154c2cd93d51c95002601f80270772006c06380070aee002423280a9006200d40d681990992063c0c280390b36190c0278139080e4f4455f404f88ca204c1da8445230e01ea01cc1ad123e009c2bb822f225e0ee42c185150a2614340268039009e1654874888105124d62027c91f009e3de45738289202e02b44e1404f876a048c45b8262807300e42dd855711cd00d60038031123e00fc013801b018e15dc117800908ca101c0548035009e15dc02d818910ca1e4c893941500bb093c0a9404f815200fc0048007003600c40c78035804e15dc1178465080e0ee402793e5103a175c01a841d012e0aeca17404f804e0ee40638577045e101c1f5805b10ca449c2cd90e90e760a6414494008073247c0e38eb9076a43a4414880d104a1d644074031807e15dc05480f1007e00c402e80608063001c01f8577003600c4004846501524254a0c8039009e017601f8027003615dc003822f001200fc013857707d6409c06881a11911013e4db805f036900e601383b90aee166c0d980c703863b24126829905125024085856d07d6221a018c01b007e426400380270aee08bc0048465077214542aa81ad030a063c0ca8031045a070475d8ea9083a18cc29086350246041a018c03f003642642aa81ad031e066428985150aee506484a80a900623acc12640318b2a481c0b4824c8037001c0048465007e009c1dc8577039a006c01c81b30b36013c87482f7052e0a2475c83470a8206e4113824f042a031c1c9803102f204e4473404f807e009c1dc85770012119400381cd003600e42cd81b301524254a0c94030372089c76580c7072600c40bc902702fd00e601383b90aee092c5868835018200d200dc03f000e07340048465080e009c1dc8577018e00e400d859b21d20a64144810b009e093c75d8074809f00fc2bb80270072001c1dc801b0b3643a475c85390532031c144810b29260a4417b873b0c5e247c0e6800908ca44bc0cd84c907d6448c03f80ef0ce2177c03482ba803700e401f8027018e001c0e6800908ca101c2bb912f0116070431790e90e760bdc2f9829905220a2475c9493021614e412485df003607c402e9029009d0176232805c811700e401f80270772031c00381cd0012119420385771f06028c04f80ab02a6025c1da803508be022a055c03f001211940038039004e031c7c181cd0146027c2038577044e496c34d829905123ae408585390a3e173c03a40a3804e0ee42bb93e5103a496c01a82270181027e04f822d0aee009c89783b925be146406083b5006a0a441a3901704ed027e2ca891f044e0c8492d85fb05020a2434d408b85320a240858075831e453201cc00700720024232808b1d7600fc03a81b30aee009ca0c9095018e073420380a9045a093414c82892926107c085926322be1e4c1f5837e811700e401f909500ea06cc9028577004e16f429c94190772031c00381cd0012119489780a9049e19c432f8ec9049a0a6414882890bbe042c034888709920fac15d807f88ca101c10e87d100fd01d601c803f0aee009c2de9419212a031c0048465225e)) (q (ReplayFast.packedGroup 6 0x8e05c80af018a009c0114059a45647f48354057877601c41db804b0772020c1f483a500ae016402d80c70302064c0c4805d09823b7c37a8e9b01261364030866700be4acc321846f02b21b52049c3b901060eec03880c700ba3b7c37987830de21d9c37a8e9b074a016402d83e900ae06042608411032603f41db804b0126430421f828300f2183c0308faf0daa2bf402f405987760edc025910b00e1015e1dd8071076e0ee404183e707d2031c02e8edf0de61e0c37a8e9b0096015c1418061012e016402d40979dbe1bc4383809700d204e406f4097828e515c03c4093876e100c0254057959a10d44a340258082004e02b801301620014070803d00fe021404986a10062299c1a1802502e2025c0984025800a038400980b1010a014c018803d231e4c7401280c88127029c0428093228600c2049c08500ae004c058800501c204c4274807f007a025c2f28ed702e200c2042c057002602c400280e1007a3b7c37a8e63010a029c7d78053013a0504029801b06b200947d64085800a038400d8edf0dea3c2474d8057002602c401e8b730262014c2b9806f1f8a190c98e80b680af004c058800501c200f403f8237010a3b7c37a8e9b00a608f42b9808902da0bfc0538fc500de02dc3258131002602c40298085000a038401e931d004b190c037401380a6126c00280e1007a024c098801300de0092009c00501c2014c02b8093002604c424d809f004b006c0648089004a02dc8a1808a813f00140708edf0ae63c0437a8e9b1e12398c2c3825b013a4a5c84185e70652068c28580c30f1d004e098803d01b6037405086f50dda3a6c78487af1cc638f412c82a904b602740fc81f704060ca4022809b013e15cc0378587210618ac2f380130346142c3c7874b0e821f4c0ab9062813f006c0648089044e14542ba8f9122d6029a049c05700a60014070803d00fe0b8c04b809f00de006c0448025012602dc0b0813725de05144ae901312c9027e04f809d05d20bbc8ed409f9cc639a437a873101f6028204ed101044202242b9801a812f0b8c029807d02823ff202bc05309360014070803d047a022400d806f00ae04c432580a280af014c11e8089003600140708edf0dda1d7401e806f0c8608dc02b8097244e02f204bc07f000a03840358f9704ae027c95b815500fa02dc079809a80af014c24d800501c200f420880970112006c76f857300de1bd474d8587013a08dc11c80570147074c05340578bce0014070808900363b7c3788ee50dda1d7437a8e9b0c86014c2b9803d01b6037403f8fc50c96191405b8131013e02f41af80571c9e0f348478373089613d43c6409f9f2e0614972409d80a60014070803d012e022400d806f0ae63b7c37a8e9b0b0e179c7318f090936036c06e8fd11e020964154825b210608840fb81a3065218ac285878f0e821b8407383ef083d025e029800501c200f406d80dd07a608f401280b701ae029c04b80c91dbe01bc06a8b450dea1c7474d8e630896113410891010bce13d417486548127014c00280e1004a02dc11e8575007a01fc04980c9012e029c7c887ab1f0a1ca40509101058e0434977807c812f0014070803d228650440988129028a02843db807c812708f41e98edf04d61c743d584a502b5022e01d80a6810b006c044823d00a500060008cb281070004670407f8002024a03dc00119a901e60008caa80ef0004658407580023312038c001185d01b60008d068047000401140698002333a030c00119c9017e0008ce280bb00045d6405b8002337202ac0011a0501460008cd6809f000466f404b8002336a023c001165d00c60008030805b1a34090402b853a0a64146907f02e900860008021005a012c015910b01d100ae00080310056000405c8020805700040258403004e045c24d8047026a00840958139008600ac0248fab0dea1bc43798f090e0e1e0c03b8f4300f2111406682010f7211e407180e50662193c328810501fe057402a87190e7e1b6412f823903ea0962015c0270056045a026c3b5106612fc22d8637076900fe52083eb149500c60498031016d00e611e8e9b1e12398c10882590c26140c0ce4031806a001401880830206100c09c8a271f5500c601881df007a00e40298575047a009404e86f51cc6088416386c7016100e601e945900f900d605c8040806302e402080b7011204c40ef8edf0dea1bc40298e630e0e100c3098013027500b605c812a804b00f41e984470ed6027400b8e448037009c0644007876e0812000c02514b6006c0038001018a31ea012c00700020064603401b8002001c04440099cce0b32003c03f004e031401f8027077215dc054800709ce0fb4004801b0ab21574843859b05ae392a00dc02707720fb40e6868d010a0902004c03f004e001c27383b907da031c0d585770152002400d802503120634016840702a6070c12785550ac2426412383b51d6e210c60481f91ab100b601383b902f606242738577050a01447c6802d0b3612343f987fb086a236a016c515081208b40404025815200fc00380090036009c2738ab307720fb42bb8025103a060c0c9802d080e1e4c0188535224e06cc2cd831306ba3aec2104031807e009c273879308222acc1dc81ab0aee42642df8247046e0ed410e8ecf06f500b610c8f8c804b02a401f80070012006c01384e71566) (q (ReplayFast.packedGroup 6 0x4d9c30b93bc803f009c1de801f00422c0405240218bae11549d4401f9d62009c1de86d50da2188c1438289019e1a7c984848e803b008c013886d24b602942f6862305120af47ff40118262004402440198cd20004005808a802f000401d401180ca004409240058016005c277800b0cd21b2c0c58027077a000400240178002022a006c001002a03240588041004a014c0ef8edf0dea3a6c7238503003a0034098823301ea01f400c801f0066067a006c4650ae6077c00080431e2a3b7c37a8e9b1c8e179c73187af01ba036c05882e3001a022411e86e907a6056c7c8801703461dac31487c8801b077c76f86f10ece3b94006936b017900360ef8401000202c40818f4d0136074c00680a7082204fa00ec015080e0092007c00f0f7d003600692b6803700341c14009816200240204013800202c2004c0c9002602dc0538edf08020022001d165000500669668002802b02e4001400f82d6000a006c06b00050016002869f0c6e20da005c0bf0005001604a80038002000c025805b22160012003c01900b9000e001807100fe13b41db80070a8e031c00683ec800f01fc063804f203a0172002c0710007031403f4001800a000c0058071000204e4001800b00e2001c027815f00bd0016001800b00e2151c0038003018e0014006c01500b9001600384e70006015c1f6400180060034000805d018e0012000d01d001e0004002800325f20056027838526d60142008c13702bd003e001804a8003000c025800300020036038800b818a001e001807e8003001c00284e308a200040c0818909824c6c9ff91e08003001c271800111ea1fec21788ea800300140038001076e0264005816f029e08cc433400b800a001c000809909c6002c0a7817b091a08cc8dd885f0fc21b7c12e400b84320012003c005076e11441da80110afa00342718003003a0054003800f00424c6c00586430035008600283b70002004400a8007001e138c3c884510cfe0ed42b7800d013204a40a2814f031a028417082330dea3a6c0108588802b007400283b708a20ed4008857d0f22138c33f856f001a000404c8015028608cc16d818d018e003c78a8021946a28b441e803e803b00141db8451076a15bc0068f8d018e05ec00793732635006e0378046802b0edc271814f037a002c14a8ed08023138c00283b70002114402683b5002a16042e680110cf2053c10c4015876e172c29080119d1641aa007c03d00b90036000800c8017114410f800a801b000c04140018006000403a400b8fd20fcc3394001800a463c00681710006002c007918f000601a40028003231e00340b88011010e0002008c0050006463c0068171001600441a680151dd201e200ac4e3035a00bc00e918f000a02640c68eb710b201642ae8073045900460368077069a3ba4164818d112d003e2c5807b001e01da006c3b701b202d41a091ba8017463c00283b70006169c128800b0a4e004400680d9002a05948dd4011a31e000c034400d82e2000c2d3825100160034007c2c9145a05c400283b70a4e138c228804d076a000c128918f013208b42c7859107da49cc0b7837702f60fcc8dd91450d32387c14c82891da250ac71b8ab312ce2de452e400d800601e2005c23d10f100160018005272d000e05f8035001e1824340800d0006002c05d816d012a006c1b4806b1f2e494c11b86990bae172c2ea80310a7e029c04480c900ba15c476f803d1e2a3c0437a86471d363c243d7821104b200442d7401b817603840078681001602f404483cf1dbe1bd43d7815b00a5003e0058a6700610036001800b0522176434c8a670019000e05f801b0262002c01884e902da3c9c05c800f045a3b5c0018193031a0d6c36080812086018a001c00b017e00c4228869102da02e400d813109d23c9c76b800f045a000c463801b001e479c05c822d09d246840404003800628bc0c48037091a020200dc16d001602fc01880b9001e053c33683592286463c0d28ed4801f02fc010801b1d16003a010c01b001e00840b684e925a2002c2e8802b1da1008600d8401001602ec0b680b90062008400f8e8900ba010476f80cb0a2e0764378402189d205b4007800b00623c9c34584510d223e5c20d80b900360fcc96880bb012a46fc01085df0bfa00a48c783bd02224b82014c05d019202240208edf0dea00e40294021801e006c2e68e8a803702e4012400f89d205b486a800b001b02fc018400b801a02fc05b800b08ba01f405d802128b600d2005c0bf001602e4042804080173d0c0d8800d001601ac05d800f09ce029c1c78955003602dc8a9864915b9003e005806700d605b4014400d8016019c03580bf01723bfc0208ed10025002e05f80b902da0104042800d0016255434987d8801b02fc01380b90082021496d816d012a0fd41f984c71dfe0032005c0bf0036014c96d82370172010405d805d1dbe1bd47319297008a1bc47729083001e0184287808d0122021401685df09d217d42fe800b014d01868b6809a805b02fc013801b00a64b6c11b80b9008202ec02e8edf0dea398c94b8045011a0244042850f0bbe17d42f785fd0016029c01686ca801702fc05c80410176017476f86f51cc63c2474d857325b608dc7e28b7304b602dc098834b0016053c8fb4055820202fc02a4049800a012202ec0e1017e017202fc0c700b9) (ReplayFast.packedGroup 3 0x2c0038003000a000401881d3002a0492003c003000a0004003803103a6442c02a4007800a000c000811303a600c2002c0010006002c018800b004e005435080030012077a001c00b000a000c0064005802a001c0058045271e0102001c00b002e029c01380030cea0ef400280010232053c8a18807228213bc0e591d908aa1b44007869e800b0d64001c0030016004a001c00b0006126c277808a8007006400880050016000c2ae855924e63b6400d885b03bd000e011802503be3b64001808e8023002c0e4849b0046009c00c8011003a007c2e58519014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32238 : (runProg 6 (evenMask 217) (s32238,get4 s32238 0) p32238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h22 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1006 24),Z5383,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2117,(R (R Z6843 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7793,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u72 Z184 72),Z4424,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1357 u74 74),(R Z5615 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2365,Z7003,Z2365,Z2365⟩,Z3211⟩,⟨⟨(R u10 Z579 10),Z4668,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1530,(R (R Z5853 u56 56) u120 120),Z1530,Z1530⟩,⟨Z2537,Z7165,Z2537,Z2537⟩,Z3388⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5095 u22 22),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1814 u103 103),Z6610,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2748 u85 85),(R (R (R Z7596 u34 34) u85 85) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4174 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1066 u22 22),(R (R Z5433 u22 22) u36 36),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R Z2220 u108 108),Z6871,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4498 u56 56) u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u91 Z1392 91),(R (R (R Z5713 u36 36) u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,Z7029,Z2392,Z2392⟩,Z3264⟩,⟨⟨Z666,Z4724,Z666,Z666⟩,⟨Z1549,Z6060,Z1549,Z1549⟩,⟨(R Z2592 u98 98),(R (R Z7357 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3491⟩,⟨⟨(R u1 Z842 1),(R (R Z5134 u56 56) u120 120),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6729,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2803 u120 120),(R (R Z7688 u34 34) u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4264,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1156 24),(R (R (R (R Z5469 u22 22) u36 36) u56 56) u120 120),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6921,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3155⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4552,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1429 91),(R Z5759 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2430 u103 103),Z7090,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3297⟩,⟨⟨(R u80 Z699 80),(R (R Z5008 u56 56) u120 120),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1591 91),(R (R Z6364 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,(R Z7496 u85 85),Z2644,Z2644⟩,Z3572⟩,⟨⟨Z918,(R (R Z5168 u56 56) u120 120),Z918,Z918⟩,⟨(R u101 Z1941 101),Z6768,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7739 u34 34) u98 98),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4336 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5550 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),(R Z6968 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3194⟩,⟨⟨(R u10 Z478 10),Z4616,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1499 u85 85),(R Z5787 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2464,(R (R Z7134 u34 34) u98 98),Z2464,Z2464⟩,Z3341⟩,⟨⟨(R u80 Z752 80),Z5065,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6549 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2689,Z7538,Z2689,Z2689⟩,Z3645⟩,⟨⟨(R u27 Z945 27),(R Z5276 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6804,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R (R Z7762 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4138,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1025,Z5398,Z1025,Z1025⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6847 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7807,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z191,Z4444,Z191,Z191⟩,⟨(R u91 Z1379 91),Z5636,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2369,Z7008,Z2369,Z2369⟩,Z3239⟩,⟨⟨(R u80 Z608 80),Z4688,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1535,(R (R Z5870 u56 56) u120 120),Z1535,Z1535⟩,⟨Z2554,(R Z7307 u85 85),Z2554,Z2554⟩,Z3417⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z5101 u22 22),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1854,Z6658,Z1854,Z1854⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7601 u85 85),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4182,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R Z5443 u22 22),Z1140,Z1140⟩,⟨(R u44 Z2226 44),Z6877,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z300,Z4520,Z300,Z300⟩,⟨(R u27 Z1399 27),Z5732,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2403,Z7054,Z2403,Z2403⟩,Z3270⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨(R u27 Z1554 27),Z6070,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2615,(R (R Z7361 u34 34) u98 98),Z2615,Z2615⟩,Z3519⟩,⟨⟨(R u65 Z866 65),Z5140,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1893 101),(R Z6735 u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2817,(R (R Z7693 u34 34) u98 98),Z2817,Z2817⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4286,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R Z5478 u22 22),Z1193,Z1193⟩,⟨(R u37 Z2285 37),Z6926,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3172⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R Z4574 u36 36) u56 56) u120 120),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1455,(R Z5765 u36 36),Z1455,Z1455⟩,⟨Z2435,(R Z7099 u85 85),Z2435,Z2435⟩,Z3306⟩,⟨⟨Z707,(R Z5018 u36 36),Z707,Z707⟩,⟨(R u91 Z1598 91),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z7513,Z2649,Z2649⟩,Z3579⟩,⟨⟨Z924,Z5176,Z924,Z924⟩,⟨(R u37 Z1961 37),Z6774,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2929 57),(R (R Z7744 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4355 u22 22) u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5570,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2339,Z6983,Z2339,Z2339⟩,Z3198⟩,⟨⟨(R u27 Z518 27),Z4632,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,(R (R Z5798 u56 56) u120 120),Z1504,Z1504⟩,⟨(R u80 Z2471 80),Z7140,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3355⟩,⟨⟨(R u80 Z757 80),(R Z5073 u22 22),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1765,(R (R Z6553 u34 34) u98 98),Z1765,Z1765⟩,⟨(R Z2696 u120 120),Z7556,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3663⟩,⟨⟨(R u91 Z977 91),(R Z5314 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u72 Z2052 72),(R Z6809 u85 85),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u57 Z2956 57),(R (R Z7766 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4148,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1035,(R (R Z5404 u56 56) u120 120),Z1035,Z1035⟩,⟨Z2170,Z6857,Z2170,Z2170⟩,⟨(R u44 Z3069 44),Z7815,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4460,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1383 91),(R (R Z5659 u56 56) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2377,Z7015,Z2377,Z2377⟩,Z3247⟩,⟨⟨Z640,Z4708,Z640,Z640⟩,⟨Z1540,(R Z5978 u85 85),Z1540,Z1540⟩,⟨Z2574,(R Z7323 u85 85),Z2574,Z2574⟩,Z3445⟩,⟨⟨(R u80 Z819 80),(R Z5117 u36 36),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1867 u98 98),Z6720,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2788,(R Z7608 u85 85),Z2788,Z2788⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4204,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z5454 u22 22) u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 Z2233 44),Z6892,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z324 u8 8),Z4536,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1421 91),Z5736,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2409,Z7066,Z2409,Z2409⟩,Z3277⟩,⟨⟨Z679,(R (R Z4948 u56 56) u120 120),Z679,Z679⟩,⟨(R u27 Z1565 27),(R (R Z6129 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,Z7373,Z2621,Z2621⟩,Z3545⟩,⟨⟨(R Z904 u22 22),Z5147,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1902 101),Z6740,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2829 u56 56),Z7699,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4316 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5493 u22 22),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),Z6951,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3178⟩,⟨⟨(R u65 Z447 65),Z4592,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1476,(R Z5772 u36 36),Z1476,Z1476⟩,⟨(R u44 Z2440 44),Z7119,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R Z3314 u120 120)⟩,⟨⟨Z717,Z5026,Z717,Z717⟩,⟨(R u80 Z1635 80),(R (R Z6534 u34 34) u98 98),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7526 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3599⟩,⟨⟨Z928,(R (R Z5187 u56 56) u120 120),Z928,Z928⟩,⟨(R u37 Z1971 37),Z6778,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2934 121),(R (R Z7754 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3880⟩⟩,⟨⟨⟨Z139,(R Z4368 u22 22),Z139,Z139⟩,⟨(R u10 Z1324 10),(R Z5588 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2348,(R (R Z6993 u34 34) u98 98),Z2348,Z2348⟩,Z3202⟩,⟨⟨(R u91 Z550 91),Z4652,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1512,Z5820,Z1512,Z1512⟩,⟨(R u80 Z2481 80),Z7144,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3375⟩,⟨⟨Z764,(R (R Z5084 u56 56) u120 120),Z764,Z764⟩,⟨(R Z1789 u36 36),(R (R Z6560 u34 34) u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2703 37),(R Z7584 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3691⟩,⟨⟨Z985,(R Z5353 u36 36),Z985,Z985⟩,⟨Z2086,(R Z6817 u85 85),Z2086,Z2086⟩,⟨(R u121 Z2976 121),Z7772,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4158,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1040 u88 88),(R Z5419 u22 22),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2211,Z6861,Z2211,Z2211⟩,⟨Z3093,Z7839,Z3093,Z3093⟩⟩,⟨⟨Z247,Z4472,Z247,Z247⟩,⟨(R u91 Z1388 91),(R (R Z5689 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2381,Z7025,Z2381,Z2381⟩,Z3259⟩,⟨⟨Z647,(R (R Z4716 u56 56) u120 120),Z647,Z647⟩,⟨Z1545,(R (R Z5992 u34 34) u98 98),Z1545,Z1545⟩,⟨Z2585,Z7347,Z2585,Z2585⟩,Z3463⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5125,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 Z1879 37),Z6725,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2799,(R Z7619 u85 85),Z2799,Z2799⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4240 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1149 24),(R Z5462 u22 22),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u44 Z2242 44),Z6897,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4544,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1425 91),(R (R Z5748 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,(R (R Z7085 u34 34) u98 98),Z2420,Z2420⟩,(R Z3290 u56 56)⟩,⟨⟨(R u10 Z689 10),(R Z4963 u22 22),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1584 91),(R (R Z6254 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,Z7387,Z2632,Z2632⟩,Z3550⟩,⟨⟨Z911,(R Z5155 u36 36),Z911,Z911⟩,⟨(R u101 Z1934 101),Z6746,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2847,(R (R Z7735 u34 34) u98 98),Z2847,Z2847⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4326 u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z5507 u22 22),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2313 101),(R Z6962 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3187⟩,⟨⟨(R u10 Z469 10),Z4604,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R Z1494 u85 85),(R (R (R Z5779 u36 36) u56 56) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2447 44),(R (R Z7129 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3319⟩,⟨⟨Z739,Z5039,Z739,Z739⟩,⟨(R u80 Z1648 80),(R (R Z6539 u34 34) u98 98),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2681,(R (R Z7530 u34 34) u98 98),Z2681,Z2681⟩,Z3619⟩,⟨⟨Z932,Z5192,Z932,Z932⟩,⟨Z2011,Z6797,Z2011,Z2011⟩,⟨(R u121 Z2941 121),(R (R Z7758 u34 34) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3891⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4406 u56 56) u120 120),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1351,Z5601,Z1351,Z1351⟩,⟨(R Z2354 u38 38),(R (R Z6998 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3206⟩,⟨⟨(R u91 Z558 91),(R (R Z4660 u56 56) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1524 u22 22),(R (R Z5849 u56 56) u120 120),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2503 57),Z7149,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3382⟩,⟨⟨Z776,(R Z5090 u22 22),Z776,Z776⟩,⟨Z1801,(R (R Z6566 u34 34) u98 98),Z1801,Z1801⟩,⟨(R u101 Z2732 101),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3706⟩,⟨⟨(R u24 Z1001 24),(R Z5373 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u121 Z2102 121),Z6835,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2980 121),Z7785,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4120,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1008 24),(R (R Z5386 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6844 u34 34) u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7803,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u72 Z185 72),Z4428,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1358 u74 74),(R Z5616 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2366,Z7004,Z2366,Z2366⟩,Z3219⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4672,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1531,(R (R Z5857 u56 56) u120 120),Z1531,Z1531⟩,⟨Z2541,Z7166,Z2541,Z2541⟩,Z3390⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z5098 u22 22) u56 56) u120 120),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1817 u103 103),Z6614,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,(R Z7597 u85 85),Z2753,Z2753⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4176 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1067 u22 22),(R Z5436 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2221 u108 108),Z6873,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u72 Z284 72),(R (R Z4500 u56 56) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1393 91),(R Z5714 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2394,Z7030,Z2394,Z2394⟩,Z3265⟩,⟨⟨Z668,Z4726,Z668,Z668⟩,⟨Z1550,(R (R Z6061 u34 34) u98 98),Z1550,Z1550⟩,⟨(R Z2593 u98 98),(R (R Z7358 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3495⟩,⟨⟨(R u1 Z849 1),Z5136,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u101 Z1890 101),Z6730,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,(R (R Z7689 u34 34) u98 98),Z2804,Z2804⟩,Z3813⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4278,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u24 Z1158 24),(R (R Z5470 u22 22) u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6922 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3158⟩,⟨⟨(R u72 Z392 72),(R Z4556 u36 36),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1430 91),(R Z5760 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2432 u103 103),(R Z7096 u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3300⟩,⟨⟨(R u80 Z700 80),(R Z5013 u36 36),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1592 91),Z6368,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,(R Z7498 u85 85),Z2645,Z2645⟩,Z3574⟩,⟨⟨Z920,Z5171,Z920,Z920⟩,⟨(R Z1957 u98 98),(R (R Z6769 u34 34) u98 98),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7740 u34 34) u98 98),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4344 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5555 u56 56) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2325,(R Z6969 u85 85),Z2325,Z2325⟩,Z3195⟩,⟨⟨(R u10 Z481 10),Z4620,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1500,(R Z5788 u36 36),Z1500,Z1500⟩,⟨(R u80 Z2465 80),(R (R Z7135 u34 34) u98 98),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3351⟩,⟨⟨(R u80 Z753 80),Z5066,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6550 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2693,Z7540,Z2693,Z2693⟩,Z3647⟩,⟨⟨(R u27 Z954 27),Z5295,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6805,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2948 57),(R (R Z7763 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4064 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4140,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,(R (R Z5399 u56 56) u120 120),Z1029,Z1029⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6850,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7808,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4452,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1380 91),(R (R Z5647 u56 56) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,Z7010,Z2371,Z2371⟩,Z3240⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4696 u56 56) u120 120),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1537,(R (R Z5871 u56 56) u120 120),Z1537,Z1537⟩,⟨(R Z2565 u34 34),(R (R Z7310 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3420⟩,⟨⟨(R u80 Z816 80),(R (R Z5111 u56 56) u120 120),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1863,Z6713,Z1863,Z1863⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7604 u85 85),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4184,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1141,(R (R Z5444 u22 22) u36 36),Z1141,Z1141⟩,⟨(R u44 Z2227 44),Z6880,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z321 u8 8),Z4524,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1400 27),Z5733,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R (R Z7058 u34 34) u98 98),Z2404,Z2404⟩,Z3271⟩,⟨⟨(R u10 Z676 10),Z4910,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1558 27),Z6080,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2616,Z7362,Z2616,Z2616⟩,Z3524⟩,⟨⟨(R u65 Z872 65),(R (R Z5144 u56 56) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1898 101),Z6737,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R (R Z7694 u34 34) u98 98),Z2824,Z2824⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4300 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1194,(R (R (R Z5490 u22 22) u56 56) u120 120),Z1194,Z1194⟩,⟨(R u37 Z2287 37),Z6927,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3173⟩,⟨⟨Z406,(R (R (R Z4576 u36 36) u56 56) u120 120),Z406,Z406⟩,⟨Z1461,(R Z5767 u36 36),Z1461,Z1461⟩,⟨(R u44 Z2436 44),(R Z7101 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u80 Z711 80),(R Z5020 u36 36),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1606,(R Z6418 u85 85),Z1606,Z1606⟩,⟨Z2651,(R (R Z7522 u34 34) u98 98),Z2651,Z2651⟩,Z3589⟩,⟨⟨Z925,Z5177,Z925,Z925⟩,⟨(R u37 Z1962 37),Z6775,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2931 121),(R (R Z7745 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4356 u22 22) u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5571,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,Z6986,Z2341,Z2341⟩,Z3199⟩,⟨⟨(R u27 Z531 27),(R (R Z4634 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1506,Z5799,Z1506,Z1506⟩,⟨Z2475,Z7141,Z2475,Z2475⟩,Z3359⟩,⟨⟨(R u80 Z758 80),(R Z5078 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1786 u36 36),(R (R Z6554 u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2698 u120 120),Z7559,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3670⟩,⟨⟨(R u91 Z979 91),(R (R Z5317 u22 22) u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u72 Z2055 72),(R Z6810 u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2973 121),(R (R Z7767 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4150 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1036 u88 88),(R (R Z5408 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2175 44),Z6858,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3074,Z7833,Z3074,Z3074⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4464,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1384 91),(R (R (R Z5668 u36 36) u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2378,Z7022,Z2378,Z2378⟩,Z3251⟩,⟨⟨Z642,(R (R Z4710 u56 56) u120 120),Z642,Z642⟩,⟨Z1541,Z5986,Z1541,Z1541⟩,⟨Z2578,(R Z7324 u85 85),Z2578,Z2578⟩,Z3446⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5120,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6721 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2796,(R Z7609 u85 85),Z2796,Z2796⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5457 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2235 44),Z6893,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u72 Z332 72),(R (R Z4538 u56 56) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1422 91),Z5737,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,Z7067,Z2411,Z2411⟩,Z3280⟩,⟨⟨Z680,(R (R Z4956 u22 22) u36 36),Z680,Z680⟩,⟨(R u27 Z1570 27),(R (R Z6130 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2626,Z7374,Z2626,Z2626⟩,Z3546⟩,⟨⟨(R Z906 u22 22),(R Z5148 u36 36),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1903 101),Z6743,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2830 u56 56),Z7701,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4320 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R (R Z5503 u22 22) u56 56) u120 120),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),Z6953,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3180⟩,⟨⟨(R u65 Z450 65),Z4594,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1477,(R Z5773 u36 36),Z1477,Z1477⟩,⟨(R u44 Z2441 44),Z7124,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z722 u74 74),Z5029,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u80 Z1642 80),(R (R Z6536 u34 34) u98 98),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2675,(R (R Z7527 u34 34) u98 98),Z2675,Z2675⟩,Z3613⟩,⟨⟨Z929,(R (R Z5188 u56 56) u120 120),Z929,Z929⟩,⟨(R u37 Z1972 37),(R Z6793 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2935 121),(R (R Z7755 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4376,Z141,Z141⟩,⟨Z1329,Z5591,Z1329,Z1329⟩,⟨(R Z2350 u38 38),(R (R Z6995 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3203⟩,⟨⟨(R u91 Z554 91),Z4656,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,(R (R Z5843 u56 56) u120 120),Z1513,Z1513⟩,⟨(R Z2482 u108 108),Z7146,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3376⟩,⟨⟨Z765,Z5086,Z765,Z765⟩,⟨Z1791,(R (R Z6562 u34 34) u98 98),Z1791,Z1791⟩,⟨(R u37 Z2710 37),(R (R (R Z7588 u34 34) u85 85) u98 98),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3692⟩,⟨⟨Z989,(R (R Z5359 u56 56) u120 120),Z989,Z989⟩,⟨(R u121 Z2093 121),(R (R Z6829 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2977 121),Z7775,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4162,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5427 u22 22) u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2214,Z6862,Z2214,Z2214⟩,⟨Z3096,Z7845,Z3096,Z3096⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4480,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1389 91),Z5691,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,Z7026,Z2382,Z2382⟩,Z3260⟩,⟨⟨Z650,(R (R Z4718 u56 56) u120 120),Z650,Z650⟩,⟨Z1546,Z5997,Z1546,Z1546⟩,⟨(R Z2588 u98 98),(R (R Z7353 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3465⟩,⟨⟨(R u80 Z826 80),Z5127,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 Z1880 37),Z6726,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2800 u120 120),(R Z7620 u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3792⟩⟩,⟨⟨⟨Z35,Z4252,Z35,Z35⟩,⟨(R u24 Z1151 24),(R Z5463 u22 22),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6898,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4546,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1426 91),(R (R Z5749 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2424,Z7086,Z2424,Z2424⟩,Z3291⟩,⟨⟨(R u10 Z690 10),Z4980,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1585 91),(R (R Z6256 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,Z7394,Z2639,Z2639⟩,Z3551⟩,⟨⟨Z913,(R Z5156 u36 36),Z913,Z913⟩,⟨(R u101 Z1935 101),Z6747,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2850,(R (R Z7736 u34 34) u98 98),Z2850,Z2850⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4328 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z5508 u22 22),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2316 101),(R Z6963 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3188⟩,⟨⟨(R u10 Z471 10),(R (R Z4606 u56 56) u120 120),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1495 u85 85),(R (R (R Z5783 u36 36) u56 56) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2449,(R (R Z7131 u34 34) u98 98),Z2449,Z2449⟩,Z3321⟩,⟨⟨(R Z747 u16 16),(R Z5058 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1651 80),(R (R Z6540 u34 34) u98 98),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2683,Z7533,Z2683,Z2683⟩,Z3620⟩,⟨⟨Z933,Z5201,Z933,Z933⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6798,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R (R Z7759 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4050⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4407 u56 56) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1354 u74 74),(R (R Z5604 u56 56) u120 120),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2355 u38 38),(R (R Z6999 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3207⟩,⟨⟨Z560,Z4662,Z560,Z560⟩,⟨(R Z1526 u22 22),Z5850,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2516 121),Z7150,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3384⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5091 u22 22),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1811,(R (R Z6568 u34 34) u98 98),Z1811,Z1811⟩,⟨(R u101 Z2734 101),(R (R (R Z7593 u34 34) u85 85) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3727⟩,⟨⟨(R u24 Z1002 24),(R (R (R Z5378 u36 36) u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u121 Z2106 121),(R (R Z6839 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2981 121),Z7786,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4106 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4130 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,Z5388,Z1018,Z1018⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6845 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7804,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u72 Z186 72),Z4436,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1377 27),(R (R Z5621 u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z7005,Z2367,Z2367⟩,Z3233⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R (R Z4680 u56 56) u120 120),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1532,(R (R Z5863 u56 56) u120 120),Z1532,Z1532⟩,⟨Z2545,Z7169,Z2545,Z2545⟩,Z3413⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5099 u22 22),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1850,Z6653,Z1850,Z1850⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7599 u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4178,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R (R Z5439 u22 22) u56 56) u120 120),Z1138,Z1138⟩,⟨Z2222,Z6874,Z2222,Z2222⟩,(R Z3103 u108 108)⟩,⟨⟨(R u72 Z287 72),Z4506,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1394,(R Z5716 u36 36),Z1394,Z1394⟩,⟨Z2398,Z7033,Z2398,Z2398⟩,Z3267⟩,⟨⟨Z669,Z4728,Z669,Z669⟩,⟨Z1551,(R (R Z6062 u34 34) u98 98),Z1551,Z1551⟩,⟨Z2594,(R (R Z7359 u34 34) u98 98),Z2594,Z2594⟩,Z3496⟩,⟨⟨Z852,(R Z5138 u36 36),Z852,Z852⟩,⟨(R u101 Z1891 101),Z6732,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2805 u120 120),(R (R Z7691 u34 34) u98 98),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4280,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1164,(R (R Z5472 u22 22) u36 36),Z1164,Z1164⟩,⟨Z2276,Z6923,Z2276,Z2276⟩,Z3160⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4560 u36 36),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1446,(R Z5761 u36 36),Z1446,Z1446⟩,⟨(R Z2433 u103 103),(R (R (R Z7097 u34 34) u85 85) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3302⟩,⟨⟨(R u80 Z701 80),(R Z5014 u36 36),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1596 91),Z6370,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R Z7499 u85 85),Z2646,Z2646⟩,Z3575⟩,⟨⟨Z921,(R (R Z5174 u56 56) u120 120),Z921,Z921⟩,⟨(R u37 Z1959 37),Z6771,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2858 u103 103),(R (R Z7742 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4348 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5568 u56 56) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2329,(R Z6970 u85 85),Z2329,Z2329⟩,Z3196⟩,⟨⟨(R u10 Z484 10),Z4624,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1501,Z5789,Z1501,Z1501⟩,⟨Z2469,(R (R Z7136 u34 34) u98 98),Z2469,Z2469⟩,Z3352⟩,⟨⟨(R u80 Z754 80),Z5071,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6551 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2694 u120 120),Z7541,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3651⟩,⟨⟨(R u91 Z967 91),Z5296,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6807 u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),(R (R Z7764 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1030,Z5401,Z1030,Z1030⟩,⟨(R (R Z2168 u74 74) u98 98),Z6851,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7811,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4454 u56 56) u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1381 91),(R (R Z5648 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z7011,Z2374,Z2374⟩,Z3245⟩,⟨⟨Z621,Z4700,Z621,Z621⟩,⟨Z1538,Z5966,Z1538,Z1538⟩,⟨Z2568,Z7311,Z2568,Z2568⟩,Z3441⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5115,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6715,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2784,(R Z7606 u85 85),Z2784,Z2784⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4198,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R (R Z5450 u22 22) u56 56) u120 120),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2229 44),Z6885,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z322 u8 8),Z4526,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1401 27),(R (R Z5734 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,Z7059,Z2406,Z2406⟩,Z3274⟩,⟨⟨(R u10 Z677 10),(R (R Z4917 u56 56) u120 120),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1559 27),Z6081,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2618,Z7366,Z2618,Z2618⟩,Z3525⟩,⟨⟨Z883,Z5145,Z883,Z883⟩,⟨(R u101 Z1899 101),(R (R Z6738 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2827 u56 56),(R (R Z7695 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4302,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5491 u22 22),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2290 37),Z6931,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3174⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4584 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1467,(R (R (R Z5770 u36 36) u56 56) u120 120),Z1467,Z1467⟩,⟨Z2437,(R Z7102 u85 85),Z2437,Z2437⟩,(R Z3312 u120 120)⟩,⟨⟨(R u80 Z712 80),Z5021,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u24 Z1621 24),(R (R Z6494 u34 34) u98 98),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2656,(R (R Z7523 u34 34) u98 98),Z2656,Z2656⟩,Z3595⟩,⟨⟨Z926,(R (R Z5179 u56 56) u120 120),Z926,Z926⟩,⟨(R u37 Z1969 37),Z6776,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2932 121),(R (R Z7746 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4360 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5581 u56 56) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,Z6988,Z2342,Z2342⟩,Z3200⟩,⟨⟨(R u91 Z541 91),(R (R Z4636 u56 56) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1507,Z5814,Z1507,Z1507⟩,⟨(R u80 Z2476 80),Z7142,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3372⟩,⟨⟨(R u80 Z759 80),Z5079,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1787 u36 36),(R (R Z6556 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2699 u120 120),(R (R (R Z7578 u34 34) u85 85) u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3689⟩,⟨⟨(R u91 Z980 91),(R (R (R Z5323 u22 22) u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2058 u103 103) u120 120),(R Z6813 u85 85),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u121 Z2974 121),(R (R Z7768 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4154,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1037 u88 88),(R (R Z5412 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2207,Z6859,Z2207,Z2207⟩,⟨Z3089,Z7835,Z3089,Z3089⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4468,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1385 91),(R Z5670 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2379,Z7023,Z2379,Z2379⟩,Z3257⟩,⟨⟨Z643,(R (R Z4712 u56 56) u120 120),Z643,Z643⟩,⟨Z1543,(R (R Z5989 u34 34) u98 98),Z1543,Z1543⟩,⟨Z2580,(R (R Z7343 u34 34) u98 98),Z2580,Z2580⟩,Z3447⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z5123 u56 56) u120 120),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R Z1869 u108 108),Z6722,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2797,(R Z7610 u85 85),Z2797,Z2797⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5460 u22 22) u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2236 44),Z6895,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u72 Z334 72),(R (R Z4540 u56 56) u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1423 91),(R (R Z5739 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R Z7082 u85 85),Z2414,Z2414⟩,Z3283⟩,⟨⟨Z681,(R Z4957 u22 22),Z681,Z681⟩,⟨(R u27 Z1571 27),(R (R Z6131 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2627,Z7383,Z2627,Z2627⟩,Z3547⟩,⟨⟨Z907,(R Z5150 u36 36),Z907,Z907⟩,⟨(R (R u101 Z1904 101) u103 103),Z6744,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2831 u56 56),Z7719,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4322 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1206 24),(R (R (R Z5505 u22 22) u56 56) u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2310 101),Z6954,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3181⟩,⟨⟨(R Z455 u74 74),Z4596,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1483,(R (R (R Z5775 u36 36) u56 56) u120 120),Z1483,Z1483⟩,⟨Z2443,Z7126,Z2443,Z2443⟩,(R Z3316 u120 120)⟩,⟨⟨Z724,Z5033,Z724,Z724⟩,⟨(R u80 Z1644 80),(R (R Z6537 u34 34) u98 98),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2676,(R (R Z7528 u34 34) u98 98),Z2676,Z2676⟩,Z3614⟩,⟨⟨Z930,Z5190,Z930,Z930⟩,⟨(R u37 Z1973 37),Z6795,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),(R (R Z7756 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3883⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4390,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1344,(R (R Z5594 u56 56) u120 120),Z1344,Z1344⟩,⟨(R Z2351 u38 38),(R (R Z6996 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3204⟩,⟨⟨(R u91 Z555 91),(R (R Z4658 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1516,(R (R Z5847 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z7147,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3378⟩,⟨⟨Z768,(R Z5088 u22 22),Z768,Z768⟩,⟨Z1799,(R (R Z6563 u34 34) u98 98),Z1799,Z1799⟩,⟨(R u37 Z2716 37),(R (R (R Z7589 u34 34) u85 85) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3694⟩,⟨⟨(R u24 Z990 24),Z5366,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u121 Z2096 121),Z6830,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2978 121),Z7782,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4164,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1063 u22 22),(R Z5431 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2217 u108 108),Z6869,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4488,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1390 91),(R (R Z5702 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,Z7027,Z2388,Z2388⟩,Z3262⟩,⟨⟨Z651,(R (R Z4720 u56 56) u120 120),Z651,Z651⟩,⟨Z1547,Z5999,Z1547,Z1547⟩,⟨(R Z2590 u98 98),(R (R Z7354 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3483⟩,⟨⟨Z830,(R Z5128 u36 36),Z830,Z830⟩,⟨(R u37 Z1881 37),Z6727,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2801 u120 120),(R Z7626 u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4256 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1152 24),(R (R Z5464 u22 22) u36 36),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6899,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u72 Z386 72),Z4548,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1427 91),(R Z5754 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z7087,Z2427,Z2427⟩,Z3293⟩,⟨⟨Z691,(R (R Z4987 u56 56) u120 120),Z691,Z691⟩,⟨(R u91 Z1586 91),Z6262,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,(R (R (R Z7491 u34 34) u85 85) u98 98),Z2641,Z2641⟩,Z3564⟩,⟨⟨Z914,(R (R Z5161 u56 56) u120 120),Z914,Z914⟩,⟨(R u101 Z1939 101),Z6765,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7737 u34 34) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4330 u22 22) u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z5528 u56 56) u120 120),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2317 101),(R Z6965 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3192⟩,⟨⟨(R u10 Z472 10),(R (R Z4608 u56 56) u120 120),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1496,(R (R (R Z5784 u36 36) u56 56) u120 120),Z1496,Z1496⟩,⟨(R u44 Z2452 44),(R (R Z7132 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3326⟩,⟨⟨(R Z749 u16 16),Z5059,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1654 u88 88),(R (R Z6546 u34 34) u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2687,Z7534,Z2687,Z2687⟩,Z3642⟩,⟨⟨Z934,(R (R Z5231 u56 56) u120 120),Z934,Z934⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6800,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2944 121),(R (R Z7760 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4052⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4408 u56 56) u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1355,(R Z5610 u36 36),Z1355,Z1355⟩,⟨Z2358,(R (R Z7000 u34 34) u98 98),Z2358,Z2358⟩,Z3208⟩,⟨⟨Z565,Z4664,Z565,Z565⟩,⟨Z1527,Z5851,Z1527,Z1527⟩,⟨(R u121 Z2525 121),Z7158,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3385⟩,⟨⟨(R u80 Z806 80),(R (R Z5092 u22 22) u36 36),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1812 u103 103),Z6570,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2738 101),(R (R (R Z7594 u34 34) u85 85) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3729⟩,⟨⟨Z1003,(R Z5380 u36 36),Z1003,Z1003⟩,⟨(R u121 Z2109 121),(R (R Z6840 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2982 121),Z7787,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4108 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4136,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1019,Z5397,Z1019,Z1019⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6846 u34 34) u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7806,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z187,Z4440,Z187,Z187⟩,⟨(R u91 Z1378 91),(R (R Z5634 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z7007,Z2368,Z2368⟩,Z3234⟩,⟨⟨(R u80 Z596 80),Z4684,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1533,(R (R Z5869 u56 56) u120 120),Z1533,Z1533⟩,⟨Z2552,Z7172,Z2552,Z2552⟩,Z3415⟩,⟨⟨(R u80 Z813 80),(R Z5100 u22 22),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1851,Z6655,Z1851,Z1851⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7600 u85 85),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4180,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R Z5441 u22 22),Z1139,Z1139⟩,⟨(R u44 Z2224 44),Z6875,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3105⟩,⟨⟨Z298,Z4512,Z298,Z298⟩,⟨(R u27 Z1398 27),(R (R Z5721 u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,Z7036,Z2401,Z2401⟩,Z3268⟩,⟨⟨Z670,Z4730,Z670,Z670⟩,⟨Z1552,(R (R Z6064 u34 34) u98 98),Z1552,Z1552⟩,⟨Z2600,(R (R Z7360 u34 34) u98 98),Z2600,Z2600⟩,Z3517⟩,⟨⟨(R u65 Z859 65),Z5139,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1892 101),Z6734,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R (R Z7692 u34 34) u98 98),Z2806,Z2806⟩,Z3817⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4284,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1174,(R Z5474 u22 22),Z1174,Z1174⟩,⟨(R u37 Z2278 37),Z6924,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3169⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4564 u36 36),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1447,(R (R (R Z5764 u36 36) u56 56) u120 120),Z1447,Z1447⟩,⟨(R Z2434 u103 103),(R Z7098 u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3303⟩,⟨⟨Z706,(R (R (R Z5017 u36 36) u56 56) u120 120),Z706,Z706⟩,⟨(R u91 Z1597 91),Z6372,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R (R Z7512 u34 34) u98 98),Z2647,Z2647⟩,Z3577⟩,⟨⟨Z922,Z5175,Z922,Z922⟩,⟨(R u37 Z1960 37),Z6773,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2923 57),(R (R Z7743 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4354 u22 22) u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5569,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2336,(R (R Z6982 u34 34) u98 98),Z2336,Z2336⟩,Z3197⟩,⟨⟨Z512,Z4628,Z512,Z512⟩,⟨Z1503,Z5793,Z1503,Z1503⟩,⟨(R u80 Z2470 80),Z7139,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3353⟩,⟨⟨(R u80 Z755 80),Z5072,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6552 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2695 u120 120),Z7552,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3661⟩,⟨⟨(R u91 Z971 91),Z5297,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u72 Z2050 72),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u57 Z2951 57),(R (R Z7765 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4146,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1031,Z5402,Z1031,Z1031⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6852,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z3052,Z7814,Z3052,Z3052⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4456 u56 56) u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1382 91),Z5656,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2376,Z7012,Z2376,Z2376⟩,Z3246⟩,⟨⟨Z639,Z4704,Z639,Z639⟩,⟨Z1539,Z5968,Z1539,Z1539⟩,⟨Z2571,(R (R (R Z7322 u34 34) u85 85) u98 98),Z2571,Z2571⟩,Z3443⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5116,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6718 u85 85),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2786,(R Z7607 u85 85),Z2786,Z2786⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5452 u22 22),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 Z2230 44),(R (R Z6891 u34 34) u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z323 u8 8),Z4528,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1403 27),Z5735,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,Z7060,Z2407,Z2407⟩,Z3276⟩,⟨⟨(R u10 Z678 10),Z4945,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1560 27),(R Z6118 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2620,Z7371,Z2620,Z2620⟩,Z3540⟩,⟨⟨Z898,Z5146,Z898,Z898⟩,⟨(R u101 Z1901 101),Z6739,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2828 u56 56),(R (R Z7696 u34 34) u98 98),(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨Z88,Z4308,Z88,Z88⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5492 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R (R Z6949 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3175⟩,⟨⟨(R u65 Z443 65),(R Z4588 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1470,(R Z5771 u36 36),Z1470,Z1470⟩,⟨Z2438,(R (R Z7118 u34 34) u98 98),Z2438,Z2438⟩,Z3313⟩,⟨⟨(R u80 Z713 80),Z5022,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1629 u16 16),(R (R Z6496 u34 34) u98 98),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2662,(R (R Z7525 u34 34) u98 98),Z2662,Z2662⟩,Z3598⟩,⟨⟨Z927,(R (R Z5183 u56 56) u120 120),Z927,Z927⟩,⟨(R u37 Z1970 37),Z6777,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2933 121),(R (R Z7747 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4364 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R (R Z5582 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2345,(R (R Z6992 u34 34) u98 98),Z2345,Z2345⟩,Z3201⟩,⟨⟨(R u91 Z548 91),Z4640,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1510,(R (R Z5819 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u80 Z2477 80),Z7143,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3373⟩,⟨⟨(R u80 Z760 80),Z5081,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1788 u36 36),(R (R Z6558 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z7579 u85 85),Z2700,Z2700⟩,Z3690⟩,⟨⟨(R u91 Z982 91),(R (R Z5348 u56 56) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2064,(R Z6814 u85 85),Z2064,Z2064⟩,⟨(R u121 Z2975 121),Z7770,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4156,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1038 u88 88),(R (R Z5413 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2209,Z6860,Z2209,Z2209⟩,⟨Z3091,Z7836,Z3091,Z3091⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4470,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1387 91),(R Z5671 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2380,Z7024,Z2380,Z2380⟩,Z3258⟩,⟨⟨Z644,(R (R Z4714 u56 56) u120 120),Z644,Z644⟩,⟨Z1544,(R (R Z5990 u34 34) u98 98),Z1544,Z1544⟩,⟨Z2582,Z7344,Z2582,Z2582⟩,Z3456⟩,⟨⟨(R u80 Z822 80),Z5124,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6723,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2798,(R Z7611 u85 85),Z2798,Z2798⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4228,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,(R Z5461 u22 22),Z1148,Z1148⟩,⟨(R u44 Z2239 44),Z6896,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z352 u103 103),Z4542,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1424 91),(R (R Z5747 u56 56) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z7084,Z2418,Z2418⟩,(R Z3288 u56 56)⟩,⟨⟨(R u10 Z688 10),(R Z4959 u22 22),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1580 91),Z6138,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,Z7384,Z2630,Z2630⟩,Z3548⟩,⟨⟨Z910,(R (R (R Z5153 u36 36) u56 56) u120 120),Z910,Z910⟩,⟨(R u101 Z1933 101),Z6745,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2845,(R (R Z7733 u34 34) u98 98),Z2845,Z2845⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4324 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5506 u22 22),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u101 Z2311 101),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3186⟩,⟨⟨(R u10 Z462 10),Z4600,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1489,(R Z5778 u36 36),Z1489,Z1489⟩,⟨(R u44 Z2446 44),(R (R Z7128 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3317⟩,⟨⟨Z737,(R (R Z5038 u56 56) u120 120),Z737,Z737⟩,⟨Z1645,(R (R Z6538 u34 34) u98 98),Z1645,Z1645⟩,⟨Z2677,(R (R Z7529 u34 34) u98 98),Z2677,Z2677⟩,Z3615⟩,⟨⟨Z931,Z5191,Z931,Z931⟩,⟨(R u37 Z1974 37),(R (R Z6796 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),(R (R Z7757 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3890⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4394,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1348,Z5599,Z1348,Z1348⟩,⟨(R Z2353 u38 38),(R (R Z6997 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3205⟩,⟨⟨(R u91 Z557 91),(R (R Z4659 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1519,(R (R Z5848 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u57 Z2499 57),Z7148,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3380⟩,⟨⟨Z770,(R Z5089 u22 22),Z770,Z770⟩,⟨Z1800,(R (R Z6564 u34 34) u98 98),Z1800,Z1800⟩,⟨(R u101 Z2729 101),(R (R (R Z7591 u34 34) u85 85) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3696⟩,⟨⟨(R u24 Z995 24),(R (R Z5369 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u121 Z2100 121),Z6833,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),Z7783,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4171,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1065 u22 22),(R Z5432 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z2219 u108 108),Z6870,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3100⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4496,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1391 91),(R (R Z5703 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,Z7028,Z2389,Z2389⟩,Z3263⟩,⟨⟨Z665,Z4722,Z665,Z665⟩,⟨Z1548,Z6026,Z1548,Z1548⟩,⟨(R Z2591 u98 98),(R (R Z7356 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3489⟩,⟨⟨(R u1 Z836 1),Z5131,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1885 37),Z6728,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2802 u120 120),(R Z7629 u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4263,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u24 Z1154 24),(R (R Z5466 u22 22) u36 36),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 Z2246 44),Z6900,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4550,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1428 91),(R (R (R Z5757 u36 36) u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2429 u103 103),Z7089,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3294⟩,⟨⟨(R Z695 u16 16),Z5003,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1590 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,(R Z7492 u85 85),Z2642,Z2642⟩,Z3566⟩,⟨⟨Z916,Z5165,Z916,Z916⟩,⟨(R u101 Z1940 101),(R Z6766 u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7738 u34 34) u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4334 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5538 u56 56) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),(R Z6966 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3193⟩,⟨⟨(R u10 Z475 10),Z4612,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1498 u85 85),(R (R (R Z5785 u36 36) u56 56) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2463,(R (R Z7133 u34 34) u98 98),Z2463,Z2463⟩,Z3339⟩,⟨⟨(R u80 Z751 80),(R Z5063 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6548 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2688,Z7537,Z2688,Z2688⟩,Z3644⟩,⟨⟨Z935,(R (R (R Z5273 u36 36) u56 56) u120 120),Z935,Z935⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6801,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z7761 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4422,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1356 u74 74),(R (R (R Z5613 u36 36) u56 56) u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2361,Z7001,Z2361,Z2361⟩,Z3210⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4666,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1528,Z5852,Z1528,Z1528⟩,⟨(R u121 Z2529 121),Z7160,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3386⟩,⟨⟨(R u80 Z807 80),(R Z5093 u22 22),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1813 u103 103),Z6588,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2740 101),(R (R (R Z7595 u34 34) u85 85) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3732⟩,⟨⟨Z1005,(R Z5381 u36 36),Z1005,Z1005⟩,⟨Z2112,(R (R Z6842 u34 34) u98 98),Z2112,Z2112⟩,⟨Z2998,Z7790,Z2998,Z2998⟩,Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32238 ok32238)
