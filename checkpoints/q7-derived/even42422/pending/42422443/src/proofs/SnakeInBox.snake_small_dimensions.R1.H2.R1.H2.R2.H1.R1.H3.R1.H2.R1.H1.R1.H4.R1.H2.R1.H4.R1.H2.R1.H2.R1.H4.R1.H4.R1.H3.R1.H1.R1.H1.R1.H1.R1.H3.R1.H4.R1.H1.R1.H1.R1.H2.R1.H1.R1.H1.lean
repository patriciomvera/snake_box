import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 999887084515098656) (lf 57349)) (node (lf 7181131823) (lf 1116999922857476160) (lf 7181131823) (lf 7181131823)) (node (lf 8634058124478226382986) (lf 1008898686111252510) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007368015970476) (lf 16577495108) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 110511187435657) (lf 3342701) (lf 129755660517446) (lf 110511187435657)) (node (lf 516119) (lf 13422952476) (lf 516119) (lf 516119)) (node (lf 8120868889) (lf 1117015864165466152) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 1112518865097424988) (lf 16712114357) (lf 16712114357))) (node (node (lf 7895918115861830975622) (lf 16107307147) (lf 8781541995173441486908) (lf 7895918115861830975622)) (node (lf 68723839311901) (lf 123159664787542) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 131956429193268) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224653533) (lf 9395634188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999887088878043286) (lf 123158389915688) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1153027620096901280) (lf 1026913080728420380) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 66527500738601) (lf 1080990368768245846) (lf 66527500738601) (lf 66527500738601)) (node (lf 3252619) (lf 8707583863400931000346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138823) (lf 3227973) (lf 8191246169420499304480) (lf 1138823)) (node (lf 130304812884109) (lf 1026937276360065108) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449862223) (lf 1008911880250982430) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 16577790056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95117487743109) (lf 3539321) (lf 130856782774366) (lf 95117487743109)) (node (lf 9076653869361316282518) (lf 774711504548495400) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 7896044227642150830124) (lf 16846119067) (lf 16846119067)) (node (lf 2039929) (lf 108860778528776) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 878304192119652376) (lf 9445795923012080205892) (lf 1269787)) (node (lf 1135012671898730676) (lf 711652306021744664) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8634112179769926238370) (lf 9150620990736868098106) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023595583) (lf 999876089398820876) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 106113677910161) (lf 109964250415148) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 864786790262095900) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 1135043461646352504) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162383) (lf 990876586591256602) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122437) (lf 3211601) (lf 9445795903220870905888) (lf 1122437)) (node (lf 7449600047) (lf 16107962563) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1080989265498505246) (lf 14698586323) (lf 14698586323)) (node (lf 140753663525096) (lf 135805524607024) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10738606220) (lf 9328680988) (lf 1062957271447273520) (lf 10738606220)) (node (lf 12953526441) (lf 1144008873016803372) (lf 12953526441) (lf 12953526441)) (node (lf 1008927827197329612) (lf 1080981569856520236) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 8255266875) (lf 882780299124572168) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537319477275) (lf 107214866432028) (lf 1044956066809086032) (lf 33537319477275)) (node (lf 12953575599) (lf 7896044216647034552344) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 9298276011418640646208) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023841401) (lf 8781532961585907662860) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1368103) (lf 123158389964846) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1135009369000722460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960547) (lf 882782497342382092) (lf 7449960547) (lf 7449960547)) (node (lf 3490077) (lf 891797393983979546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3342687) (lf 127555966140476) (lf 13356032135)) (node (lf 417827) (lf 136355549110392) (lf 417827) (lf 417827)) (node (lf 1098999269653364932) (lf 900825489865179176) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1728691) (lf 108859637760070) (lf 1728691) (lf 1728691))) (node (node (lf 116560313385106) (lf 107214464483380) (lf 1062970465587003440) (lf 116560313385106)) (node (lf 1548349) (lf 963875883037933632) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 131954818531374) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889361469) (lf 693631313797922828) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52229017165847) (lf 864777999202385950) (lf 8781713149551467921500) (lf 52229017165847)) (node (lf 70922862469153) (lf 1135030261601239064) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608643239) (lf 1144040762612105318) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304224751841) (lf 8707854071681992327180) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 57728186064937) (lf 109964250529850) (lf 57728186064937) (lf 57728186064937)) (node (lf 876635) (lf 136354475212828) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 135800021450778) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326251) (lf 9445795899922336022554) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 1153009474127396896) (lf 155655)) (node (lf 1342130966965354530) (lf 117661167542358) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15906611405) (lf 1008900885134540830) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324271) (lf 1466448) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7379382255801213173892) (lf 3309935) (lf 14898937936) (lf 7379382255801213173892)) (node (lf 1515687) (lf 16107307036) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 1117024660258488360) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 630578719991365640) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214797321) (lf 136352529252472) (lf 8117459212916736180292) (lf 2214797321)) (node (lf 68723570745373) (lf 16107962512) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668572) (lf 9298276004821570879540) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104664527037) (lf 9395896332) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552459926) (lf 131952670171176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 810742494416699420) (lf 680003) (lf 680003)) (node (lf 128108608659657) (lf 1135032465456332900) (lf 128108608659657) (lf 128108608659657)) (node (lf 3547567) (lf 107762474844186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3211591) (lf 1044923081460154400) (lf 1204363)) (node (lf 129754989961356) (lf 1135023667417153620) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040714439) (lf 131954818400286) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 17181335680) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 140753058660456) (lf 7527046280383705464964)) (node (lf 3825639449) (lf 1026913083681701928) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846287716436) (lf 9371783753541599313964) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141303956185273) (lf 127552476479496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50031738740763) (lf 1035935126880305176) (lf 1044943972181082182) (lf 50031738740763)) (node (lf 1564735) (lf 7895918115857467949080) (lf 1564735) (lf 1564735)) (node (lf 64328745918533) (lf 9298276008120105762874) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358985951) (lf 1152998479011119116) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123705863905425) (lf 1035935128222482476) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412634141899923931268) (lf 131953072652316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835670185) (lf 16577003528) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293455) (lf 1071941381091885082) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1613957) (lf 3342673) (lf 655408) (lf 1613957)) (node (lf 15973466287) (lf 138553499082876) (lf 15973466287) (lf 15973466287)) (node (lf 8043744303020015894674) (lf 1135039058096914462) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 140746079264816) (lf 2056437) (lf 2056437))) (node (node (lf 1237139) (lf 107212585435160) (lf 990900775847247920) (lf 1237139)) (node (lf 16711622825) (lf 1026916382216585262) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232471756) (lf 1080989266438029356) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980598971) (lf 999873890375827464) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569883) (lf 13423370268) (lf 1044957166320730192) (lf 51131384569883)) (node (lf 12819325087) (lf 1008911879848329240) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004484) (lf 123159665246294) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 1729453183866994808) (lf 8191246158425383026700) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 11342766243) (lf 1116999921649516590) (lf 11342766243) (lf 11342766243)) (node (lf 110514274869385) (lf 125357748158492) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726115) (lf 891789700019830796) (lf 15906726115) (lf 15906726115)) (node (lf 3178785) (lf 999883785980477466) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188963496369373188) (lf 3457381) (lf 108864805060676) (lf 1188963496369373188)) (node (lf 1466531) (lf 139654084452478) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 123158725460008) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 120952453726259) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 105562780491840) (lf 1062971565098647600) (lf 1237015)) (node (lf 68723839311931) (lf 1135012668878323776) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 131956429144110) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 8707556834106585333772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4228112411) (lf 123158389833758) (lf 9445795942803289505896) (lf 4228112411)) (node (lf 96718788228421268019740704) (lf 1117024659184746520) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 1144050658216755320) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224555201) (lf 8781650055176219508748) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10920940896786848227336) (lf 131954483085370) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1794253) (lf 1117018059967332380) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 12013797408) (lf 139104127639781) (lf 139104127639781)) (node (lf 3309873) (lf 108862389141536) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 8560136014899087638560) (lf 548883)) (node (lf 7315267629) (lf 16107765827) (lf 7315267629) (lf 7315267629)) (node (lf 1695823) (lf 6862999530218191224862) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 14765416540) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7379454317793767399556) (lf 3473779) (lf 17180917840) (lf 7379454317793767399556)) (node (lf 1466535) (lf 774706006990356510) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 1008901985585709100) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 693629112627183624) (lf 991351) (lf 991351))) (node (node (lf 10805780631) (lf 139651064135806) (lf 999906875724660804) (lf 10805780631)) (node (lf 139101174472891) (lf 131956697333860) (lf 139101174472891) (lf 139101174472891)) (node (lf 140752589668512) (lf 1080980471284400186) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445872513900345131196) (lf 129751768203276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749209) (lf 1144021519011135528) (lf 35736342749209) (lf 35736342749209)) (node (lf 1728707) (lf 954857684640038940) (lf 1728707) (lf 1728707)) (node (lf 132506789404841) (lf 138554573062268) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227913) (lf 122056126218266) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3342663) (lf 8191345248612301635616) (lf 1597587)) (node (lf 7449485359) (lf 1035945575126450262) (lf 7449485359) (lf 7449485359)) (node (lf 22549241934) (lf 1080980469405351966) (lf 22549241934) (lf 22549241934)) (node (lf 9372022478413690945710) (lf 5369126960) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 148437157003270) (lf 3539325) (lf 882808885621522480) (lf 148437157003270)) (node (lf 8120705081) (lf 837764098355052588) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846287667228) (lf 131954818514988) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1121531563521933496) (lf 882780298319101960) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404369013426366930962) (lf 1144021517937393688) (lf 8707854103567829532742) (lf 10404369013426366930962)) (node (lf 8523358271) (lf 1080956279746527256) (lf 8523358271) (lf 8523358271)) (node (lf 13134604255219359170628) (lf 1008923977160769600) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 140204578824415) (lf 8560136003903971360780) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1008894837821472912) (lf 1116999921515298860) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687948871) (lf 123157382332444) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150634525732254580904) (lf 1112518859460280328) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490073) (lf 8117414153830718210074) (lf 3490073) (lf 3490073)))) (node (node (node (lf 188423) (lf 3244381) (lf 15838576688) (lf 188423)) (node (lf 35737416622121) (lf 131956697751652) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820741) (lf 8412490009113151242280) (lf 6241820741) (lf 6241820741)) (node (lf 2056439) (lf 891816085010481203) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 86871083409438) (lf 120952453726256) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 1135002773273673774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 8486313017503677579310) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846250171) (lf 8707854069482969071624) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 15033983004) (lf 1071984262045827152) (lf 51131384569869)) (node (lf 17114325151) (lf 1144024266716463128) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 138553499123836) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002353) (lf 990868890010124300) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11745419427) (lf 878307492533633076) (lf 11745419427) (lf 11745419427)) (node (lf 110514207752328) (lf 138551887888412) (lf 110514207752328) (lf 110514207752328)) (node (lf 1126030764565946594) (lf 1112510063635562508) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375401) (lf 1153006175592775706) (lf 3375401) (lf 3375401)))) (node (node (node (lf 84122371432583) (lf 3457383) (lf 127556503011396) (lf 84122371432583)) (node (lf 1387172460663054386) (lf 109961364504600) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1108007568553951430) (lf 1117002670025932840) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566549) (lf 129754385449040) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838725143) (lf 116561319952468) (lf 1071986461069115440) (lf 5838725143)) (node (lf 33539064438813) (lf 125357748519012) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579551) (lf 9298194936729743179822) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 720652909414711308) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357615255) (lf 1144021518340046878) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557171361) (lf 123155905757212) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394278) (lf 1117015867118256212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303419248833) (lf 9445804899425009385484) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 127555698237606) (lf 109964250579008) (lf 127555698237606) (lf 127555698237606)) (node (lf 1794255) (lf 1135033558256893980) (lf 1794255) (lf 1794255)) (node (lf 132507057823917) (lf 1112510064977739808) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424565) (lf 127554087092256) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 8117450185926272122912) (lf 1138821)) (node (lf 33538393350157) (lf 139651399639166) (lf 33538393350157) (lf 33538393350157)) (node (lf 663631) (lf 8486340030305348829214) (lf 663631) (lf 663631)) (node (lf 132507192090799) (lf 14899142750) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 147336437276676) (lf 3408249) (lf 130856648556636) (lf 147336437276676)) (node (lf 2023615) (lf 131951999713310) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 9297969755648862617644) (lf 14967070931) (lf 14967070931)) (node (lf 2040055) (lf 720650712538939400) (lf 2040055) (lf 2040055))) (node (node (lf 12416458905) (lf 878294296514854936) (lf 1153029265336959044) (lf 12416458905)) (node (lf 106115557138605) (lf 139654084034686) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772459235) (lf 131956429242426) (lf 15772459235) (lf 15772459235)) (node (lf 9445872510601273245884) (lf 882782497342357516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1297071879269629976) (lf 837764098019508268) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1459221260487139394) (lf 1116987273641295900) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789388489) (lf 9150621013826612281444) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244301) (lf 846761396367917082) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3260747) (lf 8707863089876363362336) (lf 872488965)) (node (lf 385063) (lf 1144031966183538774) (lf 385063) (lf 385063)) (node (lf 2752593) (lf 131956429013022) (lf 2752593) (lf 2752593)) (node (lf 141303419347177) (lf 120952453488688) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520417976457) (lf 3441023) (lf 107757508788272) (lf 88520417976457)) (node (lf 12953526453) (lf 1026915282704957484) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928845) (lf 1008922876306948140) (lf 123709890928845) (lf 123709890928845)) (node (lf 8389615723) (lf 999873890375565320) (lf 8389615723) (lf 8389615723))) (node (node (lf 981886983952621706) (lf 95666840125468) (lf 8781695123058330501190) (lf 981886983952621706)) (node (lf 4228243487) (lf 1008905282778464280) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681093) (lf 1135030264285593664) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445881521099733975230) (lf 8117450174931155845132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 878304193596047406) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 123157785034780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 76969236889612) (lf 7449976939) (lf 7449976939)) (node (lf 3293467) (lf 7305793443383040573466) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10134560903) (lf 3211615) (lf 108864268189756) (lf 10134560903)) (node (lf 1369129474381430828) (lf 131956831969382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134705007206597) (lf 1008901985317273640) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056419) (lf 1112516664463523908) (lf 2056419) (lf 2056419))) (node (node (lf 14295441541) (lf 94567664803884) (lf 130849266335792) (lf 14295441541)) (node (lf 1126004373065261234) (lf 131953878761530) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913288357382577569822) (lf 9150422825756193669166) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 70926889607277) (lf 693631311650439180) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10478164998020239958028) (lf 138547794247708) (lf 1153052355081388112) (lf 10478164998020239958028)) (node (lf 35738221944865) (lf 1026943870544150552) (lf 35738221944865) (lf 35738221944865)) (node (lf 108203214755541699262988326) (lf 1117018065336205412) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969537) (lf 1071933684510752780) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15503515783) (lf 131954483036212) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 123159664312348) (lf 745551) (lf 745551)) (node (lf 68726792429613) (lf 12013748250) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522857) (lf 8781641055673546145818) (lf 3522857) (lf 3522857)))) (node (node (node (lf 84122371432581) (lf 3195245) (lf 13288210502) (lf 84122371432581)) (node (lf 1098981675520925874) (lf 94567664025628) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798001593970114710) (lf 1080980470076440616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 140746078945331) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 15033565251) (lf 8560172059089269456956) (lf 10671546515)) (node (lf 35738221977629) (lf 138551888052348) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 1008908583192444980) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067049149) (lf 8117288045344570212364) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365609119) (lf 878307491728326696) (lf 122608365609119) (lf 122608365609119)) (node (lf 1153027620231151800) (lf 774711497837576220) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1144046260975550548) (lf 1908841) (lf 1908841)) (node (lf 9482770506746634698944) (lf 7231844337501482516506) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 3959808045) (lf 1026927930309902400) (lf 3959808045) (lf 3959808045)) (node (lf 1925315) (lf 1135043453861691420) (lf 1925315) (lf 1925315)) (node (lf 139104127590573) (lf 2023472) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359031) (lf 882793492458635296) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 1044923081459892256) (lf 155653)) (node (lf 1342104577880981538) (lf 1135014321366990912) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14832738501) (lf 1080956280149180446) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 13289021510) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 110512261177481) (lf 3162479) (lf 130855172161606) (lf 110512261177481)) (node (lf 93696104730989123072213014) (lf 15033565212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 189124053745748) (lf 1135030262674980904) (lf 189124053745748) (lf 189124053745748)) (node (lf 16980549861) (lf 1071984262045827123) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 16107307075) (lf 8560280145480326545468) (lf 1253401)) (node (lf 33538661785629) (lf 131955757809750) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212065) (lf 1117015864970772532) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224653501) (lf 103363488743436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627843104918) (lf 1026927928699289640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 131952669949980) (lf 1597507) (lf 1597507)) (node (lf 1621361843598295080) (lf 1117024663345496150) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3318163) (lf 8781370839695903424538) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3260741) (lf 8707755003485306273824) (lf 1204359)) (node (lf 12617883788) (lf 1035944475614822484) (lf 12617883788) (lf 12617883788)) (node (lf 778319) (lf 8412580075608140677150) (lf 778319) (lf 778319)) (node (lf 140203773452495) (lf 15839158380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552868493) (lf 3187075) (lf 140752387571806) (lf 112711552868493)) (node (lf 1515577) (lf 783718703803252776) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 8486340038001930223660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034793) (lf 9127460872) (lf 8658034793) (lf 8658034793))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 9445804930211334963268) (lf 32437673631771)) (node (lf 1135012671898730668) (lf 123155503087640) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1876069) (lf 1117024661466447930) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 1044912086343614476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954577) (lf 963864887586111532) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377247941) (lf 109962840096796) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 1144050660901109880) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211535) (lf 999883785980215322) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 12616958000) (lf 13221568645)) (node (lf 12752117926) (lf 136354475827320) (lf 12752117926) (lf 12752117926)) (node (lf 14295916691) (lf 1080990365010149406) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 135805658841136) (lf 958563) (lf 958563))) (node (node (lf 10738606216) (lf 86870747275294) (lf 1071964470836232240) (lf 10738606216)) (node (lf 12953526425) (lf 864786795630952494) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520916) (lf 131956429127724) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114833147) (lf 891787498379329544) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521691) (lf 105562444922908) (lf 1062970465587003472) (lf 51129505521691)) (node (lf 12953575583) (lf 1008908581313396760) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229124) (lf 123159531028564) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841345) (lf 9445615748240659480588) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 3154452519) (lf 1035935128356700206) (lf 3154452519) (lf 3154452519)) (node (lf 8486466154191170060422) (lf 123158187737116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255299691) (lf 882782500765073420) (lf 8255299691) (lf 8255299691)) (node (lf 3522845) (lf 8707755000186771390490) (lf 3522845) (lf 3522845)))) (node (node (node (lf 891803995751907463) (lf 3514795) (lf 129754989428796) (lf 891803995751907463)) (node (lf 417811) (lf 136355549569144) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 1008911880922071080) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 135802974240838) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954862087250788484) (lf 102264246198330) (lf 1071977664975962160) (lf 954862087250788484)) (node (lf 35738222026805) (lf 123158188392512) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862863) (lf 1144024268192858158) (lf 140202833862863) (lf 140202833862863)) (node (lf 68727329366109) (lf 8117261023746805940236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6375612447) (lf 878307491057238046) (lf 9445795936206219739228) (lf 6375612447)) (node (lf 96716463925156082222497824) (lf 8486529178191163850776) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407277777095) (lf 136355549610104) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751809) (lf 8781641047976964751372) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 57727649128457) (lf 963877535123947578) (lf 57727649128457) (lf 57727649128457)) (node (lf 1486246157188972610) (lf 138553498501148) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441399468076) (lf 1112510064575086618) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3178801) (lf 10737811488) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 7231970441589584003104) (lf 286727)) (node (lf 1417261) (lf 15034024131) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 9371720695450234617886) (lf 14832738445) (lf 14832738445)) (node (lf 69826438291503) (lf 974928) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 15570108496) (lf 7379454313395251101828)) (node (lf 1515671) (lf 136349106503708) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 1135039058768003112) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 8707493781512778776584) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825475609) (lf 138548129915004) (lf 8707755023276515573828) (lf 3825475609)) (node (lf 95509714830349899919622172) (lf 136354475409528) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709958095008) (lf 1080969476167958586) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664395965) (lf 120955675049996) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 131954482937896) (lf 1318945) (lf 1318945)) (node (lf 811075) (lf 837764092583575580) (lf 811075) (lf 811075)) (node (lf 128108608659625) (lf 131956832206950) (lf 128108608659625) (lf 128108608659625)) (node (lf 3383707) (lf 108861986488346) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3227975) (lf 1062937480238071840) (lf 1335435)) (node (lf 129754989961356) (lf 1144030866671910996) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040845519) (lf 1117002669354844190) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 107764152565808) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918828891648401546) (lf 3416479) (lf 130857722298476) (lf 918828891648401546)) (node (lf 8120639541) (lf 131952670801960) (lf 8120639541) (lf 8120639541)) (node (lf 1567303803656110108) (lf 1008911881190506540) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1153058410315284712) (lf 129751499767816) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10404224882845128286226) (lf 131954482806808) (lf 1062958370958999622) (lf 10404224882845128286226)) (node (lf 4362592315) (lf 1008893188150378520) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280644) (lf 123158725656640) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358887647) (lf 7231970430594467725324) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454617) (lf 131952939196460) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 1135002771930857500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063176) (lf 98415417884680) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326223) (lf 1153006175592513562) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3227993) (lf 14764703792) (lf 1105927)) (node (lf 130854635823270) (lf 139653010251902) (lf 130854635823270) (lf 130854635823270)) (node (lf 1744981) (lf 6862963506918730334248) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 140754065293360) (lf 2007267) (lf 2007267))) (node (node (lf 1269907) (lf 9664815132) (lf 999907975236206640) (lf 1269907)) (node (lf 16711622809) (lf 1035923581471342638) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1135039059036438572) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 1044909887320621064) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537319477261) (lf 116561319460892) (lf 1062971565098647632) (lf 33537319477261)) (node (lf 17114325179) (lf 9298023787849274884120) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 1144031966519083094) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1729453183866994752) (lf 8707754992490189996044) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 11745435815) (lf 1135014320159031342) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147913) (lf 126457259802652) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 1112497969007476748) (lf 16846266603) (lf 16846266603)) (node (lf 3211553) (lf 1044919782925271066) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188972292462395396) (lf 3539301) (lf 13153992772) (lf 1188972292462395396)) (node (lf 1466515) (lf 1135043458626453624) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 1026930677478359080) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 120954265763920) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080579607) (lf 107215269789760) (lf 1071978764487606320) (lf 2080579607)) (node (lf 33539064504365) (lf 1144019868133081152) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 8486529190285791756334) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672658288700) (lf 8781343810401557757964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6375596059) (lf 131954482855966) (lf 9445804952201567518828) (lf 6375596059)) (node (lf 106115691421857) (lf 1144046256949018648) (lf 106115691421857) (lf 106115691421857)) (node (lf 127008828350631) (lf 1144052857240010876) (lf 127008828350631) (lf 127008828350631)) (node (lf 141303956250849) (lf 9445732841830971326476) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 128104447402121) (lf 1116999922454822970) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925325) (lf 1144039658134208540) (lf 1925325) (lf 1925325)) (node (lf 139104127639725) (lf 10738393120) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326257) (lf 10738073632) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548899) (lf 3375425) (lf 8707709967489032486944) (lf 548899)) (node (lf 4094009357) (lf 16107765955) (lf 4094009357) (lf 4094009357)) (node (lf 5436465223) (lf 1008905283181117470) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 14764925020) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155211) (lf 3539315) (lf 122060555403356) (lf 1155211)) (node (lf 1466519) (lf 864777999537930270) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 1080959579623637036) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 693629114774667272) (lf 1040503) (lf 1040503))) (node (node (lf 10268893321) (lf 83572212072472) (lf 1044942872669454404) (lf 10268893321)) (node (lf 103916399665325) (lf 131956831551590) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589652128) (lf 1008923976758116410) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445872513900345000124) (lf 130851279847436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 35736342732825) (lf 783720902490964012) (lf 35736342732825) (lf 35736342732825)) (node (lf 1859779) (lf 123156845395996) (lf 1859779) (lf 1859779)) (node (lf 136904835915977) (lf 139654084690046) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326217) (lf 127553684439066) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3162443) (lf 8560280130087163756576) (lf 1597603)) (node (lf 3288719399) (lf 131955758227542) (lf 3288719399) (lf 3288719399)) (node (lf 22549241934) (lf 1008923974879068190) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107241) (lf 12013142064) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 148439304486918) (lf 3359103) (lf 990895278289027120) (lf 148439304486918)) (node (lf 3825541145) (lf 864785696119324716) (lf 3825541145) (lf 3825541145)) (node (lf 123709890978005) (lf 1135017068803883052) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315186360) (lf 891787497708060680) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10404369013426501148690) (lf 86870746972188) (lf 8781641079862801956934) (lf 10404369013426501148690)) (node (lf 4228341807) (lf 6862972505321892069400) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418583777348) (lf 9298122889031309770816) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 140203773386943) (lf 8781496932788888633356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008911880453079192) (lf 1135014320024813612) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027736550504854511682) (lf 1035926877187244060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150666052579047833768) (lf 9395658764) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162395) (lf 8560136011600552755226) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3277149) (lf 15972810800) (lf 319495)) (node (lf 35737416605737) (lf 1117018065000661092) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785989) (lf 1080958479843557416) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 1112497972765573188) (lf 2023651) (lf 2023651))) (node (node (lf 12147957907) (lf 107212988088350) (lf 122052099571760) (lf 12147957907)) (node (lf 105016045559963) (lf 864793392700719162) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 1008908582789791790) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 9445795890026731372552) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478020867438799962124) (lf 126456924258332) (lf 1153049056546455632) (lf 10478020867438799962124)) (node (lf 1581121) (lf 1008922874964770840) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 139653010751614) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002337) (lf 999876089399083020) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15503515811) (lf 109964250480692) (lf 15503515811) (lf 15503515811)) (node (lf 1044945627757707400) (lf 139651399532572) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 1112511163147206668) (lf 1941613) (lf 1941613)) (node (lf 3408169) (lf 8191345245313766752282) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110510650499207) (lf 3539303) (lf 129755526299716) (lf 110510650499207)) (node (lf 1387172460931489842) (lf 131951597060120) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1108007568553951382) (lf 1135017068535447592) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566517) (lf 135805524607056) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893331) (lf 117657408987222) (lf 1153051255569743920) (lf 10268893331)) (node (lf 68723570860077) (lf 126457260146790) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699514015) (lf 1117024660661141550) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304224768189) (lf 6936696424625011425292) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 105014166282395) (lf 878296496611885096) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197728417) (lf 1026907583170199580) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076843046387410583718) (lf 1080990368634028116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482770506747171700960) (lf 87971265249306) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 127554691580040) (lf 954870336271843392) (lf 127554691580040) (lf 127554691580040)) (node (lf 1925327) (lf 136355548954652) (lf 1925327) (lf 1925327)) (node (lf 139104396091597) (lf 417840) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473717) (lf 129753110380576) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8191237162221244547104) (lf 1204357)) (node (lf 59927477755949) (lf 139651400097918) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 9150422816960100646942) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 15570108467) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 147337511018500) (lf 3424633) (lf 140752253354076) (lf 147337511018500)) (node (lf 1368215) (lf 1116979578671136798) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 7084387488397454164012) (lf 16846151899) (lf 16846151899)) (node (lf 2089207) (lf 9127198728) (lf 2089207) (lf 2089207))) (node (node (lf 12416393353) (lf 878296495538143256) (lf 8707854102468317904964) (lf 12416393353)) (node (lf 139101174472885) (lf 1135043455203901560) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 1117015865373425722) (lf 15369789603) (lf 15369789603)) (node (lf 2089087) (lf 891789696731316236) (lf 2089087) (lf 2089087))) (node (node (lf 88521357598865) (lf 878304193461829676) (lf 88521357598865) (lf 88521357598865)) (node (lf 1459212463387459588) (lf 1135001672419213340) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789388457) (lf 1117024664285020260) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260685) (lf 882790193923751962) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 8781650066171335786528) (lf 4630585349)) (node (lf 516143) (lf 125359359549540) (lf 516143) (lf 516143)) (node (lf 5839167571) (lf 1117015863494377502) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990184) (lf 120954265763888) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87970662154376) (lf 3473791) (lf 990899676335603760) (lf 87970662154376)) (node (lf 12416622761) (lf 131952939237420) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 9150539918246993887276) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 1044909887320358920) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983751221386) (lf 107214061027356) (lf 8781713137456840015942) (lf 981886983751221386)) (node (lf 8523341871) (lf 8486313005409049673752) (lf 8523341871) (lf 8523341871)) (node (lf 134706081112293) (lf 1117024661869101120) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881518900173848766) (lf 8191237151226128269324) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 319523) (lf 878307492130979886) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 1026922976333217820) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742819) (lf 98415686320140) (lf 7315742819) (lf 7315742819)) (node (lf 3375389) (lf 882790194729222170) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3244383) (lf 12617121852) (lf 11208302727)) (node (lf 1369129474381414440) (lf 1117019164512288870) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832804037) (lf 900822191330246696) (lf 14832804037) (lf 14832804037)) (node (lf 2056403) (lf 1071964475467087940) (lf 2056403) (lf 2056403))) (node (node (lf 14295670937) (lf 107213927612460) (lf 140746078945328) (lf 14295670937)) (node (lf 9224227824150620029082) (lf 1116994971833925690) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862875) (lf 900825490267832366) (lf 140202833862875) (lf 140202833862875)) (node (lf 68727732019293) (lf 6936669403027247153164) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1302559) (lf 138551552344092) (lf 8560289170271767347292) (lf 1302559)) (node (lf 70922862567473) (lf 1035951069798907928) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214782563847118569510) (lf 1144039663100477540) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358904033) (lf 1152998479011381260) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486285992611741450374) (lf 1116999922052169780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 125359358771228) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 84670381686810) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162411) (lf 9445723842328297963546) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110510650499205) (lf 3244397) (lf 120959567364166) (lf 110510650499205)) (node (lf 466983) (lf 95667175669788) (lf 466983) (lf 466983)) (node (lf 8120885333) (lf 1008923975550156840) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 140746079264848) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 15033983120) (lf 8707746011679214305340) (lf 14429642899)) (node (lf 68723839311925) (lf 139651399680126) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 9150422829054728552500) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719085) (lf 8560009903114404757516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606218076311) (lf 109964250382376) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445602264933595545760) (lf 837761893560287260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500755045) (lf 1026943874704900182) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770504547611443392) (lf 8117288053041151606810) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 7181033517) (lf 1035935129564659776) (lf 7181033517) (lf 7181033517)) (node (lf 1925339) (lf 6346436652957855711262) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167116) (lf 12617932860) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408183) (lf 891800691847594016) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 1062937480237809696) (lf 286725)) (node (lf 1342130966160048162) (lf 1144021520621748288) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15906480325) (lf 9150341752166807830558) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 16577511494) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 110512261243017) (lf 3211631) (lf 140750776959046) (lf 110512261243017)) (node (lf 1515699) (lf 125353990062108) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 1080989266169593896) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 76974940848136) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214797335) (lf 16107724944) (lf 8781641074365243818044) (lf 2214797335)) (node (lf 68723570810925) (lf 125359359131748) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490593) (lf 1135030263480287284) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224522429) (lf 107761535320076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581619609754) (lf 1035935127954047016) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 565315) (lf 1116985074618007580) (lf 565315) (lf 565315)) (node (lf 132506789404901) (lf 131956697989220) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326211) (lf 10335158298) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3342661) (lf 8781541979780278698016) (lf 1335431)) (node (lf 15839232173) (lf 131955624009812) (lf 15839232173) (lf 15839232173)) (node (lf 909391) (lf 9150449838557864919070) (lf 909391) (lf 909391)) (node (lf 140203773452463) (lf 15972810803) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774698310208405636) (lf 3219847) (lf 129757942218856) (lf 774698310208405636)) (node (lf 4362543157) (lf 109962438246440) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1080966176693501996) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 120955406614536) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50029859676187) (lf 109964250251288) (lf 990900775847329862) (lf 50029859676187)) (node (lf 1135011022429913260) (lf 1116976278524887064) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 59930162520133) (lf 1135039059975962682) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711704186634616894) (lf 1062926485121531916) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454623) (lf 123156846174252) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167502018) (lf 123156979630108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803241) (lf 1144052859924365436) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244303) (lf 1044919782925008922) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3260753) (lf 13153894448) (lf 1155205)) (node (lf 130854635823270) (lf 138553498624124) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698602707) (lf 9298194927933650157598) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 140746078707760) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87970662154376) (lf 102263910064186) (lf 1153029265336860720) (lf 87970662154376)) (node (lf 16711688377) (lf 109962840899630) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520908) (lf 1135030262943416364) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980599019) (lf 9445624753240890982408) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025421) (lf 107215269134364) (lf 1071977664975962192) (lf 33537051025421)) (node (lf 17114341567) (lf 8412553050711841521688) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 131955624050772) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808577) (lf 891789697402585100) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6912548903) (lf 131953073414190) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489704943750) (lf 131954280759324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909419) (lf 1112496869495832588) (lf 909419) (lf 909419)) (node (lf 3440927) (lf 8781541976481743814682) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3375461) (lf 130854501072956) (lf 1122313)) (node (lf 1482931) (lf 138554572365948) (lf 1482931) (lf 1482931)) (node (lf 6376054855) (lf 1080969474959999016) (lf 6376054855) (lf 6376054855)) (node (lf 2007157) (lf 990900775847247923) (lf 2007157) (lf 2007157))) (node (node (lf 116560313335940) (lf 107214867136570) (lf 1153042459476590640) (lf 116560313335940)) (node (lf 35738222026797) (lf 131954281414720) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025097375) (lf 1080981569990737966) (lf 123710025097375) (lf 123710025097375)) (node (lf 68726792364093) (lf 8191048000041778364428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2080595991) (lf 109964250300446) (lf 9445804943405474496604) (lf 2080595991)) (node (lf 96718788228421268288241712) (lf 9150620972045170425880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777063) (lf 138554572865660) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224686305) (lf 9445723834631716569100) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10920940896786848227366) (lf 123157785698362) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1695949) (lf 139653010145308) (lf 1695949) (lf 1695949)) (node (lf 132507057873125) (lf 1112511164086730778) (lf 132507057873125) (lf 132507057873125)) (node (lf 3211569) (lf 103364830920736) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 7305757417884556427296) (lf 548871)) (node (lf 4094042157) (lf 125357748936804) (lf 4094042157) (lf 4094042157)) (node (lf 15906480269) (lf 1008901984646184990) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538450182222) (lf 2023504) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7379454317793297612932) (lf 3359091) (lf 15838576720) (lf 7379454317793297612932)) (node (lf 2023609) (lf 138548129792028) (lf 2023609) (lf 2023609)) (node (lf 6107586587) (lf 9372062974519473537064) (lf 6107586587) (lf 6107586587)) (node (lf 16443416757) (lf 8781280757807751200776) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410057) (lf 138551552508028) (lf 8781541999571487998020) (lf 3825410057)) (node (lf 106115557187765) (lf 138553498665084) (lf 106115557187765) (lf 106115557187765)) (node (lf 1153045214564941984) (lf 123158725607482) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104127525053) (lf 122055186694156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18144022470681) (lf 1116999921246863400) (lf 18144022470681) (lf 18144022470681)) (node (lf 1614019) (lf 864785690750451740) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 1117019166458445926) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178761) (lf 10335420442) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1071944679627030560) (lf 1597579)) (node (lf 1433647) (lf 123159664746582) (lf 1433647) (lf 1433647)) (node (lf 130856783569094) (lf 1135017067864358942) (lf 130856783569094) (lf 130856783569094)) (node (lf 9372026984762365821102) (lf 135802839924784) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 918828891447050372) (lf 3441021) (lf 140753327095916) (lf 918828891447050372)) (node (lf 4362543145) (lf 1116985076229275688) (lf 4362543145) (lf 4362543145)) (node (lf 1567320846287716380) (lf 1080969475228434476) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445854497302812360888) (lf 130851011411976) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404368998033204142098) (lf 1116999920173121560) (lf 1071965570347958342) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 9150296712871999160344) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418583777378) (lf 131954818678848) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304358887615) (lf 7305757406889440149516) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454609) (lf 131952938606636) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172895966150788) (lf 837768490630152220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579048063144) (lf 98415418146824) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375385) (lf 7231970438291049119770) (lf 3375385) (lf 3375385)))) (node (node (node (lf 73735) (lf 3178845) (lf 14898937904) (lf 73735)) (node (lf 26941189365801) (lf 139653010710654) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933445) (lf 7822194198753371848744) (lf 5704933445) (lf 5704933445)) (node (lf 2007251) (lf 882808893070671932) (lf 2007251) (lf 2007251))) (node (node (lf 1728659) (lf 9664225308) (lf 1062958370958917680) (lf 1728659)) (node (lf 1531963) (lf 131953073455150) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1144046258291195948) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114816731) (lf 1062924286098538504) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129505521677) (lf 117660831105052) (lf 1071978764487606352) (lf 51129505521677)) (node (lf 12819226783) (lf 123158725328920) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611204) (lf 16107962568) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1729453183732744256) (lf 8781541968785162420236) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 11342766215) (lf 1144021519413788718) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 16107765788) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943843) (lf 98415686582284) (lf 16040943843) (lf 16040943843)) (node (lf 3277089) (lf 1062934181703188506) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188972293469052934) (lf 3359079) (lf 120959433146436) (lf 1188972293469052934)) (node (lf 1482805) (lf 1144050657881211000) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1035937876733116456) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 122052099571763) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838675991) (lf 13422952587) (lf 1153043558988234800) (lf 5838675991)) (node (lf 33539064504349) (lf 117661167124566) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 1080990366083891246) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852565098911132447113276) (lf 9445426597056309575692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375596055) (lf 1116999920575774750) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744829) (lf 783713199668314140) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143297191) (lf 1008923978502946900) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956250817) (lf 8781713105571002810380) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 128105521160329) (lf 1135014320964337722) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679499) (lf 131956831207452) (lf 1679499) (lf 1679499)) (node (lf 139104396091621) (lf 16577200160) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375413) (lf 120957017227296) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 8781496943784004911136) (lf 9518817198302440767492)) (node (lf 7315365933) (lf 136352865214584) (lf 7315365933) (lf 7315365933)) (node (lf 6376005711) (lf 1008908581716049950) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 16577691740) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269899) (lf 3252619) (lf 127558113624156) (lf 1269899)) (node (lf 1564839) (lf 109961767157790) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 6862999537914772619308) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 8191047997842755108872) (lf 974951) (lf 974951))) (node (node (lf 88520954929289) (lf 107212584484888) (lf 1062957271447371844) (lf 88520954929289)) (node (lf 139100906021045) (lf 136355549151352) (lf 139100906021045) (lf 139100906021045)) (node (lf 6913040483) (lf 1026943872825851962) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513899808129212) (lf 140746884644876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1297054836638056472) (lf 878297596391964716) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1613893) (lf 1026915279751708700) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 1135043460572610680) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178765) (lf 129752707727386) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 8707854082677108604960) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 1117010368419266646) (lf 4228259887) (lf 4228259887)) (node (lf 22549241934) (lf 1026943870946803742) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363565) (lf 7986610224) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 148439304617990) (lf 3383707) (lf 1153024867290284080) (lf 148439304617990)) (node (lf 8120639529) (lf 109962706681900) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 1144024268058640428) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 74772159791112) (lf 2056315) (lf 2056315))) (node (node (lf 837756402512576650) (lf 107212987154460) (lf 8707863110767084290118) (lf 837756402512576650)) (node (lf 4228341791) (lf 6862999526919656341528) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132963) (lf 131956429291584) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881521099734106334) (lf 7305793435686459179020) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1008911880453079184) (lf 1144008872681259052) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027664488512300269574) (lf 1116991671687872540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052578913616040) (lf 12013633548) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195163) (lf 8707709964190497603610) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3342685) (lf 17180917808) (lf 581639)) (node (lf 11215908654132681343016) (lf 1135032463510175844) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832804051) (lf 9371720700947792756776) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 107764152664132) (lf 2023635) (lf 2023635))) (node (node (lf 14295441555) (lf 92368641548328) (lf 127550328799280) (lf 14295441555)) (node (lf 138001394393243) (lf 109963646206010) (lf 138001394393243) (lf 138001394393243)) (node (lf 12913288357382577635406) (lf 8412553062806469427246) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 9372081034554964132026) (lf 5903651734897633214476) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10478164982626875817996) (lf 16107724828) (lf 1071986461069115472) (lf 10478164982626875817996)) (node (lf 35738356162593) (lf 1008923974476415000) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 1035953272043389028) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002305) (lf 1044912086343876620) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745419399) (lf 123158390014004) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325832) (lf 1026937269984591900) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478821) (lf 1062947927746248716) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424553) (lf 8560280126788628873242) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92919001325703) (lf 3309929) (lf 130855037943876) (lf 92919001325703)) (node (lf 12685090997) (lf 86871082516508) (lf 12685090997) (lf 12685090997)) (node (lf 1108003719927611542) (lf 1144024267790204968) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564565) (lf 130853897093200) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 117660831580246) (lf 7305793462074738245692) (lf 10671562903)) (node (lf 68723570860061) (lf 16107765904) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 1144046258425413678) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067180253) (lf 7231844329804901122060) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606352326811) (lf 878297596123529256) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197695649) (lf 131951998779420) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266164902) (lf 1117024663211278420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770506747171700928) (lf 720660605996105754) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1044936279962468488) (lf 963877535526600768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695883) (lf 138554572242972) (lf 1695883) (lf 1695883)) (node (lf 139104396091565) (lf 1466416) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506485) (lf 130852622024736) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 891800692518862880) (lf 1335429)) (node (lf 59926672416781) (lf 123159530528852) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 900825489194090526) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 15570722920) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 147337511141389) (lf 3449251) (lf 127558247841886) (lf 147337511141389)) (node (lf 2023591) (lf 1134993977180651550) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 900822191598682156) (lf 14967070875) (lf 14967070875)) (node (lf 2023655) (lf 103363220307976) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349897) (lf 878297595049787416) (lf 8781641078763290329156) (lf 101715631349897)) (node (lf 139101174472877) (lf 1144050654458658936) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772475619) (lf 1135030263882940474) (lf 15772475619) (lf 15772475619)) (node (lf 70927023824991) (lf 76971183046668) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 106113677910169) (lf 864785695783780396) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221259480481796) (lf 1144008871808172060) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899593) (lf 1117024664419237990) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293453) (lf 891797393312710682) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 8707908125872637149216) (lf 4630618117)) (node (lf 909359) (lf 126458871177318) (lf 909359) (lf 909359)) (node (lf 6107603027) (lf 1135030262003892254) (lf 6107603027) (lf 6107603027)) (node (lf 140753663541484) (lf 135804450734128) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662154376) (lf 3309953) (lf 999906875724562480) (lf 87970662154376)) (node (lf 12416622745) (lf 1116987275252531244) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 9371900847131911159852) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523833435) (lf 1062924286098276360) (lf 8523833435) (lf 8523833435))) (node (node (lf 8043618172539877081226) (lf 107214463729692) (lf 9445795924111591833670) (lf 8043618172539877081226)) (node (lf 8523341855) (lf 9297969744653746339864) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132933) (lf 1135039060378615872) (lf 130307766132933) (lf 130307766132933)) (node (lf 9408965512754617893054) (lf 8560172032700990390284) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15235080355) (lf 109964250431534) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489772093634) (lf 131953878056988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255283307) (lf 76973800292364) (lf 8255283307) (lf 8255283307)) (node (lf 3391773) (lf 8117450182627737239578) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3277151) (lf 120958896275516) (lf 13355786375)) (node (lf 434227) (lf 1135033563021803622) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 1008908582387138600) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 1112519962998456388) (lf 1859795) (lf 1859795))) (node (node (lf 98966248243332) (lf 95667176431662) (lf 999920069864292400) (lf 98966248243332)) (node (lf 1126003273486450842) (lf 109964048859200) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025195679) (lf 1008911881324724270) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889492573) (lf 7231817308207136849932) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214846491) (lf 139651063988252) (lf 8707863122861712195676) (lf 2214846491)) (node (lf 70922862567457) (lf 131956428963864) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777123) (lf 131956832010342) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904001) (lf 8191345237617185357836) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1384489) (lf 1135014320561684532) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 126458870415388) (lf 745539) (lf 745539)) (node (lf 1639370194860933164) (lf 135800021188634) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3195179) (lf 8707863086577828479002) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001325701) (lf 3260781) (lf 122059079008326) (lf 92919001325701)) (node (lf 466967) (lf 102264245534748) (lf 466967) (lf 466967)) (node (lf 5839167513) (lf 1035951070872649768) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 140754065293392) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 125357412974692) (lf 8781532987974186729532) (lf 10671546503)) (node (lf 35738221912093) (lf 123159530569812) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918370892693662) (lf 1144024268595511348) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719069) (lf 8707583855704349605900) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122608365592731) (lf 954870334661230632) (lf 122608365592731) (lf 122608365592731)) (node (lf 1153027620231151776) (lf 109962437394460) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 57731273498665) (lf 131956429471830) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482761497348356702400) (lf 8191075029336124031002) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 7181131821) (lf 131954281373760) (lf 7181131821) (lf 7181131821)) (node (lf 1794187) (lf 6862945487022662680606) (lf 1794187) (lf 1794187)) (node (lf 9298240007368016167084) (lf 13153894451) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424567) (lf 87966299324448) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 1071944679626768416) (lf 548869)) (node (lf 1342130966965370924) (lf 116561655914580) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13758931085) (lf 7822194193255813709854) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 655411) (lf 1957999) (lf 1957999))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 14764703824) (lf 6198790635083801870468)) (node (lf 1564857) (lf 126453501706268) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 1080990365681238056) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 630578717843881992) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910025) (lf 136349106659448) (lf 891820483728162884) (lf 1677910025)) (node (lf 68723570810909) (lf 126458870759526) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474209) (lf 9150620987438333214772) (lf 141302345474209) (lf 141302345474209)) (node (lf 139104664527069) (lf 108861046964236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581619609750) (lf 131952670761000) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 581699) (lf 783720896249823260) (lf 581699) (lf 581699)) (node (lf 136904835916005) (lf 1117018066946818148) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 103364428267546) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3162439) (lf 990879885126402080) (lf 1597575)) (node (lf 15839109260) (lf 1117009268907638868) (lf 15839109260) (lf 15839109260)) (node (lf 14966972615) (lf 123158725378078) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 15973376110) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 918813498284261508) (lf 3375485) (lf 130857453863016) (lf 918813498284261508)) (node (lf 3825639465) (lf 123156577779752) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 9297996777246626889772) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 122054918258696) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 50031738724379) (lf 123158389784600) (lf 999907975236288582) (lf 50031738724379)) (node (lf 1135012671898681516) (lf 7822131139562495524888) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 59930430971973) (lf 1144046259230720058) (lf 59930430971973) (lf 59930430971973)) (node (lf 115457101795695841518534718) (lf 1071933684510490636) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 106113677861009) (lf 123158389948460) (lf 106113677861009) (lf 106113677861009)) (node (lf 7822338331541218279556) (lf 1026916379263352860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789159081) (lf 12013600776) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260687) (lf 1062934181702926362) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13288128560) (lf 13221601413)) (node (lf 15973343398) (lf 138553498501187) (lf 15973343398) (lf 15973343398)) (node (lf 14430134419) (lf 1117024659587399710) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 140749501890608) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 83572548526104) (lf 108857020432432) (lf 1204243)) (node (lf 12416524441) (lf 123156980432942) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616763703500) (lf 1144037462198173740) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16980599003) (lf 990866690986868744) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 13422911516) (lf 1153042459476590672) (lf 51129237069837)) (node (lf 12819325103) (lf 9150422813661565763608) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040516) (lf 1144030867007455316) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70926889590849) (lf 8117459182130410602508) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6912598055) (lf 131954482987054) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147973) (lf 15034023964) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 891789696731340812) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 990876586591518746) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098481635332) (lf 3391845) (lf 140750105870396) (lf 9740061028098481635332)) (node (lf 1532083) (lf 138554572824700) (lf 1532083) (lf 1532083)) (node (lf 47834326425623) (lf 963880282695057448) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389599349) (lf 990900777659367494) (lf 8389599349) (lf 8389599349))) (node (node (lf 116560313385092) (lf 105562781081664) (lf 1044957166320730160) (lf 116560313385092)) (node (lf 35738222026781) (lf 1116998270368809024) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 1035951071275302958) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 8559982881516640485388) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882915351) (lf 123155906650142) (lf 8781713150650979549278) (lf 52228882915351)) (node (lf 96718788228421268288241696) (lf 9298194924635115274264) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608413863) (lf 139654084493438) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224686273) (lf 8560289126291302236172) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10920940896786378440712) (lf 123158390063162) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679555) (lf 1035953265466703900) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 10737836064) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244337) (lf 107762877497376) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3178813) (lf 8117414157129253093408) (lf 286739)) (node (lf 3288702989) (lf 126457260564582) (lf 3288702989) (lf 3288702989)) (node (lf 1062970472097415308) (lf 1080959578684112926) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503516619794991923246) (lf 14764703795) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7379454317793767399558) (lf 3391859) (lf 15972810832) (lf 7379454317793767399558)) (node (lf 1564851) (lf 139647641436188) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 900815594528817196) (lf 8255135771) (lf 8255135771)) (node (lf 9298276040562678857908) (lf 84671522357256) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10330428900450345598984) (lf 139647641542782) (lf 990899676335702084) (lf 10330428900450345598984)) (node (lf 106115557187757) (lf 139653010292862) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564941984) (lf 1144024268998164538) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131228) (lf 127552744914956) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 35736342749213) (lf 1135014319756378152) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630403) (lf 109962705862684) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 136355549806712) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211529) (lf 120956614574106) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1153009474127659040) (lf 1335443)) (node (lf 401455) (lf 123159665205334) (lf 401455) (lf 401455)) (node (lf 22549241934) (lf 1144024267119116318) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762097385646) (lf 135802974158896) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5301985311) (lf 3473789) (lf 140753461313646) (lf 5301985311)) (node (lf 4362543129) (lf 783720902826508332) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 963880282963492908) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284664) (lf 140746616209416) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426501156891) (lf 1135014318682636312) (lf 1153030364848586822) (lf 10404369013426501156891)) (node (lf 4362592287) (lf 1008898685708599320) (lf 4362592287) (lf 4362592287)) (node (lf 13134568226422340206660) (lf 1144024269400817728) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 141304358756543) (lf 8117414146134136815628) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 864779649745617040) (lf 131954482970668) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 864790088797028380) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 135798813491208) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424537) (lf 7305757414586021543962) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3195229) (lf 15570108464) (lf 4764803079)) (node (lf 35737416622125) (lf 1035953271707844708) (lf 35737416622125) (lf 35737416622125)) (node (lf 51132995625029) (lf 1008900885805629480) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007219) (lf 1112496872717058108) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 13087408156) (lf 1071965570347876400) (lf 10403111059)) (node (lf 4094124059) (lf 1116988374764159022) (lf 4094124059) (lf 4094124059)) (node (lf 52232909938719) (lf 1008905284254859310) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114816699) (lf 1152996279988125704) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384602653) (lf 15033524252) (lf 1153043558988234832) (lf 51131384602653)) (node (lf 17114325167) (lf 1135017067461705752) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 136354475868280) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 9445624755439914237964) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15503532199) (lf 878304193998700596) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325892) (lf 136352864600092) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846282987) (lf 135799081926668) (lf 16846282987) (lf 16846282987)) (node (lf 3326241) (lf 1071941381092147226) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1188972293469052932) (lf 3408231) (lf 122058944790596) (lf 1188972293469052932)) (node (lf 11363716799950966136882) (lf 1144052856904466556) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976533143) (lf 131954818482216) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 122053777408080) (lf 8389566565) (lf 8389566565))) (node (node (lf 2080563207) (lf 13423370384) (lf 1071984262045827120) (lf 2080563207)) (node (lf 68723570860085) (lf 15034024080) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579599) (lf 9150620984139798331438) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224768237) (lf 87970325725196) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86441664369572614550798358) (lf 1135014319085289502) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197744801) (lf 954849988058529820) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394310) (lf 1080981572540874836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956119745) (lf 9445795892225754628108) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 101166412513416) (lf 1144021520219095098) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695939) (lf 1117019159478976540) (lf 1695939) (lf 1695939)) (node (lf 132507057823949) (lf 891811143248035872) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391797) (lf 122056528871456) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 882793493264105504) (lf 1106053)) (node (lf 7315234829) (lf 138551888470140) (lf 7315234829) (lf 7315234829)) (node (lf 7449747535) (lf 8412553054010376405022) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 14898937907) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1155085) (lf 3375481) (lf 129757136912476) (lf 1155085)) (node (lf 1564823) (lf 123155906691102) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 7084360466799689891884) (lf 14832853147) (lf 14832853147)) (node (lf 974935) (lf 720650710391455752) (lf 974935) (lf 974935))) (node (node (lf 10805780617) (lf 711652313336627224) (lf 1071964470836330564) (lf 10805780617)) (node (lf 139100906021037) (lf 138554572406908) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504023779) (lf 1035951072080609338) (lf 15504023779) (lf 15504023779)) (node (lf 9335178535360133824700) (lf 846753699786522636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297071879269629980) (lf 878300894926897196) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 55531042021381) (lf 131952938418204) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803301) (lf 1080990369707769956) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195149) (lf 130852219371546) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3244363) (lf 8781641058972081029152) (lf 1089541)) (node (lf 7449485359) (lf 1135024766928781398) (lf 7449485359) (lf 7449485359)) (node (lf 22549241934) (lf 1035951070201561118) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363561) (lf 16576544816) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 148439304618014) (lf 3408255) (lf 891820483057057840) (lf 148439304618014)) (node (lf 8120639513) (lf 123156846215212) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 7896161321232462676012) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523849851) (lf 990866690986606600) (lf 8523849851) (lf 8523849851))) (node (node (lf 981871590588432522) (lf 107213658325020) (lf 8781650087062056714310) (lf 981871590588432522)) (node (lf 8523341883) (lf 7896017195049270280216) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425541) (lf 1117015865776078912) (lf 128108474425541) (lf 128108474425541)) (node (lf 9445881521099734106302) (lf 882782498147827724) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008911880453030032) (lf 1144021519279570988) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12027736546106338197510) (lf 864793387331960860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 9396215820) (lf 1925227) (lf 1925227)) (node (lf 3277083) (lf 8781496940485470027802) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764917767) (lf 3162463) (lf 107764756545596) (lf 4764917767)) (node (lf 1369121227842879528) (lf 1144039662764933220) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14295916741) (lf 6862972514117985091624) (lf 14295916741) (lf 14295916741)) (node (lf 2023603) (lf 1044942877702815812) (lf 2023603) (lf 2023603))) (node (node (lf 12147957893) (lf 107213659177000) (lf 129749620490288) (lf 12147957893)) (node (lf 855787295844221082) (lf 123157785739322) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913148743045081579550) (lf 8486340039101441851438) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 2072701) (lf 84671790792716) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958042) (lf 136352529055772) (lf 1153051255569743952) (lf 10478164998020239958042)) (node (lf 70922862583857) (lf 1080981568514342936) (lf 70922862583857) (lf 70922862583857)) (node (lf 108203214782563847118798886) (lf 131956697792612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969569) (lf 1062926485121794060) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15503581351) (lf 1035935128759353396) (lf 15503581351) (lf 15503581351)) (node (lf 127556839309448) (lf 131955623100444) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792478765) (lf 1112519959240359948) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457321) (lf 8707854079378573721626) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187370119) (lf 3178861) (lf 140750642741316) (lf 110511187370119)) (node (lf 16443220149) (lf 92368640737308) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553853078) (lf 1008922876038512680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564533) (lf 135805658841168) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429659287) (lf 15033565323) (lf 8117450201319434911804) (lf 14429659287)) (node (lf 35738221977645) (lf 136352864796792) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 7084387492795500675124) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139105067180221) (lf 720652911562194956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606352326807) (lf 878304193193394216) (lf 122606352326807) (lf 122606352326807)) (node (lf 869299194305118368) (lf 1116979577059786780) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870067985174806694) (lf 1135039061720793172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171569856) (lf 6936696432321592819738) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 127555698237576) (lf 123158390112320) (lf 127555698237576) (lf 127555698237576)) (node (lf 1794243) (lf 139654083887132) (lf 1794243) (lf 1794243)) (node (lf 132507057627309) (lf 974896) (lf 132507057627309) (lf 132507057627309)) (node (lf 3522869) (lf 140748226822176) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 8117459193125526880288) (lf 1597573)) (node (lf 59927477723149) (lf 123159530987604) (lf 59927477723149) (lf 59927477723149)) (node (lf 647239) (lf 7822284265248361283614) (lf 647239) (lf 647239)) (node (lf 140203907735759) (lf 15570231400) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1206988891270258692) (lf 3473785) (lf 129757271130206) (lf 1206988891270258692)) (node (lf 2023575) (lf 1144001176435408926) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 7822257251347178405932) (lf 14698569883) (lf 14698569883)) (node (lf 2023639) (lf 107761266884616) (lf 2023639) (lf 2023639))) (node (node (lf 828750302635278472) (lf 837753102903230488) (lf 8781650085962545086532) (lf 828750302635278472)) (node (lf 139100905971885) (lf 1144052853481914492) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 1080990366889197626) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 990868890009862156) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863954585) (lf 878307491996762156) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940565910645915652) (lf 837765192095219740) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899561) (lf 1135039062928752742) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326221) (lf 84667764441114) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 8781713116566119088160) (lf 9463472261)) (node (lf 7449468967) (lf 16107962435) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 1144037461258649630) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541480) (lf 135804584968240) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731932296) (lf 9664815171) (lf 1044942872669356080) (lf 9731932296)) (node (lf 16711622837) (lf 1135001673762045996) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344076) (lf 1008923975818592300) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 1071931485487235080) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 102263909990428) (lf 999920069864292432) (lf 18143888236557)) (node (lf 12953575611) (lf 900822190256504856) (lf 12953575611) (lf 12953575611)) (node (lf 134705812644037) (lf 1144046259633373248) (lf 134705812644037) (lf 134705812644037)) (node (lf 2105473) (lf 8707745985290935238668) (lf 2105473) (lf 2105473))) (node (node (lf 124256760676515) (lf 963877534318641198) (lf 124256760676515) (lf 124256760676515)) (node (lf 7896134315035445444742) (lf 1116994970222805020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893035) (lf 135799081664524) (lf 893035) (lf 893035)) (node (lf 3440925) (lf 9445615755937240875034) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 122058407919676) (lf 13355901063)) (node (lf 483379) (lf 1144040762276560998) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 8486340035802906968104) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 108857020432435) (lf 1859763) (lf 1859763))) (node (node (lf 116558434287748) (lf 107214061830190) (lf 1044956066809086000) (lf 116558434287748)) (node (lf 1126004372998078618) (lf 954868683783176256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 1080969475362652206) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 7305604284502109274124) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52229017165851) (lf 878294296917508126) (lf 8781650099156684619868) (lf 52229017165851)) (node (lf 70922862534705) (lf 1117015863091724312) (lf 70922862534705) (lf 70922862534705)) (node (lf 128108608643271) (lf 1117019164847833190) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358772929) (lf 8560280119092047478796) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 26940786663433) (lf 878307492936286266) (lf 26940786663433) (lf 26940786663433)) (node (lf 876611) (lf 16107962396) (lf 876611) (lf 876611)) (node (lf 1639378441399517228) (lf 846761400327438362) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3309867) (lf 8707908122574102265882) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92919001391241) (lf 3309933) (lf 127556637229126) (lf 92919001391241)) (node (lf 516135) (lf 105562780467228) (lf 516135) (lf 516135)) (node (lf 8120885273) (lf 131956429094952) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 1112516666074136668) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 126456924602470) (lf 8117459208518689669180) (lf 14429708439)) (node (lf 68723839311917) (lf 131955623592020) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 1035951071677956148) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719037) (lf 8781370831999322030092) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 855771900802187414) (lf 963877533915988008) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1153027620231119008) (lf 123156576927772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500754985) (lf 1117015867252473942) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162371) (lf 8560009910810986151962) (lf 3162371) (lf 3162371))) (node (node (lf 7181033507) (lf 131954483134528) (lf 7181033507) (lf 7181033507)) (node (lf 1925259) (lf 900812295054360606) (lf 1925259) (lf 1925259)) (node (lf 8855504637150434525356) (lf 13154803780) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3473719) (lf 990879885126139936) (lf 3473719) (lf 3473719)))))))
set_option maxRecDepth 524288 in
private def p38573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c3fbc18b0126497a3efc09502c605747d147af83160254049921b03021404060802b0e86243a094c69905921ab2092c48b02d604b2057c29706fd00ae3d78913249e490c1fa83fd012a3eac461816b21da13ec3fb80931e520fb4262802b0246051409288c5216a1c3487982170b7e026c3ce879f10be20443ef883d040e02bc1f1402b9c961ebc1fe924307ea02547d588c302d643b427b83ed1226130421f8e4709f6131436186850cc61b5c92787f701263ca41ff802d005624fc04c82cf0f3a42d442f870d10fe43cc10b85bf0bc204a429182470c4a1482489c7af012a3eac0498f2921ca051c4a748c38f5e498245fd24501351ebe45f8e49012a3eac0498f291c8a006401487af21ca244c499813f2012068c0d481ad01be116c4618917218a2582499c0951f561ebc8728913117e024c06081a31265244e0ae816b2012140c87647af917e02547d580931e52051c49c818b034606a40d68913128624cc07582af065e0da440b889d017e1ebc032810e9273024c06088bf919624e44689243117e392404a8fab01263ca47228019005204fc0a3900921ca067c0d280df08b6231c47390c58896436c86282af083200f4928839b0f46207e452881ea31f21ec1ce4939812a3eac0b590ed02ba40240498f292482140c87281471195230638684c48253230449c893f015e08040fc812907c6463c04e5261a486259a92fc0c111a149761a1837f051605fa921d2432481496e3d98794a4b30e14926c03d249a02628e5c5a92395495e07f9254a48349044655255887e11d2920c0951f56024c79483fd07da05140a39241216a439438691e30982493c87990c50896085c929c385013649361cd92458f3e20444125243812a3eac0498f29003200a49229243028a04fc0a390b520124394386819b01ba43cc18f82171349490e0ad8e491c8a492c0c581a10336244c4a182af249a22943d1924324a302cc05b805300a21532927c0931e520ff41f6803d23c64312926c0951f56024c79483fd07da1e5c3da8099000600f409690c50912478c872524b81260302924c34d04860a6c0bf5247905622543d25245929e490604a8fab01263ca41fe83ed2481490e20c90daa48313140a390e4a47f215c451883ea47b107c02a809d2477462405948199032206c458523991a2064446347f1913a1fc291bc8b5100948d60e58243050e07c2919c34d0485487e465921f11a148c62c8922ca45f239c4838745121d48b60e78572a45714d433152298d32167c35651f38d3247ca8e8c25f066a048c34882b701d64742913c34306fd48961a7862aa4171a0c9055223858248661a28378a327079414191930fa147460b7828323a21f123fbc34b24311e263c487f684df097413752218d361b0c39a521f831e239a90ec8b5112d2996532874713f91f5e44587d6a43702542738180a433025490bc2670d9e0b7a90ac0930445484e2fa87149137227444d52118b321902907c621048d47f604a826723f948362fa8710a41717b4388520981263f941098eee830b1fbc44c418183020a5c0c252078f2e22943e54f7d859e3df2902c6870e25480e3c48818a4033f547af813f206547fe28b8542a3fb0cfc16b4871911621c28fdc6990cfa47e414486ac911b1a6434082bf0d591e2e3c5888d0c8947e628b8572a3ef20543f7c8ab0fdd47d636787388ff31e2c3fc82828fab205c44e87d490db22d443651f38cf61ab23d8c10105411e1e3c387b0a2f7099c8bd51f184ce1a6c3678662a3df099413c517b8d9e45ea8f6d051042e3c028f5c5bf0bbd09263618736848f091c14a82488e33125c09b47158e32192438a51e98d3e03dc21f8472a3cf1a6433e91c6a3cb099c16b4b558d32479238bc6850e2d153619683690506464c40945478d322d521c0c5470c9615321bec381050e0df28c7d18f10654796164867f0d6134ee69d8da10e86368a8f1c45b0981478602380a6a3bf1a242a151d58ebe0d1439c4875812647523c1c78310e947768dc91bb10f721ec410c8951041476e16081f523b30a541bc51d78816475602280a6a3a70b143595177808e45da8e8c89d0ff90f061c783c0a39f1a648e551cd8126011c20380a8a3970b2435951c98d3e185c200844509d21b3423982970e7107de324865b08c103ce163826b01e645f20f9c1f3051207da8e3c2c90d612d4e5a98b5ea38b0b2c3594b5585961ac25a9cb5508f62d4a8e1c1d70a2e15c28e0c67d0d5546fe12b91bd8f2e22943f247db91461f6a8ddc3850a4e00ec1ce478181361e643c08821073946e629385dca36f1e6c8dac88710a546ce3c187dea363045c06e51af8932198a3eec8a50fb946b602a91ab846e02d28d4c0b5230346043ee51a7893a10028d2c1c903e1468e027806aa34317141188204a33f19ec357519d858e07c28cdc2c306fd4666455888e904f228c41351978b7e17728cac2830fda464e45a87f8a3231f6c8c7c8a30f29463602a80b4a2ff0d44361917ea3170f6c10251898f2a461e45187a0a30b045415047b391461eca8c1c7b5230322943d1428190fe217c3ce427d84fa0a041b3517f8d36139c3a98738a2fb1a740e782a0a2f70d2c16f517986961b3c16d5177880e0ea28bac2c3034e047a8b9c69b0c4a36760eb8576991336742be8c88a2e3073c2b8516f81ee11ca8b6c5150aad) (ReplayFast.packedGroup 6 0x4bbe1c88400a4fb025493e517984ce45e2429c853110e208a772d2ef1eba052477252ef828a05447e952ed8d9a1ce2975c6e50bbd46f68de825aa5d346f412c52e78082021a96ec34325ba061a559c35915650b6e133834905b53dee3cb88a50f1e3be608480689dab3b540a58141029e3b8a76acef902a2052476a4ef99df205147bd52e592e6267c1288994a5c719642e785730c614b8613382daa5bf0b3c65252dd85160dda96dc663256a0e4c20044758d3e0e4423a528f883e4a3a3f5c8110fd54b6621f8662a5af148c2c1488f911e191296ac04501960392969c2cf1fa14b463b88b968f8f218c3e352cf800a0822966c38d079a47d2965c03d0a4e1e02964c3d908a24b1e21c84ab258b213c420487990f22294420406f807a392a036c06f000201b2961c45109554b060a892bf88a249628ebc09323ad463e8dc8527231d4af622c845325694aee1c680490759495e34f9256a573072c12242d984ce0b627ccc4911f311f3e40887cea56f4ad420052558d3e495295ac5cf0b9a198a0cbc359032d1fa642f87e925314ace9449078956708a455952b1a55e44b42109126a55f105c20a9136a55b08442ef52ab88a212ba954c03108014a9e08180dea4cb141493252a58e6613ea951c22f155d4a86395862ca53f140c8f1c40323c54a7636482d8a5370e4c3315297914a4a5a94cc22f04b14a5e43c85dea52b116c06f528387b64a0a949c11701114a461148abaa51f106483c528d843608647a5479f90221e7a945c14501394a2620a907c8f9b221c3e6484f914a213a943c14909594a1634f8474a5070b3c103528189221cac28084faa4ff02540658718a4fb032c24e8136a4f7027493cc79f1022212421c52778072026a93ad21b108d49ce4208438a4e30f6c927526f8d3e1a6c27f526d8d3e1a6c27a526b8a4e42aa934c2910cbe15c2933c03900d51ede44387b6a4cb1cac27d526380860232930c6f30dfe198a92fc05d07920f0292ec2430c6149461f583e50c6e158c313524fa472026a924c6e5043e05442ef82810139490e1b78375054149061358269006948e614085dea45f158c1e383c0a43f1b5c2ef521d859e2ac290dc85f0fd147f6014801b081a02b28fbc1ed023602328fac0490806116c1d351cb838a45b243fc85f10fd13f620380ac89f313f41f884f8a33f187c30b8400a1e703ec23950ed8d360d2c8fa47398d361ce2872c3170d921c4213cc267062609e216bc09504ce0b5a86dc117017d29965328a60a18b02cc859c0690f431e84451878ca0130a2c14381889f33140c2624f1781361e5c452878f00d1392e20c88e29c8f1e7c2df8811107b20f41f14959870a00f4218839b1273207c420490b882a23ce01e88e38136230e21888b58f3e204442442d786920b5a3d7c3fd07da024c3d788b5035a131446188e311e6242c0a481471e2d242e78f8145216523ce04a809311e5238e3d788b5035a253a461c7af116a06b4461894e8d5f1a6435748c391861ebc45a81ad034202544b3895913c9230e3d788b5034e24e245ac7af121623dc0d581a51186238c4684805900a22d43dd815691c7232c04a893911c625660918f8492730064014830d01b9244e34c91ca8f2322543c846b38d320b142d186b2921f1a6435948f39f323b640a88fa091cf088c46c48c3a3fa238c04a81a51196234417a81231f311f7e12181d70c4d1ebe7f1802b8fbe239c015818b0f5e23cc489802b03161d5446388c28f5f244c3d783fd07da243c4ac491391ce1ebc48587df11ce00ac0c5876911e7244c46847df91ce00ac3d7818b003200a43ef88f31272242c47b850109760df418d80e491cf062c92548c787fa0fd427d8e4709e922ce90e88b2918b1e8c3fbc8a510f100ae0c587f70316024c06087af1216402446280950316060427089431c9643140158761120e239c46350c58e7e48bc85ac699233d402672588c50316025407a817f0f5e242c14c8181201200ac28089391195402639f8e49245d3eae04a92489f4747dc1374e4b8316392c90d88c49c97062c3fbc0930fed23160c5809311893926165919e9c8f02541a180ff02fd04a62d2812892c30d143ae837e9187062c04a818111851ebe049818b01821ebc36b83fd07da232c487c4c512711fde06088f68f5f062c04987af12c20ff4723818b0fee0dfc1a2829900561b5c1f6809311e624e4263845d01821abc4838741121d23ce0c580930182232a3fbce4700560b14161818b0fee1f7c04980c1120e231c3a0890f09be239e23f88f28fef239c3fb4e478f5e062c0498e4712c124e604a809312723b640a68fa09c8f1dc40c5809301822402168c25f02460b42722c25f05a1239e3d7818b012a024c0c084e11c8a030447988e706861dbc0bf890701ea11fc4634e4583161ebc049891312c303044734943812a24fe145828702fd244e04a925c8f5f062c04987af00561d0c489921b0182243a489c9130fed02ee03f80ba8f5f1cfc48987af0316024c06087f7243624fc4638193119524fe48786b70d2602540c581810996024c07a817f06520d24471872504be0ba446588b71156201c1688939827e050c78f49339026245e45a88b292270d4c0c5809302b62316060921e8f5f062c04987af118a1404060802b24721d0c3a38901121e241c34d91c50b4623b2462c7af1187)) (q (ReplayFast.packedGroup 6 0x1e8c979809ca7bb1e5404f53db8efa1dec361873ca7b30d2c367873ca45714ec91553d78a2e15c29eac52d106f21a441b53d38e9e1c4a9e8c42526994f3e43887fca79b10fc23953cb817202a29c7c425271d4db62e386330bfd4cee0f1806b26760e6a8c2d36d1099047608e9184a793121c25553c78f3e02629e2c4d710ba20b29e1c4050a82180c34283aca7831a1438953bf808e089427e53bd844a02929ddc00b016149463959250a773011407253b787920174044538d8c6e2274395938ca76b1cac27a53b3a30e02ca9d8c4850982112c1cd53af8dae17829d6c22501594eae36e85e2a753008c04453a78ac60ef29d2c0b910e9469e21591a6a7470e9c9d0c6890a894e7e02e8034a73b1b742ef539b845e4d4c3d180b4a6a71f742df822f26a620ca9ccc0df272f1a2c9cac2bd23dd46a611791a926794e4e3ff88768fc31f841025391a63e021a3f0c7e11079478620391e0a71f01348d5538d87f6189a9c5c14701394e2628481b0a70f220c437538590360f1c00b83aaa70700f4228839e877318c427c854f08c60ee29c0c03d26ff11441cd537d88ae198a9bdc44b01bd4de624e889ca6ef19f42c385170a894dd63958778a6e708f4444860ea6e3010c02e83c901154db63d9848926da04b29b7c68d23dd4db600887fea6d715441db5369911220ba9b3c04d00d14d961668208a6c7032c09b536180720262973c11725cd4d7e201804908b60eb29aec03d07354d6e2329268a6b30f1c8fa535788524d562b1862aa6a7004c1025351809a02ca08cc21d24ed0446088811905414d3e21483bea69b01349a5c23d01694d2602680b4a68f08c464953458196037a9a1c00902654d0604d800101694cfe11780b6a67b16fc98cc22f040d4b8e367834b05b14b2e11b918c824b05ac09292b1801202ca957c02f01b94a962dc82370c214a762818491085613ea940c563078149a602a83b4a4cb01343ca9187016948be05a91f7801608128e8c22f2319472e02691c9845e02d28b6c039263122f630f91c88ca3194497148ab882610ca454c385259522960c691d0914701048fb489d8856499244ac42b2549224e34a91ca91231a548b645598d2a15622adc6950ab5155e34a855687370e141cd439f870a0e7a1ccc38507310e761c2839c8d4b1a4435247258d261c92393c6930e4d1c8e349872287730e1c1dc43b3870e0eca1dbc387076d09ce12e827284e3097413843b5870e0ed2447c2672539222e958886388264aba40dc429245d20462159280901b206c40647d990361f623e1c81b0f851fee44e87fa802b204400a47e190221f823d5c8110f5520ce45288328f83218c3e04869911621a2441c8ab111d219e45588a890bf22ac43348079156201a3dec8ab0f79215e42f88bc90972254425482b912a20aa3ffc8a30ffd1dfe451877e9077228c44148399146215a322c8930c8920de448864487c720e41f14835906e0f8a419c83507c5200641d83e28fff20cc1f1428390020a0a3fec7ff05051fee3fe82828f0b1fec14140158f0a00523bfc77f0029463620f918ca463010c1d44e498d32392227ec09309f91ace3b686b2a45b1a7491650f38d3a48c2223c44721e5092634d8248a4530b2491451fb8b0e47ea8fcc69d23f1488e3ae9222a3ab1a6c8ea4719812a1c628e2c6992389470634c91c0a3a71a648e951c78d32471a8e1c69d238504e604a8138826b025409a413b812a04ea09ec09502790f161c783c4877b0e3c1de47358d361cd216fc26705bd0b7613382dc8e7b1a6c39e47378d361cda09bc095026d11261c884488157024c05540ad812602b2052c09301491ac634c86b08d5b1a6435646ab8d321aaa1d3c38d074d1cee34d873a8ae71a742b94d9d8d3a36722bbc69d0aed15be34e856ea2e31a748b845718d3a15c22bac69d0ae90f0e1c783c2877f0e3c1df4521872614821d2c38d07490eb61c683ac87570e341d543a9871a0ea20dfc269037d02a604980a8814f024c053516f8d3e45ba238c69f08e111e634f847888e71a7c23944778d3e11da32bc65724d1479e2cf91e6a2ef0e348bb48878896130242ec88710b94cee40f878ea67310a420052f7892a4bda99bc6a316294cd60b882a0a66711941f183b5106a2294414533187ca0fc4260488990be2222997c5370a7e198a996c38d07aa0ea2995c71f0c214ca608b81b68f2f22943cb530b822e4c2a993c055070e1e3c3d1882900d201ac05980b5076a03b419c81c326311e5e3cb9320a64b1e3c3d1806901664c8e081815b03614c7e02c931ea643085c04d530981724c2298fc05b05414c7608b8b22a6174c2c06f531b8b72184298cd26700d24c5e1599192a62b1b5c989c5230bc54c4621584910a0613da987c841261b22943cb821701394c2e0118086a613024c205803f014d4c1e23e8068a60b00f404851f5871a47d23c9c8110f254c0e20191e181264782048c8c30131023e047801701214c063418710a5ff1b9425652fd809e3be28ccc2830c8a46643fd52fb8586037297cc2bb01b94bde2498662a5eb003c0984781807a1e02958d2b1083610748a6500fa56a189a0f6c1ed05413dde8d987b890070a0c40d88028f6b22943da4ef38b6a16cc28b85769db73ddc7798edb02863cba7bbcf77027e05347d84f77a01e051c7bb52f3914a1e5a978c36115c9) (q (ReplayFast.packedGroup 6 0x55ac8388405080e42948458f0f0862210441f92f3109e4d8c7c98489028e026404e84ad000e175c3ff556b87d255ac9b18f92aad755ac4208431211555ae244838525e620ccab18f0f081a16fc8525569809e0ed2ab3c4512acb10c449c839aaac7051cab0c03d0131557e9628434a38f07142be81e68c0b1cec39a82870c921aba2d4c5a9238d17f62fe83eb0c09557624e81388fab137c8ea865b22dd1b1e01a924103a20a821b4c7d506d11b1636286c70801556e0cd818686770cec39155598af62242aabc231040d4a061e5805d250155561c684030801554e20584c096ab479c5aa83aaaaa31dec3bc867b238d1e061c28780aa9f1b0c3a9870eaa9b1afc722554b8ce2129c37555498d6e1c8a3a8c2fb04dd09263a8834f0c4209226afc74306620d9a6acc6490c9a137c23982970e71355630d873a98e30cbc1b345f38be612f438a4c6d9aaa31c4636857b18d535566ac85810afe35526accd5f0afa35628eed1bb23ba20841ed88430865551e20c84332a0602d2aa2c5c70c01550e3618738aa8305ac24594c5016554fe248842b080154f620b8432aa7754dc9b5553987e218c2a9bd4f5115554d60a68090aa670d4439e55318892506a0ddc1bb038e0812a97c7d70fe5522ea459362aa530794a94852caa5b0fec2ff552b892e1302a94c85f0fa5549e1fd84c0aa4b14049da5523aa0610c2a90c45f26f9547e461951d8072546e0a68098a5fb4bf4a8cd4f90861545e24b813aa76b10ac9da53658fba4bcc2df82171066026c242800526ca04ea967c7dd25e616fc10b8833013a026c09392ceaa2b0f8ca89d1b5095154460ba9362aa1f1a642d6536d8a7a4db2a86c7010a0e13141fd85faaa17210421855098b96172422c84530cc5541e218815d27674ecc41f550582ba53fe20c94ff0861540e3d58848aa031ffc41f54ff907e461c9a854fd82ba02caa7dc83f085d53e63c98848a347468c1db54f78e0212faa7ac82b108553ce2df94f18bba53be43c88aaa9db16fc3fb85dca9d71774a74c87f108e10caa73c0390bba5396140809aa9c722aca70c8b50135537e2448832a34715f48d154dd84ae02dca6dd1870fc553661c7851b0a2e00d41e183c1084e111aa6bc5010989535611791870fb646aca69c00b2931527e1c7949ea9a3159c15054cf884e0f028c7c385231d5336011808ca99712740c3537f80764dfaa64c211083e46a2a63c5c70c5953163d5883ca733011c9cc54c38d1647baa60c5d3044952562289494a8e70844a3954bf88a252f696188530735502e20e940aa9771e4c03554b989361264a4254a18b7e0844a5054b780aa107c05954b5905620d2a58c03b073652c403454b38ada18c2a58c44b254d52be0be82d8a95b061c14580f526dd52ae117942890c3058c211805508ca135c43094a98f5651529ccc0cb27324b52a53c5bf1065529628b81d3037d50ce1e69432a9471cac3135479808a47d422d947923ad52863ff88770bb9527e21492b6a93b08dc05b549b845e080aa4cc5bf04220812a4bc5bf0409510e09d9443026d5256a4a839aa35710948d5549590a64f22a49c2ab0d49524611e918ca91f131426086850d8a198a1a5c6cf06961cdaa46c15b26a1522e1a4813aa913219c37454878942127ca42c5390a82198aa41c15d26a15206a2d80b6a8ff074c28f81bea8fb0f248fa547b8082116c9af80df01ca1a2c08d91eea8f3020406f547782b64d8aa3ac0ff08ed07b60f581eca8e716fc8dc547188421ffaa37c13f0916057c26b885910b61ed4415812d00120ed2922d245013d51b622a941aa8d7002c8d04c4f84a2313aa34c0cb0275519e200813b0da20b62a32c78f25e64d82a31c0cd08d611229b5c41d26d55186a0d84009ef701347bd542b870e50aaa2fc11b263d50d61c79434a8bb0654a2dc7cd0f4d51663c6918728a9515e03082a0a8ab108c0b180b2a8a70d2416c545180aa107c0ae813f289f02cc8c48098a89b16e42ee544b847a02daa24c4090e0e117426354478b8e469e04a91a6a88b131c09d94438692223aa20d4050cc550fe15e811ea87b04249b3543b807a149ca1cd24501314ebe29193aea50310a49405437808a02b2a1ac5c72671501e3409406a867101429e9230a86350748c643b388ca0ecaa17c041011150b616081f0a85711449265429884605ac05b542781ba1a3406f54258d920b6aa11c465279221441d954218a0e13121d9c41d0aa20ecaa0fc09b248b49141ce541d8f464bcc04d541b8b961724331540988125022a0cc03d280308bca00918ca6df03749b780dea82f0edc116854f0c55505636b84a890a320ac428541388ca0ed2a08d2f70cc6172c200540f8a7a4d7a073c03901cd50361c684050801502e2e28832a81317fc30187010c7d4cee228933aa6ab171c214863326a94fb621193eca80f0afc3575405819a1122a01c22f280646329f7c3b7248e4632073c451073620943cf93ee81c3039c00d80e0a80700e4a00c7a327ff4bcc9fec20f01354fee20285390a820e8497b84c70bd210029fcc44b27914fde24f8662a7eb21bc42f852ca7e710242fd92ef8e0e1bd497b92ef0cc54fc61a3888ea7df083c93b53ed82d602ca9f5d18727a14ede02193b6a7d31bec33153e788124f9638085faa45f1e743ca91b3230e48ba9f1c043022e4eda9f0d1d127bf) (ReplayFast.packedGroup 6 0x95c1568258a1f743ec10c8f3eacd308640a8809caccf461c41f88aaaccb02242d38086a7ff22ac9ff8840a4cf106402681e324cd598e04d92f32cc32104a9e565f8e16198ab19c7052c6559569c782372ca95976a9191c8abd3108caf4565b841659661179657a3925956a6d8256aca7198c95a83932a7d02c6117825680cf019c12880b0aca30fe4318430b86b60c2aaabc5c52aad4d2e027934b115558feb1f80b4ac9f0174045564d907e461ca48564b80aa4daa962d2c5095959262cc8380ac8f0fe401a56458b8a1842b21c0cb26c6127c38c9641a84e118406f563f8f522224308563d80ba0f02b1dc5170add53e620c804d08664d2ea7c806aa4cf10cca7c92668f7308f456243df8f1a461c9a5430b8dc20c2a1eec373036d00461ee801107be58e416787b923660822b1cc2cf029204c2b1bc0cf02e204dab1ac14f032d58ce1b98326ac63051c09651b7a36e0272b17c3730c7d58b620b8415223d54b61f4952cac57010c1d55629855609c2b13c25f066a200ab12c1c52c4714542ac51a38076210441f8843103e209c3c891a307394aa604a84a105aa4aa2934c41f24d14f5608495188b8716e42e193d4ab9f171c204953f25da1002ad8c8b90e49505ead895ce8f6f01548c38827282e02d21f1c5bf042a0b3c1f188010f6e46cc098800f2ad902ae2068221015558861ac825aa9534d6c02a94a91061587e2448143025953ae10885bf29d5587601d839aab370f349185269904e461c02a92690166118cacd561b88120fec2f384c6876f013c1db5619843a026ab0bc5390a824bdc25f5271843a49c2429c39b10a612a2b0ac0ff08e5584e2c291c2a78f12b49e38854ac23051c95f560f90420e62b06c7030bf953de248850129ed5656aca809ca8af00e4a8c405f80be515ab05c407074d58260928794ac0f083c0375605828a0492b01c04707595806a978270a9c310c410594e0908b1f344225339871e4ce2affc04d08324d443d095dea33314548cc55fd827e55829d3c429274d57ee07b9284abf30a5c143811ea5534aa409d55f7807e029aa8cc04d083254640344f17809a00e478b55f5a926061413855f388060eb2af8c3b729ea10caaf7c5a703e557b62018043075957ae20f9268abd305ac9a84af38af62bcaaf3c40b0155579625d86850e1d533e2738cf786a21cea653c0c10a26325620580ac971b4a14a67847281b31a4415b80eb0ff5035606c80d500692d4e04285a707a90c0e2398b5285fb0bf418182f119ed2e2664a8c9717120b8c5c64c97992a0b9c1768c969933099465395e519320bd45c44c9b8ac6090c3154c959716325417c8c9aabcb329c17782ed1735329e1338265194e32541838b8aaba7099c13295d2ab7b5744ade55e3ab7e3c92af0c45b00920392aefc03b00d1577601e809aabb7106405a50b3809a42cc05a55d9809a369a9dcc26504d64ee2aebc03b1bfd575638284c2aba70dcc3828320aba30874adf41258f66461c2118124ab9f149c1ce55cd8c6a5512ae5c53525ed50e601e9438ab930154aa355c787f60fc431b855d0c5557162b483c4ab870fec1f8869d0d3618c2ae0c21f208556fe828821920c556f6ad58f10ab771bf434484c2ab7301340584d498d6e55243758867116d2d366a48b4d08fe353a2a6c25103861532adbd1872b6b106405b55b38082011405f4437882a10daad8c939086556be49c8398ab5b078c75555ab843a086c78155a9843a494aa49c66d29252fb62bf8bec9a3f15fc68f55a7a46e229a929c03d24a556961fd83f12b471a7434d8626ab4301340354d7f80be0f026b8c04d2a8d018e1fb83fd0526018c9204d6d8a4e37fa5a9cb531ada35fc23e8d709adb120423f8d6cab3316248fc556ba63e0232986c3a70a95355e6378d570b02358a0dcd08b24e655ac83881b92619563e2dc84170ffd48ee2dc9248837355ac8388405214a101c7878403212a0fa4ac781471fe23e4c0dc821726c63aa40ad95990072026c026923aab3f10e4845530d880a4294203930d1e1d5406a808434908b211421a559d843a177aacdc15b09ed56660ba84232139565e01f80b9011156568db84aaab2745b4754559188a212a2ac7c14d1e1e101c838956baad6422aac6c4152b1755d4a85556b883255aaabac487082a20caab5d575212a10c441f91872ad6056c05995898002559aabad08b081242942019071081655d4787558780aa0eda264d16d24ed130e26183e909914eee108822f04b21f943f187dd230e4eeca4c558584b21f943f192f3230e026c00080b0aadf4bcc8c3956f0131560e07e80f50111560601e951aaaff1c7c26c5239a472027aabec49d02ea13daabdc853095d55e62068874a2db00e402693490166499c034833901d609340e1916caaef046c13a80dc837302541f283e907d606e47f8814d212a5554204907121164294abac03d042e392aab9c419086106e61f49363019604ec1a483eb07ca010404a8e211c3a045c0ba80dd01be4274225842303724c7c13a906102a24254aaa907112b2422a0dcc3e926c605d484e84230082032c09d82cd02b60f9c04a80350372413c11780b70f461f741078202aae31e743d4809b2adf0004059556d8b7e0822ab5c3eb07d20fb41f2956b212a5554205840920e2422c78790a5086200f442092f301360874827556b87d2)))) (q (q (ReplayFast.packedGroup 6 0x5e5638d8630af27000c3d9961eaf231224ac7578f88fe28cabc6c46101c55e2e43b80052f131f6ca4c578785f65cc2b6dd6db16295e16135826501c5032602081130192037abc1c11b04ea0382bb1c54f2ec55e062a89762aeff49fc76c577d84a6093c62c577b81ea0a82080c11301920402bbcd1d720955dde42388892ec50f8e244814907c55dd62258398a9a30f2c45194d107815dce1a38244aed30834bb457718a163532bb1c5c52ec55dbe0a08196aedb086c97551978422465a38cc4890e315a2e96a840b092e5cb4b4594448e33050c25540cf81ea033c38c576bab1e20fa26bc15f0916135abb4c35902820b3c12c82070fc55d9e4038784aecb125c09c57638462183abb0c34306ed5c9e2059726aebf20ec43b575d892e51a2badc489028e12b2bacc3e907f61802882d105028a05447ec51059f6e051c882561b881217f4b0d8602aeaf10fc2304e958912121c74a5755882e104c81257538d3a0f12a08c40928215d4620485fb07f612fab94c3e52e51468e209804f23455d3e20a848b0ffd51c624385c528e13f2624484871f915d36135826702755d2e7f681471ee55d262289252a7ef12849fb5747873624e649c8438ae8b1054ab3574387d256061fd8602a59356040a692f310824b242185741882a230ab9fc4172ddd5cf61f283f30c055cee34f80ff0541543e34e950eae7304440d7573788121c347cc5735907620fa995c42126555c4e3418548adab052c9825677adaa20fa236c3db2e2503ee07d846c8a9b0ab42a654d98ca65362aa0c4232a8151be20d946ea35308448d4535384224d4a9a0c419268152a61069676a4b7051c92d4c97883e52a217ec2fd192d5436204950ca7334e64b0154c980aa53229c6c42b27195cce01d8ef8ae630aac0c25639891258e2b3dc5052cf500460098010a6b7107c9ad528b843e4a2aae0c21d2b8155de020957680c70a44031555b869a556a99ec21126795a76198969cab0f107cac35465866e5192b12c57d2c4958a63369628ab8b10a4ae2572f8a0e57522f9c7650be5553619b954ca6f305d49bc48938afa224ab96c40b286d5ab618d96ac8ec31d84724560b808e582ab01c4072c055cae07b9254888f1a7c22352298cfa48a2b94c3f30c0146468c88df2963f1064b924b1d963a2bac3a38b1eae4b5c94219568588125a12b93c49726715c9649c839cae4703d40c3572188322562b8fc20b0a46180aa4dc4970989464601e949b23224ff2b8ec36104b15c6e1079252ae330d041255717873a24e4a9e5715890e135ab89c4870c1248fe21b923f09b111b607b846d2c815c46a138460ae1f01040658117011a037415d81f0ae1b010408b9344a44b4894313570b8a2e162c8b857098922140c2605707807a5c1620c9566ae07131c36b85e2a937083ca4d4887910e4d72b80c419070a098c130804d007610cc00a884889fb011c27e56ff879248c2a4dc25f04c2526ab7ec04f2bbd0ede20983b6adf7125c26356f985a605cc09a56f782ea5bd624e8136a6d7058c99f529380824a4a8d6c055083e4dac8d656f385961abab78c431116a59ba985c04126155bbe01e9566a8d751ac8d556ed884e1002a69c83f230e21043ee822f29a64722983d30707695bae21896e9a94e2102b73c45127914cee01d933aa64b013499256e581a600d225ac4b508015b8e2259252adc30134a2a46eb8f16229c37556df843a22a2a49c40125370e4494d5459809a516477c51bb83c6524c8dd54458816032c24b944526c55b7606594b0adb729cc23f8b02adb319fc35552b7871a114c25992b6adaf105c3cbc4330f2e2102b6ac387090e106c3ff56d38c5618a41a885cf2da3139c39c532d80924cb2a88c49d2a215b3e20292baad9b461c8e456cb809e504ab64c4ab082a557ab63c04307920e9ab62c40b2a555abe11784190866551c420800b0fba5262a5dc4230165462e117918b2391524ea5d8824a7e310fc238462f862e4fc2314c62f07e618a20c2d6af030a524ab61c40d01595b060658134a827106ca0956bf8a9210142a256bd8d761baa76dc67704dd3b5676a8edaad7719a42c096b9856a1a923efc3ff07ea1f7c12356b781fe0622b5ac34704855a9e04a80932d4d16a633f85a8ad6719cc137481990321ba2b58c5a5239d5abe336826ead5b0ae4b55c68723dd5aa63b182c521695a9e0ae8ed6ad4b19ec35556a38fe209bab50c6bb1c895a7e1a7873aad3b1d0cb4dc6b70e494bd61a3862c840f1f6c3d9820704060f8497a563f884a58fab4cd503285158c628181b2a4b71224b18925b01395a5e38284c4a52b00640149294a8cb1afc392406b80720134a32806aad231a04b4843d987b204b2b4ac05100a61feab49c4892c7200248e44369855a0da40f25691857e1ac2b47c2bf0d0247bab46c41f0f6d5a2e18f84c687b30f640594a459f56237250eca45094e2872b44c75509f55a1e1a391e4ad0b1c343005683841e08bc8e480b70016048c10148c187fa0fb428188c0a7c3083c9f048fb871e0e44afd48f791f623dc01a474f8e9e42d290cc2c50eb24862b40c6a3161559fe33f8546acfb075c125567b8e5e05e427d536ba48e4daab3cc29708e559de24482cf2c723ddcaab54db816e536c12c5675908222aab39c35b0dc21d2ab38c7dd040559be0a6809cacdb00fc05c80a4acd7) (ReplayFast.packedGroup 6 0x1cc6f74cdbaa464742039d5d9007e638c20698e51bea0a4414795d904860a141bb822f012637ec1ac89bb19b601cc56158e39bea5764c658e0331c6388ac72c221015957666fa95d931b9638e20c98e1a9a622aac6fc1e32695637611795469bdf37bcc6dc22f2b91636622d93b8b1af0f8425758cb8126632ac6ac093071a011c92058d3842e634601c88e2b19f057409f84392adf2104ab7883eb19b00e4725574dae9a61a2c65c03f04d16326c3580b2af0b012422d9784ae9b461c3d992b0a9970a3c149826704d604d4a65974cb18f084cc0f58c580724f52c61c0452d8562f60248034b14f10141e398a6a5fb104c97e539f881250d2134c26904d60e3c9cf407b871e0174c5e407380e601ec92058c184425b0ac5fc4972e9962f60209240b177037c15e80e4a82314eca08558f801a563ac5cc52308960eaac5bc0cb05aa04eac5ac70520b562ce3be87790d521cbc150451d8a3a15c2a77c68b0cc51706a7797a4889f1e5433a844f0b821ffabbac5232ee962c60a598af91860272ae5c53b2b9562b6202838d0e1a47d422d935f27f662ae1f884c6b08f1e44b9944b18dae12c297ec03925f921e6a9e8879308d5f4ebe996cab1534bdc2018501097e1de422987290cc5629e29e83a4a96b0e1c24394b52d95176e36e85dab14b0ad40f258a381964d92c50c6a31b1d627e1d997d390565f4ac4ec2171e09626e2328d7cb10703dc23b584f8426415a42dc87928992166232815f09ae122c0a0885910b61ed4415988302593dde10a984e82573ddc095571387260f9c1fc86012e2617fac4cc417082a3da2c4bc6010bfa17242a45895829a5d2ac49c13f1fb1524e37a87070bd6524ac48c21320c1623e01e881f2c3562362e58736b1171c34a4d588989c211cab2fc6f92cbd621e22a80cd01bd62166f4814d1c2135766b18d5d0afe31ba809c409098104be095812f001e0f841044fb5a0263ed40a58f80aecb532c09d561f82e60b4cbb252b182ba4ac4b0f561b873a0e6c291844b2c35620e0049412b1031b1c0ea82a0b0ff1024c3ed759098961ee0a38124b0f35a3c07154418812512426386f5288161de20988c2b0eb0fec263581f8b8a607a9eed6ad27b961ce37084b0b0e3032c06e586f862a0392c36c3cb077d61ae8c39869907e55ca77cc8250f263be2c33c44b2e8d619638684090c05195632a8460b0c7051c7e65861822206cac2fc41930bb08b4a919348b0b7051c74757e5a7a2461cbf2557f884a122c0b5957eb0b31c34b0d545f8082022ca2f808eb0af21e4a9e57bb8a9e5eea3dbc41f08561edac2ac69d0d3216cac0fc03d303d4e460899390b0a7106493f815b2a4652dabf3c15b2fcd614685a86af0cfe131abffc2652ffd481e9038098b09f0b3cab6800f02551e5e209803d0f2d61360a881451f8d468e8d188aab0971bac44488472a796126b659088a9cb53942f158478dba5e92c22c15b2ab9610e02e83c28bb716e42ed50c5809a4312c20c69b0c5160fe24384a8aed75daca9e583d883255cca8180b6b0770f8425458398aca18a2c1bd5111f8d60d63ee8204a83f148ca0f58338d321a6c3bd5831842e49daa72c03d29c960b6c1681b6b05f0b3409a582d81ea06d2c15c44b2e5d60a61eb8af4b04f54447c6582587964a4ac11c3cb00ba4a4ac10c71b0ef1607e212981d847a48be917809aaff3026c3ce87952366461cbfc53878d7a4e1ac0dc44b2ac960663d2882b26b55fe6bfc80b4b02f153cac3564f8796593a43dc5bf10f560562da85b30a2e152a9eec15b0365081e1678145040e4f72443c81f110d183634986950c194c1e0279306b0274a048295811807a538ac07c50309856036238843f0191602e845928120f1602609f8194b00f0b3c10355adab5a4292c02c4153007083c4795013828a04fc809547386e606ca55cc22715710a069fe828128e515d60eb8574afdb1a0c2a551bfa37e5862375c4172fd91236247848d0dd5600601e94168b870ba412c45c18b82170abffc2b905415ff62c8863aa2cf10548b3557b88a255eabfdd37f1d4555eeabd937eaff3002ca4b57f7845232c2bfac0cd08c15fce281849111295fc61679556afdf003c3f046258c4218942d657ed8b72183abf5d243036d5fa694284feafcf118c27f5791af225f9620b94faafc70e14b7556e9add210dabf0c43729ea504abefc381162159deb3b8436afbb1a7c34d84f88bc3086c2f057db83da047404757d9af6a10ca943c6e5250d5f5e24594a6af4711441c2843710825e8caba57d589165ba2be9c843086d5f46135826501b95f3e2698d66af9b072c0f857cb90f2178abe4c34106f1178637285bf0bc15a8eb51880890f70e7443d85e0a05f0d6c81757c782b649fabe2c43f22de0372be1c77106f95f0690d979aaf7f119450457bd868a1ceabddc22d0c51594e37886fd2ca51b4636882dcaf7315b41e257b791565ed6420881f2c3a210c3c8883f104e104cab4847d2df95eceab988412f63207c9bf57af80765eb62099566a43f5cb4bcf820b243d4ab62df92aca7eb08348d041df83be4fd2bd5c20b04b1535e24894d6af53158c1e257a784361b94bd2c5b90bbd5e8e1f0881f109e5e861cc85d509515e7e20584c6af3b0d64bcdc231041a09629fac51527ea155a44fd6bb10e2227abccc4e10a215e5e441886f1125)) (q (ReplayFast.packedGroup 6 0xde845844f1d5200dcbf290a6889f113c8388037214e4dd41e4908b243a41fa9bac037089e41c402181b924623eac83f908b214e4876c8b964d08613eae2138e2980ba0f04b85808a90ab486c12c444fa1162154787803d006e429cc8b8e1b1c3e3eac84a844f1c513eae42a8f0f007a00dc85396d7214a3eac42a8f0f007a645c4714fabb22e082cc48870d311e542a714cf932a2254d47f8444f8912113a46ed917289523360a2937491974e0c7f84855837221d2385c03925e663fa16dd917086500de827842b0372388470e88dd1fe20b6c84a8e291e1e48749c188cb0e163e4c01b85c7281a52e47d5809d0416180c36b8854806f0b6c84a870b1f26122446e8ff11c523c3c9c18037214a0874aca470b91ba3fc416d90951c523c3c9c1921d071a06e4385403791ba3fc416d90951c523c3c9c18037103a23349ba5383828e4dd6a888f92806f48741c68e291e1e06e401b8f930e17469c2e38227041e29e201bc8cb0896487416d90951c523c3c21581b9119a1e5404e98ff043a00dc85283ad0b8e1c2ca0648cd85b6425424488cd119648741c68e291e1e23747f8842b322e06e47108e1d0ffe16dc20093750a4652e4852821d013a1e7443f93ab215214145415375889606e495d521d85b642547148f0f11ba3fc483895111f26558c7d5d2f31082567a714c2db212a23747f8991703724e948f08ea920e201349bf96cd1039230628293748e17388470e852329724e0c83846f9871e0e341e788ee85b723747f888c1092210acc8b81b91c42387416d93092bce3e6475486d7292608bc02690a5016a1e8c3fb92ac85b723747f888c1092210ac0dc8f0f041e1be4830822311b61004c7285b70b9e429438590a9113a4de416d921d1f251c2e830873f0dbe2afc9278abb007a482c9af90708df323747f888c10a06124421581b91c4238747cc84c10e1a1be4385822725362aec200919f0b9a523c21f84f49183024c787820f11b2089c460822291bb645c8458e29324242547d5991b0856171c46e838f079d237624881b911ba1002c90cfab20e206e484592c910ea3c3a77cd37f0076013477c4fab9f564254c8d9917211610c441f918732420f248e8907eb243645c845843110824bcc754951d23c23c3a7d5c1b9071a2374a9f85cd31ca4294c8b8fab23924744026907f27423aa27d5c22f0f461f74a4c800b2a8e422a46ec18b012a3e4c117815d11ba3eac468591bb2364254c8f81b911da23bcc7252bda57a6412c8dd91b1e1e422cc8b84312cdf2104979966eb23712940c5991f323641841ac992115ba1cac2e3842b0c6a189c31681d732470d0412159218a2664761be8ae2b23706e4c8d991d2151647e84599171c5338a4852591d8442573638195ccb2371cfcc8cc51315dd645e20c908aa7435bfc9d096c6b22b051c9b04855828e1224bad884d10aa1ecc3cf98ff013a000400181312116461c20c81f9016953de20494f6b0df074c28f8572a8730574a5b524d819661bcbae51a5812a032c8d28034889f051c1c29563249a113ca1c53c5884611949e295eab01b02e48f04477b01a11dac89c26f02ae1f043fa59118eda165c356590f858a19f43b786aeaf0f1d1cbc3590d832231c2c85c26f2a5e079abcbc2a904e15ca62c686ab121e192c1448570976f165c8e04baf8d2a1454bcb4badae5218b232ac6470ca92e26330864f08c10bf65c482fd176e2eb41728bae976f0bdc1758bb6b2132c04585847b15f92ba63a08ae88b9317242905907a90a5bfac0fc217303d495e24893b524ae2042c82c38d080654fac35d86b2355640e27184db0801640620487012b9963fe0a38098b1fb051410c809ea9770134a5d58fb8cfe1abab37c20f2cdd54dea9b83b6b1f30cfc36a5365a5e61064990800726c94b3e9799321000e4b3a6dac7b502592b2e0208aca932736d44c98dfe84d7193c330826504d6118407258f7aa7a210447187dd31eb00148d0534988324d22c76c42b254163962e3953e9b6b2b3cc728db52772112c6d398eb92725872c72c03d31ca392ac73c1e329f16216b26953cabb354f4a81938ea547083cc0f51b18832388e026965c959f01045674de98b8e1024a9f4acf80e62b2e132826b23612a8e05c95789327388caec80491bd210140398291051e2a8c05c8df5048636d411798e52b92380cb7f8269132617c44e24aa3a866197c3278291051e0a140f88df5048608bc46e8aa3159a09a42b98e03159646b42bf8e27159e18d43564de9a86638726eac4050a7a0f1c1d440739bea08bc0394657908220fc9799187268101ce32b80731bea37a4108820f1ba938a6a6984349bd3195c03980c105220a3c1218dd9844e2aba32bc0731bea639cc7592a31bb21e7490d80c1045e095c6f48acd155e18e42f8865715922b2c2be8e1c9bd337d46ec879d2436639c7148de89bb363b4c738de9013a621409f98bf1bb14a8e6fa807331d64a8c31a80c131e708bc56652a3b1e60a3c14292a2b1e749e4c4258f1827e4f82c77c07d00ea00d2c42d8ed31ce6212951c37f2546099c132870d06416216c42809cb1db01cc6da58eb85220a3c1214e29ae3a38a293ad275087163a6202853d0bf54a8e03982231bea01ccc738291051e030412192a2b1cf01cc6da98e5841e37d2c71c491098d37be4ec82e313d101ceaec98cb1bea) (q (ReplayFast.packedGroup 6 0x415c1678f88b26b117cb0159338a3606fac98c4e128e964be83182cf1f0152d62df841b296964b632486590a9564ae32e864b08c1365e07a84e70305321e6cb8c850af6321a6cbc5810afe365ac94c295050e07bac93c487084601349cd51bb807646eac92c23d19d15d3620c974ca9db53b44205667acce52dac90c5c708565032c8fc4052d8d645e09f9916b2370004a0b5917824a1e54afe53fb87e24fea42dc85b2a79644695a9904a30749a41fd968c8887110c220813a9c3710348c14d3d8d761ba4ad38e44998f1604bc34cbf838609340f24a4b85765aaa516c26505760a824e2c58927ad259e5258a2d09a6259a4c3c9ab130e09344e24c09997e30242698cc69a7734f469d8e1b1a7d643602e83c900864edc04591e92e16610a9bac04326e9641ea2a98e5aa0610dac5bc405320d624602183c900ba0232c45c1e3006d34f638d8d3ca88b100ca22542188125082c23c2af32195c4e1c69712ae4f0254b93540b870e502a952c42525495ec628197b0afe70b14c88548b8196522abcbc6792f2d518e24c9462aab705e4bf9410180b204029b4c0f52ab54c9e07f93689ce3264c73852b7883e4c9a64dc42919350ee621583b8897312e495b5467812a519a9fdc38d27f5329e0d68ca6a91f0feca47539b84224e6abc9cce92d3e364aa8ec15d08a2122496194bd2f2621327bdcf7b2a3960760b5848b278907f62099523259504c604c809d0912000c41981fd02615fe624b804908b649fc8f1819f26895ec62489552ae3700f4a2856ed819612740ad8136adaf0154395842b27df18b4313822d0a9e4fbaa1bc419286d5b2621191870ffe0034a2a5671a34a4dbaa68c05d29a1584eaaf84aaabcf0004002918aa823083c47152b190824ac441f45358a6a50426eac0471ba957063809759284156fe40d80171ba9567e32e8544ab3b23149655593a44a090aabac627244a4bb2aabd38f2f621e8aa8dc0491ba9542e1b09066a93b16e4ace43f387e617eaa49d1c12db24aeaa40c4252939518630e9612a753085cc0e4d7f9afe4f329b4c4e127994cfe20c94170002551a923c6dd0dca419a8e5c21d2101469600d93a8a14f045c0d750a5a80e037284ec6a31ac5425692395eaa117083c04f507f88a25c6a838d64b26d215442dc841d0c1d4186244816b2789413e7cd816b21793fc6310834f0e6d3e4e153990a9e1f5704adf4ea9843a425a69ecd3b1c3634f270fc34d0495386e3a28e1a9a7b1d0469e4e1b8e8e3692330c2930cc211ca41bc8371e1d237610e9044906f149c78846db8082590a2eac45b2d150e2ec2387a487131e64410938083731e8c99f4037a11606e48528037213a237484a843710821fdc2ea8487322e386c70f904f294e53ac956838b071219bc29886db106d06e601b909d086e20fc8c38841109e175483899171f263c3c853907f09fa0884830904f0372472c75441b98baa41c446e9095006e42740dc96c7301a112c7f8814f2791429e01b909d322e50da7c9c037213a645c85388dd212a518401b909d086e2104979809902a24184c7f8f930136546c7f888430f2220fc8c385d520e2645c70d8e1f2b26032c024838d0792017408b9577234a0232a30c037213a10dc0009460a8f71284c5b5461907e461cc8b91c9209d4dd6b7f83c900ba53649d045d591ba425401b909d090e645c0dc83852ace10c4228803d007621047878ea9109e207caba93a5279212a41cc8ff126ea175485248dda8c241c41c28037213a23747c9848b322e10c44208833107e461c3da816b285202cc100c009040204caa30d46128f6015483f547ba8c251f40268ea8a8c300dc84e88dd1f26645c0b598c8a8834bdca2054458086032c22d947b249b4934b7d48dd806e4274c8b8435108220fc3ee918711ba429ea1b907e91bb49fc0ad975d059a125c04a944511ba429aa22c1b9286a429499e904ea86f10c4a7a935aa8431c04a105415890e5b229c1c5232c054a7eb0184fd0bf2131a854d6030bf6112ca0a4037806e413a28cc5190a8900de01b991e9c4310ac318862b0e56190216dc21d045e5fe201bd08b006e4bcc42082da9c3b127404a838f2dd900de01b8001322e422cb2e904e9197461ca1c444f89224a7a01bc1b91c42387401b90950922113c787809311964c242818f99209e3aa426086f50e021c34383844b253642a483098e506b6429c11b938f0f461ea440f921b2c3a096483891fd841613f2466c2211929232e84588cb21163fc446693830e0247f29c1c1b929ae47f68308ff121520d7404981b906fa2514c72863f17892336465906102823e4ca22844b08b65d1c83848cb892206e4110870d09fa131cc339070889f00dc84a84910372388470e8099089e3fc40a5813f20c23e4ca24870d26c662dc04a988b25365bec272845528c1113e0dc88cd1f321c348304037806e3c3ca8d88cb013100de0dc844f1fe200dc8c1c221286d00de8fe8f93006e02e4754804d209e645c0dc9061008a02b4105822f23920b3c8c187a3001e59c28c1d1c9230658e28fec03701723aa4026904f322e06e424e8175026e557401891fd059a511c10590a723924604aab444f889e0884830904f322e4e0c1178f93093a4d8c0ad94812c694e0e0ae976f0f961f24958c7b5230e4ac29bac14f089e0884830521da30e46aa227c1b9286d) (ReplayFast.packedGroup 6 0xdbc8ba8a829703132cc41994496e73b541b78fb50686648ccb38c8903563e041be873f0ede2ea415e80db0652530c5fa8b9117762dcc5f58bd517d22fe40b08b81325202145e44b9186522fd43378bf3177a2dd45fb8161170664a403f8a8882c3097c34881c3056a5ae444b89170ff25a6caa4816102ce08c47ba4b8b9aa20dbcc91996719122e442918b8b173e2e645e78f810bfa2e745cb85d92bc52e765e081f917352e661b78d5132ce2e445c5820d06de2e4c7c08b96972b01fc08f4b8b8a462e545c58b9b173a2e643a08bab20cd2e2e8218f310bfa2e2c5d34f31a08608448314b8b8c722e2a5d3c37d20ce069c5468a8f0e822a2a5cad0430a460af43408b950422418c2fe876d0d5d2e565cb8a790eda069c1be4b9186de648c64482bd29862eec5d381f917292e2e1078f3096f32e6c5c88b9d17162e1c5cc8b790ce21d04b3888972d714b462ce969097574b445c94b9f973e2eac1798b8697f319ac3388bf8a6630ad40e181e69aa30dbc6a8837d207b06ac7efc1a7150535461b78fdf1aa2035c9de836f1fbe35440498071331e035c1f393ac9aa3036cabc968f00e2354447d995a9fbf0af41328fb50532490c08f4bcf977266245f14bcb97962f3a542ca851516160453b4f8183565f0a799d90d17913b566448fb506865b021b7cfb506863224b6080db06de06ac1be87691e6661d41f583f9057a659cc9187711daa024c7da94c310ea663c0d5837d0ede1dc4cb780713252657a799c2bd01b6659cc91836f03560df43b887691daa1dbc7da8f3329863e0c7c09063081657e4afb996100fe16d46ab903d02823f7a7c1c40d0bf53cce15e80db32ce648c1b781ab06fa1dc43b48ed52982024c15e91ef01ae192c05680a5037e0f9c774d6e500e2030a76aced530ea2b543168ee929864f9a56ac3e531550dbe7da83433246659c64480db06de0df4b608ad51daa130ca9393310e021d9c3168ee984523ba4799821532fe3e0c9a38ed902963dd27c1ceeb02963e0acbfc2150282051477893471dfd3cce8218211268e3edc80a813f1e653ece1f683fd09813ba6774906295ab0dbc56a838f287e01746a84f819f66418c0a781491f013546049998e9a87350c2538d509f67418c81a81411fad2b561b78c891f6a0d0ccbe837d3246659ccca82bd023e0af4a6196c101b6130cccb809315aa0204038807f1f6618dccbf4fb3ad223ecc636986f0ae60e4cb724ad590ea0f941f599910c5a620c31b8b01079e417c57c82f515a9665ea619602b32b65f46448fb506865b041b7837d32ce0af4ccb94c3332a036c26182bd2af247bcb47808100fe192c3b985770c7231b47d95995857a530c06d82bd23de5a3c326864b0ee657ec2bb863b332a020403f85b0b32b13e426197653329665e06d997d09863ed41a1836f32ce0af4cc9999101865d948f7864d08f266565809092b327030c43a597fad1e1dca7bcd97f1ef240640a08fbcb2ff43dc7d6814320153de60a781491ef1657e6ab85b51f651f8600587e0aed308bcbb45765b2be2c32772d0dd1f423adcca690d09907410c0a881491db131de63b84a719050dbe64499671f6a0d0c0d3836f32fe045c06d8ee53322501c56b8b0b161e664c27d849b240a2c3417a9764b327036c15e842729864aec1e88aeeb3230f941f484fa9dcb5b04cc8905f1dca55e438a8ad705ea2c32cc8cb0122de193432d871315ae2bf454b8b0d0246129c17a8fb09dcb3b9482f597f81b60af4cbf4fb5857a3ed4bff598f857a47bcb72864b037d081e1098206b31b06741a18182b3170d040ea97feb3130bcc5c959878e822f92bdcc06108525ee2cc2cd9b32cd660e06b80a49f6b191c8f74ee99f6a3ba2cc0c38d07a165feb5584c2b2fb0af4b55597b8eda22329d4c4250b724ea2cbcd6c132ef067409a587587d661d2cbac3e5078165ce5e98741179d2c065878b0109a62a5a881c4ff0a2140ce35796a90ede130a808c6990d361dca7d9d03320223ecc0a19102a06765cc7bf8149206565ce0a781411fa965c65f98bed170554c630097592a6104d61a1813497972df42bf8bcab2df01dccb1596d87ca0fc4cb5c4c70a2565a622486d50cc5659e34d83452ffd65961a0869d03ae5ffa09ac13502fd658e0d5811eb2c302048ba4ee99dd2050477e590d96fa16045e757658e82419a09ad7650269366e0e9996099130af419f990d23dd321e6438c891b3565860ec96e4b2bf129c57e595d88f623d2cadc94d129611ec4ab5959867e0b62ca2cb7117b2134c5f2590d8c920b6287dc3bb25093cae87d821b043a3caab72c0d72dc907360e699449c3f072c70f56718d7e245c118833aa9eb22aca7a95ea8db7045c36d52f9811e469497c9670afc71224bf14fab9f5664327bdc0391ef5655e0b19955890e4f12ca9c62104896546b828001320d653e36e975aa60310ac248838d0816024c9af845b253e1304bcf85010d8a4c02ca6c16b29fd652e02a953aa83b00f4a0e9454a76b107caf596d708c60fec9da5495807a0534a4a53ef80aa107c9f759498d56470433d85faaa0f1064a83594782c652029b2c0cb26c965160e48034b2870bb476d59418d961cd2c9fc40909221c04262593d870a51c2c9dc0052ad9549e1f59526a913522444c5939a096622c7524859883621627eec1631fb941c611e9070b26f))))) (q (q (q (ReplayFast.packedGroup 6 0x2faa3d7c7af0fbe261a560c36f04ee034c06b8319061a0c6c132869d32ca5ffc0e9851f155e1b5494d8ac08ac30dbc13b80d301ae0c64186831b04ca16b4a8799652ffe15840e9851f155e65a447d8ac19b362ac64c387ae955f0ffcb23451f87fa0fdc01a407986de0c3418d82bd04ca02ec06d987516f22e7c57e807907ee124c24a849122de475406b80d304ee40cc557877106da2ac4042996f0b5a543c01a851f15b52ac62da917d0b552abe05d81ab178201e61b7830d28d20dbc18d80bb0356036c26383e7173e2de456a8bc90a02035c0698c6d00f201d404281cd31de659c8818b0728fe19745c6407980f20dbc05d81ab17922de42808c6d15fa501c18d857906322f540d5830d057a0dfc0608329068a0d040b0caaf157e2ac455e8a9115822a84333874102c101e615e80bb03562de45e4850118da0dbc06b831b01b6131c1f38afd06322f545cf8ad501562fe41bf8295068a0d048818079041e593cafd865d160e01dc5d38ac898db0d0c0bf4bf986de0c645bc8bd5015647b25e4c36f063602ec0d580db15fa2e7c5bc8ad530ea14443af877106da1dbc568869d2a1e02142d54ad186de09dc06980d7061a0c6c15e826517565344c41996895932b4456485d91e212e9e8f6824d15492bf606982bd06de0c6c05d81ab01b62e7c57e869f11f6035c5d3969116f257b40558bc93106144402e877106da00d4bff81d317d52f3e5dd8aba979306ac2808641006e2f3c64383bb079d2bf615e80bb17921a6414e82990d3a2bf40f88beb990e00da5e4c0bb03562f241a282bd0ebe0dfa5f2cd57006d2f261b7827717912f5601f8c9480f301e464a80c0979f0dfc320829503e2355a5e4c36f063602ec0d580db173e2de456a9875061a0af41328adb01ae2eac1a1836d22062f0624885109777083c8f64bab87260994bff931f037a00d25d3c1cd03e12e7e1f683fd098d2de605d8af3835650fa56dd2f732d102ee1b7831b01b6130a055c36f063202ac06d985881570dbc18c8adb15ae02ec0554ad7807e5b0a05dc36f06360c3418c974328d102ae5798ad715060dbc18d83190156659c132830d15b602ec0604b0fa1ce2c061078b7895af09941b7831b063202accb3830d15b602ec060836f06360c64055996715e6099415e973d2e860c3456d80bb16022b5a583c1bf2dc92c061a1973b09ea060a56bc26506de0c6c18683190156659c56d80bb05c22bcc58385fd32f6174c5808a97066a2b5a583c5fd0ba60af431c837f06520d0c060940716032a5c5868b0b15ae2c3c09186670e8234f2579c26506de0c6c18683190156659c56d80bb0bfa1dc42894a85a4022a14773814d1efd2a16583920081775d0c0d581a7033a0dac08e8139150a02ea56dc0ab32ce0dbc18d83192e860c34a1f81ab034e06741b58139150a5ffc05dc69f16022b6c6f240ab81560af41b781a706360c642fe829506fe2bcc05d80810c721db45cf8b051b362e766368036960f050c0a38efa95e7386c06240ab81760dbc18d8319057a2bcc05580db30b217f414a8afd0ed264e455340ab81b60dbc18d83190bfa0af414a80ab0c6a045c1bf4adb952e2b5c0918a8295172a2c56d8123153502ae1b7831b063217f415e829515fa2bcc583985901560c34069997715065d945ce4b9f87da0ffc3014b9dad823c2c7c7813f2e952e668188f5d027e3f4a583d62f0bf92c161f383f90c052bce1b782bd06360c642fe82950c720dfc08b80d706de0c6405d80db15ee0c6cb9e82bd052a17f431c837f033a61642bc8afd03820a742e9830d04ca2bcc1c780610ace0f041e286b301a609dcb608b050c060ffca0d86c708d61da45538ab7158e09347724b0587da1b1c5838aa716162c3455b8b05158e145433382b5049a54a257bc40507592bce1b7831b063217f415e82950c7202ec06b8afd01a6501c1e885b103a6076447b4a85ae7a6644ac084fa8ed35d9454140bb81ae036c1b7831b063217f4b6180bb039e07741a998590ed22e640f5808532f60eac8368af321be2a147af4af395ee2bcc5784b9986de0c6c18c85fd2bde0dbc18c876930b25b0c1a983ab03ba41b48258f0b150b00f49fe820f237902ee0d380ba8ed30dbc18c82bd063617f414a8afd0ed201fc5428a8295fb06ac3b8837e950b0dbc18d83190ed201fc2fe8295057a2a141bf87712ec92a161b7831b03565d923b4c36f06320c6c2fe8295150a06ac0d397650ed12a1615e837f0c7207ca3e1c3ed07ce07321b7c2bd2d561f0c15e836f052a0ddc0d381ab19122b5a3e1cafd057a0dbc14a837703562a141bc873f033a069c5cc84a70ce20bd45b988b10f862e72168c33505a12e760c5815702462a5a5ccc2bd06de0a541bb81a703562c3257ec2bd06de0a541bb81ab01b6069c57e4b7385ea5af2542c36f057a0a5481e83768ed306ac541436f8ed215e4b48876906de15e415e81f0928f251c4a4803486df1da46a8836f272e3ccc542808116e52e2e1f7965096e7069c062476996e61da46a8836f1f6a0a641328b8b248603045414b8b96e61da41b78fdf06f91da60d5876906f92dceb478b7306de659c5c58be3330e2f825c8c59103e12e2eb478c8932ce648c7da832906860dbc76a8d51057a2e2c5b98ba51722045c8f7822b06fa19943b9863903e22ee45f18b7117c22dfc0b08be49723) (ReplayFast.packedGroup 6 0x1aec3358cbd0e821f0c25289c505a25534603812118d9271640388b728ca132c286466b81b60dbc1868319193e097c5648cbb0d22059c17099670faa19ac0e08cb7180e0cd416880f12ecd1f0e06d836f061a0c6464f86bb159232ec33382e116e6229c91b82d1180e034ccbb47af98962bf45fd466b868a139c39c947b3319059e0b387af0ebe1dc439f80db15920dbc186831b05c21f0c3358897246e245c4e284a71b4a312469249c59af2344435f954d28ca0b4409084cb331a30c23e1cda1094e35d2335c1670f5e1dc41b780db06360af433587c3094e31e462d8d448f871dc46458c5b1ac919ae1b7831b0356036c3b8866b02ce1ebc3af836d0e7e0af40ee811f2d7215fc3e184a71a8a2ffc6b947c383ba1d7c3b8836f06da1cfc0d580db063630146bb466b8cd6199c6bb41678ee20dbc18c830d177a2e5c0b381f91751059e1b782e10e7e0db43b882bd06360c3418c8ac90ebe2ef45f98b9717ee2fd435d8167112e199ccb287c31706316c5e647c397da5ae20b3c3370d22097c91b891703f25534a328723175204842658607331a09145ba81c10396059c5c182b50ff11ebe3b8836f061a1ebc5de87af0f862eac3b8873f01b62b241b7831b05c22fcc5eb8bf5170619acb5e81f9115a2ea444d996532e25ae23d7c7c306de1cfc1708ad1138a32343388ac10d765af445688a7113648dc48b82d1181e1d7c3b8873f15920dbc17087af188e319c6d147afb2ca0dbc18d83190ee21d7c1b687af0e7e2b2415e82652d7215fc6ae847b18862964cb180771b025b940e8973a981f0dbc1708bab1582323435d873f138a19c4b5e88a7246e07e416888ad11362b443b88ac919e65ae42bf847b19c233946078ced07761384c414cf383f233ca560c9c5191a2b443e1875f0ee20dbc1b6873f15920c341708d1f0d3a5ffc0ec8ac09a3f349c33886b72a9622b444d8d231a3e5ae2646c77106de0c3418d8d250ee21cfc6469237122e31241b7831b0ebe1dc46d24c4986de0c6c17086bf05a25534a328121099666346244c8d938a2b443e1875f0ee20dbc1b6873f03562b2418d88971b4230161b7831b057a19acb5c857f1aca367c08f8bff80ee2b024e2c77106de036c18d8d770ee2036c1b7830d1a222b443b880db159235d435d836f06360c643b8875f06da1f0c3d7873f01b601e417086672d7a22b4453889b122e5ae46bc8a250afe0cdc3918d451ae6181c6cd89c495a31f0c3b880db17fe31e23e1cbab06de0c6415e80d701a62b443e1807f18091f0e0f787c3015a355a62dc08532c52ffe5d5836f03560c6415e811f15a22ffccb08c05979e355a5ffc36f05c20c6c1868ac915a231cc62d875f0e7e19c435d96bd114e48dc48b82d117fe32346028c67aa9a519409084cb33192ffe0d5847b17fe319c270850a97573794568c36f0ebe1dc41b681ab01b601e4345831906360af4c3a8501023e5a1456886530a8a4b342a54ad186de0c6c5cf8ad530ea034c06b80790d160af41328bab25ee2b442a24de586de034c06b875f0ee20db40d580db159201e4345831906360af408f8abb010201fc03887af158216cc6ae8e7f1756323e2a496bf074d2a0647d8a8095932b243b7940695930dbc06980db01ae01e4968868b2fe61a6418c831b057a130c564940723ce0db43ac87af1756350c0558d5719612bc64d08af1191d355e7858d51841e412a6a1ce1b09fa152a643d893206d2fe62658bad18112f965fc8f0a975b0d1439c4af18682662c3634a81871a0e4c1f395310a9516c61a2875906fd16be2e38bac8ac33ca436e8f2480f3036c1b78319057a158406b80d31502069c5788093015a0f9c03c8be50b5e16c4a3f8ee880f30dbc6438561063601e40554be580fe1f0c0f740ab9a862f1a03cca81034e0af408f82bd1502069c1b780791aa20dfc3b780ab1792158403f8be49aa30db42894d3d87d20f941a1834509fd2bc654081a701812a0606b836f063202946438af106362a0477781ab0ed12a061b7830d0632158457880d7190e0294069997915012e6e36e8b9a95032a0465cc1431dad321e03c80ab190d3226b5790ba990f425c8438c77ad5e412a5f5c21123d92f3e01f80a497931dc43204bc18422412a57cc1a717292bc657881a7012e0302578c56106de2bc45e481ab00f20c3406999772d8262545404af18ac22bc41b7831b0632158455a8bc10bb22be25e4c56115dd2f0603c80ab212d2bf635d82d12b4e2dca2d7c5610b5e2b268ba8ac88b5f1a042b0836f057a5a443578ac906da1db43ac807f00e22b042d74ac98d021a641b782bd04ca5a44357837306da047cbff81eb28bd158603c80ab06de0c6418d82bd0ac21a0435986af32c21dbc06b80a5179e02945644adb807654622b0cadb0ac2658403c836f06322f0455b4adb95b61584cb08bc915fa2faa5fcc217212d2fae03c80ab06de0c6406b80a521c2085c78f4bc980f22f060d5851295fb65841b7831b0ed12b6ecb0807901560dbc18c831b15b606ac06b80a515f92e9e5c98cc5094e32e257ecab70ed22de256dc56132c201e4055836f06320c6c06b80a515b62bf45bccea91e152bf6289876895b7144c55b4561b2c201e4055836f06320c6c15e8373023e035c04280770ac22adc0528bbb15931da478547df98ee2dfa2b0c36f06da1d7c3b885611582)) (q (ReplayFast.packedGroup 6 0x179470480731ce2603401b88ab1ada53b22f2d8cb1c05146e0b084f91ce2632c701841f31c238220b0c1610a3638241178993083216fc16d80050002081428fd1812bb5146e6e696af1325058628d8e3302c236ea28dcacf1c65146620a88e28a1b174c4c98e3289f3174c23cc9931c110e7e8f08d6c86df622c6d3416782ce38221b6d1872bb5059e6fa86332d5e39c20b0d8cd1b55048621a88410fee47aa06bc4f106a203fc39c865b08f1034e40d8017078e4e9c1f585cf074e0ea421f932e81770ce407587f880eb01d48ba8076815713a497640799a36048c61d407786de0c64cc1836f00ee048418c831b01b6059a03bc121017501d608b816106de01d409080790d160c6418d80db2baa0db41cf80d300ee01c405580d6873f253c50e8d5713490db61c6839307f215242a586391019034e06980db02420dbc03a95d502c20c6418d81678ed2035e6ab8ab681a701e415e80d301ae00d428d80db02c20dbc03a812115921a2c57c8081191e15e40b3863912c218dc98695d506da0c64186831b07d251a41cf97ff015637c46e88e811bc6085c09f8b92873f0c6418d829d03a20e7c27c8beb174d13e65e08b8f09f23ffc78f813f1f4113e627c8f6304622bc227ccaf10462321a1cfc319061a0c6c1cf90351ec243847eb813f16010e7e18c831b174e1f7c45891ed049a2e920b3c12115920dbc18d8773330a16ca0b0c0790d160dbc18c8093179e00fc056807107ce27146a1407d807a22fc1cf407580f21a2c15e80db01ae01f427181610a1a19042f780750a92323c1c696c700ee0dfc14a8345160e566431f83f50c6101d61b7830d063201e415e84e302c21ebc06980d701b601d40908ac90636194c32e83930cb2145c28d997918da14641a2851f00ee01c402e95fb09f2059c5e58b81161e3d9a0b3c4c302ce19aa28fc36f063604842618035129e2874463916f12ce2e6228cc2652ffe4c7c0ed450d8bca14620b0c2bd00f205841bf82953265058615e836f061a01e4069807d01ae0c64564812100ea036c271837f32f20d0c19489610a1a13e4463999111f602b401a80710af20c6c18c830d0f860582286c265057a0dbc186807901a601f406b831b0632048406d859906fe0a64cbc834312c21614261868b0a1a147c038805d014a620c3e18ba718122e623e1c5990636130c0558d568cd7130c5d38bf91731147e28f8aaf0daa4a6c01a83f5012628741e08d571732620c5fc450d81b609944a7850d00e2147c55780350b5f1b5494d450d898602945c981678ed2355a03ec2bd00f2034c06b80db00ea0484564868b06de0c64186831b04ca130c1bf8299052a0d0c1a2834115025b04558807d0f5e059c03b805d23f235745428bde82cf0a544d1407d852a0a6403e8077115901f62d985171a8601f42a583a707ca0fac060862d2c9e3bca03ec5af1de60304b27407580f21a2c1b7831906360af4132807d00fe021403a87c301b614340698167074e19ac2c589b50a961804c998aae936b048406d8ac90cba2e34c84466bb12e0e020b3c50d0f8601d403e89b4824301e4345836f06320c6c15e82650356036c0b3812101ae034c286866b15e601d43e1996b136b0fb41bf89a385322a04456d93300691f0e14a837e8cd719ac03c812101a6035c15e8c5b01b61a2c1fe83f707d207341d3854b0ca6146cbff98ef325119ae1b7831b063206ac06d82bd00f2059c090850d0f86144a286c59b06fe0a540f8412182ce06ac06d807906de0c6c4d188ad136a06ac0b3866b02420dbc18c830d01ae329c052850d116229ee24e9468936b0af40d581671346036c03c868b06de0c64186831b04ca035cbae8ca7023e2e7c56a9875035631b44da84912aaa131c93796490a960e04a2f865d2c9e4a1469e49b5835614424d1c1670356036c03c868b06de0c6418d82bd1346658c03b89b50a261444c3a8ad5173e1244aaa854b0726271628d96e4936b5d64cb584090a25268e1b78319063601e43458ac90356036c4d181670a25268ec3a91f52d0a60541c048b197ca625465c8eee915b144c28885ef31c520361c683e70c02152a3e1d8752d091ebe27e8e1b070119ae15e81ab02ce138c3358ba332c229ea335c12102ce2b241b7830d06360af433581f914f919ae0d5996106fe0d14335824d16f919ae82a997317a104861b78319024229e4cb08b8e89c70d041bf412186de0c6418d8121157e6584659412182ce2b241b783190242035c6538abc824304840d5836f06320c3415e84e3194a312c3358961195119ae1b7830d063226644cd867100f20b843a086b72a9622b444d96b9193a15fc23d8ca31942366c1dd959889c7048433884a706de0c6418682e1057a1aec2718c530cd631543a087af2a96229c91b891718cd19ae0d5896089c71aec12f86910ce2129c0b381ab01b601e41b7831906360b8415a866b066a0b44404880d11622dcc37687410ba61f0ccb387d503821fec07889a31982138c65747c382ce06ac06d807906de0c6418d8ccd136a32d4288851332da61d424895552c9119ae0b3836f06320b8415e89c50cd61f0a4e2c16703560af41a2837e89c7144c288987509c6136c26395550bde59223e1c1ab244e302a335c6bb03561d04aa588a7122e519426585108243059c0d580db15920dbc18c830d05c2313465d8c9f056a) (q (ReplayFast.packedGroup 6 0x2d6c61b8cd118f92cce30d8d550aee0e3c21387c788021a3e2fb863c89d30d143ae8cf324460df40d381a125c60de415181ad24321ce47f887370996557430d8ce709d2345c59d85f124163e6463e8d8d0d1e1f1c17a82ef17651f1e83390630dba3ec461b812317b91a3e5f88c4519e234445b344e9868a1d746799223242a0df40d381a125c63fc439b8ce70e720de415181ad24321a3c27485f124223432274c60718ba13a46088c1b182e224c43787ef2c5113a667c81c50d2a181c12e84e901d63454669889306724f3a274c1c50d2a181c5a28b331242224c19c919f10e613a440180f116811a3e1a2875d19e6488c90a837d034e06847f8873719ce181c39c84cb06f20a8c14581ad0316486434d816117ce2dfc11285f10d1e4a6c8cf84e90f8d1a3e39c873719ce17d42f8818b0c0e2f9c265868f0c0e1f1c0558bee8f8f071459b833504be1a545ac80eb05061f1c0b7812317b52fbea1a9254966f071434a889310e6589c07580f117de2cda673c0a30bee08a25f7c89310de1fbc33b827096ff32045bf8b2f18b2071c4524be798022d8c6098c3b0cda2dc461a82ed0be2482c8339063187a09bc36e87f50f822d960ac809704512d8e449886f0fde304c33b826f05da2dc259dc7370c361ce4aae84cb1fe2345c61b8c7d16762d946cc8b6319d634445f34b65866a097c6738cef17de2d940e182ed0246650c0758ddf2329339e5ad8cd197ba22940e18ce6967733446838bb3167634460e188a499e70ae418c837899db137c5d64ccd8ce60c1cc894cbd8b320f3a49fc93f2ec132ee31381d70c5932e6c378573072600d2321c5c70c66189a299c45508ba4b6a16dc6390dde17ea102c21d045e0b6c2df8005000208148c091c88a5f14bc3218532996f08bc8224cb38a4e00da5ddcbeb17763c42657d4e9275532a6b4c8436994b16fc9274389807a0e24b0c487b8a4e21ea651c03d2c312bc657898749943116c5cf98ac993f623cb3a4c9d9b1e36443a38d349933141cb4b4c71a84218e46384b0b8366402435843fd961a2c2c3a38ae284d3100cb63845308b25bfc02e83c900860fc41fe8495077a09a4a6c8662991f186c3bb4c8da3825b64af94c8b91865862643c40300860f34acd83a70a6e14fc22992f72cbe1312638d5cb2a1931b68c385b90ffe00348d543bd8d3e1a741de4c67a90a17ea62dc6d729393156b0c9189235531462018493092a4cbc1d2845907e20fec97b855f0a4200941e04c4d9082312e105988e98934bdc22992b52aa9311e38186390bf9310e1458287030d30c6024840308b64932607d4b93241302e248850124ae12fa604c38d2c91301e09387fe980b00ecb924bff87a6284a5fdc68508c12fe637786fb25351bde37b870925352fde2438bf38dba12a25f6c40d33252f9601e870d2d0a17ec105941e89d713acb0a4bd7838e182c4484bd1866a39140b787c710152f2e1a181869783070c12881e48c271c7c995861307c2153c26a846330852ef616f832097571244b4b4ba7883263225d1c4192e0a10c45ccc00127652e5e049840726e9147e2dc8419042e08f491780050002147ca4b479f843a513443b8881230e1e7c8d580012c312e4e00098fe971f125c93f948b030d136626c822d0e3618b25c0c05d079602325bac0431f552c3ea8493e6960f111427484a296031aec1684afd9b6a1e8a57cc821108622aa579d583030d2bc61fd944928d92b46280993e959f078cb2a4ac983e631ba560c0610ada0f0255fc48727920c042544abda65a11fc96b4ab1809a56843d091aa90fb544c43e4aaf8426238a554c5bf042a4baa25cc45909712a169bf93eb10392a0610798f527f9175e2448147070e10c442092f3109e20cc04e85d72eb529f601e8147091252f250ec217200927162158635254112f612e832f232a1d4225ac4bd096926d615889a5831e31c24d1c2c50d59259e162876f31f5253e1a292ec918f10246f4988d320523161a6977a8ea319cc3a848bf8cfe5bca458c043039a498a13ec2af0fea1fbc3c3881504fa043a0f3c6772c02079a456c43f171920f6ca092210c0120ee22593828fbf0884386987c8f870f84ac847698ed2016c02c97da8ed3022404581eb02391af64c98e548cd712ec230465f8b72109441e4653a81620a22f7c0bf120113e604b822682c313e47388161042237d22f2c57d006d146e93292768a1b199c99887410fb22284b5c44d1846e1094b2b439f809a595a05bc4170b7221dc41d860d11021fac8c38237254a46ac05b82592cd60cc4ac784d12d2a1af4ad84267882e16e43069187046e4a948d580b704b259ac35b83312b1e1344b4a95b082cf1454437885f0a610586704807302c2264c2e9863d1bea059cae982672e5a53044c9426782c2264c2e9863d04ce09941158dfb05fa1d9c64c416782ce389c4c980731bf60dbc36b98572f490dbe133826506e60c820b3ce271c22264c2dc98572ed9058627c8e7102ce058401b41f5a32e23148e441618a1a369c0b0850d02ce0dbc28d8285052207d40f1865f0c9e15141cf8aa88a3736ac71991dd23c238aa1b7cdf506de635402585ef236238221b7c285052207d41b7864f0cbe151428d809307a635b41c78c510142490402585e50bdf63746d645e5abae46eca7c8e548a3745dc6b68c6a8a1b146c0b081670a1a) (ReplayFast.packedGroup 6 0x35ac1bb826f2e621fcc39f87d71ace05bc5e08d6119c618740eb8cb50bea18f20ebcd690b0233f46b38cc702de358415a866904de1fcc3eb8bc119c618740eb87ef102a094cc5281e904f601940c5810916a257e4122437785f22f4a13fc2b906320dda13dc1c319c609ec13f8cc706c635ac17182f71a1e18bc65a44db8382070c4628ce288eb03d40cd8b9486670ce461742738cfa5fca0b7c2ad0a2a071433b826f0fda1fcc43688690fae224c2ac852d03ca2f042dc841d04a64c6cbaf85de82732014b5040efa94e59d2055c12317a101e6014801901b901861a2875d19e603bc170831d027213a405581ad0d1e01845918b7117c62ec49078ba505520cd4075825f08ea1fb43f7891f17ba186cb948be10d2208e43c2406181de02ac1b881ad09d204e412f83450eba1a3c18e830f05c233cc34d816101c205bc5958c13187a483c15484750d7630343f687ef066648dc72298fb00f211fc619827301d20a8461380e1087e4a1403084ef21f656cc95781da84e71a443c28c27038613bc600416f868a1d743478cf301de038422580ab035a062c09c831d05c20cd4091827316c2341452380eb09b61efc3e2880902ae05bc1688423090e1b04a8a44db85521fc413799430cda36245db8d9484e704e409183450eba1a3c67980ef015606b41708b0110121fc426d8b390ce609ca26dc7f102721aec19a83450eba33cc07782e101560dc40d6818b04be03ac5e884cb175a3554bde86490c4211d467f8ccf038e03643578d0288eb0aa4b59424b8246092a055c3450eba1a3c0778cf30182024c11080a1014618f4055847509b6253a055c75d01de0304110834519e604e427480a10146190431e86210c36181c049837f058a0b04151828b0d1e17dc2cc80ab0c2e253c2658b3b0c3e1ce459b8c7b165e11fc64047399b0e2d6423f8d7a8c3f30d45b18c008c2f0d143ae868f08eb467c01880dc8157185c055919f267211d22fbc75d0c7a024c1a2837f05821a3c2fb80ab233e009c04680c28bef1d741a2837f058a1a3c5a644e989d206841a2875d06fe250c145868f01de33cc30f873909da17dc5a2919e8d9719dcc85461f8c3e185c39889e3030513a61a2875d0d1e33cc39b8b4509d104e6365813903420d143ae837f05161a3c077830f0f8e231c0c349e3a55217de05185f7044d231e09c80ef061e139c39889e709d11f1e39c84e709e22d0c23f8d128d970d143ae813903420dfc16280ef061e1b2c39c84e71a351b2e07783450eba04e40d0837f058a0c3c4f5828b09d21cc40c344e98d961b340d083450eba0dfc4a197bd09e61f1a09cc0ef063a0c3c17083450eba33cc09c88c709d233ec60d8bbf1a520974154818d01d65acc3f687f50f0e043c032920f19b2247c690861b0c7a088405f491f8d2a2792274c8c7068a1d74077830f19e60b144b081ad123e278c33286490cfa3fc439b8607182a33e41628961035a03bc18782e109d22c9459987ed10da22440e38cd296670aa41374b258eba15e48e944e98552097434a8cd504de071c27449e38eba248616286ae923f0b143ae83450d5e192439b861b1a2d231e3ae80ef061e0d143478139168e1acc59f44f7858a63ea09cc3450eba1a3c077830f19e604e47f887370c36231c0d68b4305c20adc27b8920918f0d143ae868f02721cdc30d8ff10e7203bc18782e119e60dfc15182c1123e2484676924b118e11fc4f1492199f219b412e869104de1fb44908c5f17fa315c4f2c1c701752486336826f0fda097434889211832335c0e180ba924319b413787ed04ba1a4460a81c50176334a48fc921123e2d0c463c6173206028c060468f834e466a09cc0ef061e0d143ae8cf302720aac15b8b34827303bc18783450eba04e40d6924b0d1e24842898511118e1cc431e468f88fe144c28884df0e62278c463863c827303bc18789e5027213de68684ef810657ba09cc6cb0d9a196434880ef061e0b841a2875d19e604e468b8cf9182a2d0c599825d0cda07040eb826f19a613a605d87ec827303bc1878c150d961b3434880ef063a0c3c17083450eba33cc67c8c5d13ce2d0c68e825d038a5acc23f87ed1a2602ec66986212f7a18f427785f7080103be1a2875d19e6082c1a9837d06f2488c0d681a703420a8c97184e90d862d0434a80ef182a33e45dc8c5d1686347412e81c5060e5acc82187ed0176416c93a825881df2d0427486cb0d9a0d143ae8cf3244648541be81a703424b8c1bc82a3035a486407781392f7a187c6738a43080104e636186b50316132c39886950c7a18fc2e985f10af204e45c28b7717d22ed459281c50a2a19dc5d9886b0a5904e609c8c3b00f22d7c125c0eb17a104e617a82ed1a1103be5a083450eba488c679921506f20a2427486cd0d961b0c35a865b06fa069c0d0828b035a2d6cbde868f09964b8c09c818b09ee13bc1258b6716462cf48218b2b20b6048c5e88fb701de61aa59ec2f505da2cf25b3cb6716fd2ece075962696ff11fc5ec4b6796ce229423f8c3296cf07140e38c5889ef13dc200838f25092d6e36586cd0c3e339c2008b458062007c06e4b41868a1d7490a8379051213a432c86cd0d962ccc1be81ad1682187c6738a3d08012d061a2875d2432488c1be81ad034e06841bc921525c60a2427486590d9a1b2c5998d172f7a132c1258b3b9b1a)))) (q (q (ReplayFast.packedGroup 6 0xbbc4d9413580ee3fdc402838f210a04d4286863d0c0e190403b807307ee0f9c1c9801f0722104c2198841107e1f7440f9187113e419c0c88c9504162484b2f84c70896579c1cd492187f20fbc41ac69d05320a7434d925c832304d428686410c7a181c2098433107e209c423921b07ce007c0c88835015a229c105806104b208b4c0b8b8a83230f9c00f80a700ee030c4d2892112f601fc49281912ccd24862098433107e461c49049a58a1a01dc09a8641082610cc41f91870b4e144c4c0892184a2463244fc07705c20d641be883593e248442d3858f0b4627e44bc89fb1402227c449450d80ee386c833837d06b214344a2814f213514364908413026a10cc423921b1082207c03b8e1b06fa419c1ac89f107ee0f9c1c6801f071e02b44a2820b0bea588412c8a03098e1efc183844b25c62744b0e9407079e281450085790a1904d609a89431c3620d24a1c0771fed04d603b81352d5e410209aca1300ee20d448280c3010224ac1f3801f006202b44aa818d032625ac4ff830f015e04d241ac07720ce0df41ac89fe80ef201403b838f106a250c05c9091210a468c7574943a0aa250c1c78f5b31b63d3a41ac9431e2a2014848883500ee0fe400f83ef006202e44908055134a3abc49c90af006e18ccb46878d2961269603b80b9212241544d296af1da5269649088052f6e424241ad055106a4e3c8c3883f2a7a424241ac42520aa250c03b88352596461c41f84331d9e02e47ad4943924220148488943134926d6b2f84c6934b107c4ac49439286007c018937a934761dcab04943812e436c03b4921871e4212463c20f3021231601c93fe80ef01dc82a48a787ce21d203bc3e710ea01da429c465146501de03b8f14906b0f9c1c78f4f274a3b1203bc07710270e341c783d111dd01de37c88ef00ee24242d1890480ef23bc37c88051026021446b8391071e57ec47a81150af220d410c82532e6223ac03b88e0906b11ec9294813803e009cb328904900b0e3483b47f5871e0e341e747d783c62ac23e3ca0911f624923e2c38d003e0e4401881172c811efe4a289df05ea280a1ecc00f00161ecc8c383d88f0b017402c9284815f0a2c057476380ba61b23aed53d107e461c3a8c23d2b691ce611b8f628d83025424b939e8d5f00c409b465d82ea5572327d45b032d187e07097f501b90f660ae83d88c2f11cc70e92848bef121c42945f389124f1a2acc7631345151611790c289f3419c10c905489df0a542b992248753303c20283a889b71a8c6a744d1852a1cb42b844758846121c9cd4411843a134411b8001237d0dde1e393a685f31fdc42782cb8dba60ec9ce42c78582258213ec7410d6e552a13dc0b72f4907a64e587471391079eb07883483af110423041cf81ea0d44273818321da5d7428740f781ee03d427f416f8ce609bca978cbe823f07a449086650d0219f467e8d5b02de0b2c0e78d2f03ae31d413e91c50af2359c2c68d610d2a071416384e319c60a9c12e827103ce1fb4032827b023d0b1e0d38afa83af075c13ec1cf03d234ba0ebd6b11acd073e33e8d5b0d0233f433d8d6b054a0bec76d816f039e47140eb8c750b4a359a0ebc7ed10da075c617816f039e471433d8d6b0d0233f4152867d1ab619346b3858d1ac21a54b1281c5075e12f4afd80f11a95075e0b781cf238a15e43408cfd054a0b2c33e8d5b0c9e1a6407a81d7023e019413e82c718e909f626d81e683af066c57d41cf9aa61dac6b3418581fe62220b7c6810cfe03820a9c2a50ea1048617c8d531ad234bc0908d6b02a633f46b387470cce2f4c15881850d4a05bc5a8848108fe351c6a5868d264e10fc61789b5102648dc5808d0f0626419c0e7828b05764f3494285050a022bec23098910185073e0e794c31ab505be2bc8667057a073c6ad868b0be205bca61854501b6229c189865d1a8e48dc687855906ee30ba0e7d6bb0af631d46b081cf172106163a3866717a60ac444c88a110ce480c4d28c2f030a2d4406d8d47094e552c5b986b51a1e0c4ca2941858e8e0ac44509203134a1044617416f857a036ca618d470626129c5b98d0e82a735a469781211ad61d1c17c82b1030a35a417c8bd3024235ac6b38d2f0e8e199c158857902a630bc0b78d5b04de1fbc40a81d718ea0b1c0f98b5100ca064c13e41d7856215fc6b0946119c609440eb416f84da35a46978d5302de31d41638b510823120423f84ef1a8d0b1e163847515f5054e6b482f917a604846b58d2f0e8e199c1588fa3136904866b38bd305f2354c3b285f50242054c6a384bb0d0a57948728d0f0a261ad46b48cfd0cda354c69782b104de1fb491b82d115f6068c61741539ad234bc6a982f917a6104418b8d0f024233f43368bd3056209bc3fa87c10bea1d942f98c2f031e048c27c81528be711ec6a5848116a2067cbcc4559890211ec5a88d4b09c245ba208cd691a5e354c17c812119fa19b4158826f0fea1f042fa876520ce17dc252904306c22d92090c5f50eca1b5c1058a1b14321a1c18f87110be6418c36284110242416a17ccd531a5e0b842ac8d6b17a60b9c17c8d0f19fa1b243438d670eca48322fbc765242515661808bd289df4c9c6a544e9863e292a1bbc2e1063e2f4c5808d6a8667010497c427b81d203d419987f883d31db46b341d7865a0d920b7ccfd1ad2160433482b5198e) (q (ReplayFast.packedGroup 6 0x93e2b7824f12ea0e344c5863305d509563a3874514de17d4534424f815215bc03b8255049e26ec2c585451671162e03b858b139a1a6c37b8161138d162e3a289c70b4a2722127c255015215bc03b83f9071a0fbc2c588af049e1a642d286f70c5a38ac1188e5a849f0e4c1c6838f049e27fc50281610c6643cc37b89fb0c163972457c5d3071a1a6c35e86f6849f0e34457874514c605842fa86f7049e26c2457c38d14d205842fa86f7136e093e1278e2c8b1715bc1c6858b05d5223e03b8a310e8e1d0ca678a6c8ddb01dc5018a010e822814a6789f684ab02a42b7807704aa167e2a289a50b4e28622a2c3f907ce16942cf85fa8a1b0e344dd82eb847a151212ac0770ade02a428683e707260e341c782eb25c6223cc9493a513c609544ff89bb140a18cc87985450c1627ea175c0770ade02a428683e7003e02b452585f50dda37bc17546ed871a42c411789c68a1b0fdc1c6803104462d0c37688af133e26c43a289a7136e4b8c8bf899b027a64da20ec25521620d84805425586b60d747fc41cb817e2d02054c56f00ee0fe41fb83e7072202a4160850d03960de414c828f068a0cfc36a922b0bf6169c2d28b3e839715bc054850d115e082c1a983f7071a0e0c018838f061e04ec82290691f12072c2c590750462171420e8255137224ec60387e283970d040e582428b170fe41f383ef0c6618ac2c585fa915f0fe41f386010b362c12286c0a9058215bc28683790e6f1c341c6801f13ca09ac37b46ed87f20f9c2d2859f0bfd143614782990dee0b0414a834506fa0d04376850d07ce07bc9d282228a1b14344d746ed87260e341c786330bea43cc37689a9136e265430585448ddb0b04286c3e7071a007c0f793cb168502a61c686ed0152262c0b090451c021bdc286837881531bb414682850dee0df44c583e7071a007c2fa8973168602a40d689808ddb15bc03b898f131618cc376898d0e8226444c083450e6e1ceca6786b50d9e132c26f895f12ee25fc07888af058611fc48c48af868a25841bc818b05c202ac49b46ed8ade262c319898f07a6174c1fc83e7071a16342cb82c5130a180c4c185150cde14ac43488af0dda0de4be492190a1a25d44c8860b21851bb616282e1061e24dc4bb86bb0dda129cc7d897c964711ec4f94a318e8e290a511c6210c7d275e295886b0f1209ba2b7c3d3006d15660a393e08a1b0d04117897487a70e4c1c7857907a62c8c28685590bea15bc4eb8a230b02283c916897a8adf0e4c1c6838f14b626c42b7922d0c3a26344e4824d2089288e59185590bea05841e9857907260e3c4eb858114461a6c37b8a3116bf186c2b74a3187ce0e3400f8985135207cc5a180830151288e0b0807714621d145118b5f130a2d845c5863e96c30b04be64b5f87260e3c34e85730dee295e14491d894630e4c1c78a5f245a2642511c393071e27ec916897893af17b40b0807707260e3c527869d0ade15cc30d86f705120a5452b83790e8a27e22acc38f0af20e4c1e98b230a1a15644eb856f0c3601dc1c683cf167d275e1c6838f14b616045278cbd141d15662868b2307a615e403b855914b6291c52e89850e820b0452f8a3d12c206b447f455987260e3c2b78393071e48b430d898d131e1d044c8450d8af20e4c1c7850d0ae60a24487450d8af2223434c8b2302c20f4c1c689d7144617d433d86f71352156428689fa944715e41e9807714ba288c52f874323a627ea511c3d30af20e441c78a3d238a5b644948a2308fa28c45a8c4df08e113be1fc839307de0e3c2774b3d83560372591c57907a60e4c1c78a590ae60a245918b3c964b2c9453143d387a615e41fc83e732922d425adc57d13152d461e98b3d94c61a8c03b48fd8d361b0c94d43d38af22cf40f983d316a22cd404188fd0af624225acc3f907de0b1c16084e30c612d46b588b3d87a615e41c6838f167a15f41e78a0c967b15e41c6838f079e25ea286c2f720ad0f4e2bc8b3d166e143459e8579166e0e4c1c6801f00620e3c2a4868b0d122d645a883d30102038a5acc0770d4626325a8c57f14292d1e1c6838f01060f4a5a1d84f1e092d0648689090e8e23aa59ec57903e62cf491485ed0a9e01dc5a086f90106285450b874713e2282c0d682c6968315e41fc83ef246a18c259fca15142e1d0450d4b3d8af218fa59dc38d071e394c2a88e5c967307a44dd4ab19562263a286c50d11ad2cde1c9838d0cfa152259aca0d0af62852599c1f913912cbe5318a59164b15fc4c54b2387f20f9c8f986ad0cfa17ea523ca4714b92bee4d889a90afe25ca558c9790e8e2632523ca5b0e8e27ea50cc9f1142a1d1c50b49e5871a38024f1c38d20ad273e01c927725e64ada4d2ca6714c61d1c4ff492194d21d14531489f94d21d0c53348058b3a284a09ac1471f5901de4908805113e04d403b9055018a083c46d491b883e0812402d055100a248444f801f0062083c4d088db24a60204225891b01c61204a0389b0928700cc00f8027006223da490c1351e29227e09a8f15071e227c897820b00de201244fc94304162014aee8795230e00f4a2894b702b61abca718fd08d5f0fdc357450d8afe24221cdc05528390bce01c90b285db052c93d4135826a4242175c9df128a1efc1768a4b13a104d609a9054832306444cb89dd05e6273a0c8c19113360c144f6419185d6) (ReplayFast.packedGroup 6 0x1dc1fb83e7003e00c44ad84c70e8e255c12ac8bf2149093e335824f04aa0f9c00f81ad014e00b41c684ef0ae5236e23e8a32914f298c534874114cd093e1278a4084ab19ac1278255063221ae00f803101ba06ac5204805815a09ca335c24f003e00c41be8255063214bc1fc838d07de0d041a2862d0cd50956127802d07ce007c0568bbb135d093e1f3801f100a093c056416f934e26044e089d502de2922127c86b100a229c057837d04aa093c016807707ee0e441f7838f063a0184286863d11b60dfc1a197e90a21236e18e806107f20fbc1448287048618c42c78b3e914b048c0c68f72900b21ac016825506fa01dc4528319063a030440248a59232030446d425590d60b14271824f0b1a168c1c685b117160952435c8a5114e093c43585a3035a282a452c8a5005a089a452c24f10d6168c016888d12322682435c02d10d622344528919871a09ca452c8db035a269a446c3e7003e02b2435c02d044a062c016838d20e601dc18c830f063a21ac0d681a51212233c48688e511c2234c36e82ab02463332435c31d0a1a01844538226849f00b4320824e900b007c0188909121a1d0448886f781ba0b0c4b0467789ce43b230ec393071e2d7a2b9c22911b5093e482802d071a0e3c127837d0c8215cc05c8bfe8ae7093c2b9802d045115ce0168641049e00b41f3838d003e26bc05684ef9e563c64860821f21610f4e1c6907286af0e341c0424f86ae093c01b838d07a618742b9837f09c613bc335c2eb138d15ce1c9838f05120b042b98b2e8c3b00b432043d3911a0b148f98325067e0dfa1abc02d00620c7418c801f0c82299c06e8077238a1a3c53183450e8229a2127c1ad005a093a139d89d20e5093e3208a40805b0f4c016803681530ae406e402d805a18cc123824f015200b4319835700ee0e3417589cb13921d044e689c1068a5ef426f89bf0c3a09cc1bf461d858614ee23f891c8a5f4bec1bf450d948629343a08a48849725a44a889e70496249a139c38d048e0bac46f81ad1381095617589bc849f00b4319816104aa093c1c68e0120d641d437b90572a7a5f0442340a9805a18cc0b0835704aa0e3434c82c5015217d437b97c920ae0bac1068994815300b434c8161003e00c4054929b0cfe1a0407240a9805a0d5c13983f907ce180c31983f7071a02a418786d500c2091c17588de81530b141fc83f7243263e41bc402d87f20f9c01685fb0a760d5c12a839101521874286852f24551436520850d06fa47bc0d58b448c3b174c1c686bc8a5f0fe41c683ef05320a74ad18e5d048a08c44e3450d87f20f9c300830f063229041fb801f00621b541a28b3d06fd09c64958481144902a61ab82c305722d12016c3e7071a007c01680a9051a0a1437b89af015a2d0a054c35704aa02a41c689af049a271c6ff8e010dee5f22016c3572d520d5c18e8a57015207742fc83d30ba60e4c1f7838f0b5a00b42bb94c706825f2467982a313b2294433b852f10d61e24138402d815207742fc950f06ae0c741fc83e70726007c01683ef00620d143618cf306f20a1416192ef2782038a233c393071e18746ce4357849e27fc12783d3006e18cc123850c85cb048c7d64255871a4112127c38d208a01dc1278361071a3f9a127c2e50152094c127807706ae227c12a858b0b46119a295ca490e862932233ca170e86286a1abc2e5049e0d4c03b83f907ce0d5c2fd880513490d5e12782e5015218cc335807706b60d4c1ab890d1492068c452435785ca02a412786330cd6165c2c6807706ae094415683d30ba60e441c78919138228f451d8ff10d2a071433785150d6a1b3c29589e710ca097c43687f90f1658940748467250a28ba48cc24f05ca02a4319866b00ee0d6c1a994cf114b501c1fb838d006204dc82b917b064119ae03b836106b609441a98393071e2ce48b98ff12d3e291c35a86cf099607143358a310e8e223c26f89eb12da28d407880ab12ad19ae535890d13da29240d181a912b625bc452892e85cb01dc0548251049e0d4c172866b1672288c4d2473794622922335d1c5111a5b64274c01f0062038a172c0770152094c127801f006209542c5888d2db24714071424f87a601dc1c6824f1cb2395c85f86f706b643e2127c0a900ee0e3412784e904ca1a1c335873725361b0c364891904a642c417289eb0e8a27ba48cc255136217d453142558e8a09544db47379c5a0d6c727466b84ca0d4c0ee838d07de0c7c37b869d05320a7434d8e2d0c86094c12292e489d31cdc03b838d09d219ac82b48af8cae10e2335c07707f20f9c1c9838d005a0fbc1ad8e2d25de18be1c6839117f615be00f803101c9151623d8a2e89d338ac1ad8e4c81531514054824f8cf61a641fc83e707260e3400f8391005a0fbc01890b5280e392414292ef2f1902a60548545049e15bc1e985d307f20f9c1c9838d07220e3c33588af049245cc1a785ff0b5a550c31784e91232290426f8a3308f6167c512491994a6296c4f589db0a2a0a94171867713ad22be03b856f015219ac4578919131a169c50a49198e8a26442d38a1a915f0fe41f385ff04aa298a335c0a90a8a01dc2f689210a8a15bc2e9838d07221a6c36186bd245502a6054856f12f227fc2d389f08b3f1a143354545815215bc03b859f0a89162e536874314d51516054856f00ee2ac44c585a312f5))) (q (ReplayFast.packedGroup 6 0x26941c6838f069627b423f847b07a20f3c4978a2900ca163c2d380db148e2ac409c89dc84ab269430386210c362ce4523824f838e22420f4c07706a6054c50c815300ee0d4c4d2838d071e32f20a9c12902a6285c2ce87f482a704a40a98a668383007c018825482a704a40a985a3142d054e0948a6f02a6297450b891314aa17944c741538b1a187209cc57d038a0b8c365412980ee04e40e081e902a614ac5208ff10c9204a4172415383d204e40e08273049e054c48c8467143624547f886490d6a1b3cb79812912f6281c50689251412278450782ad038a19c407686970876097c195919882a7093c03b8393071e227c5128a51122a45cc3388a1314662964489869708762d6c28a940713b209740a987ed0fe61e2c43486d90a59093e03b867d2de60a9444f8a251256245446d41e98272070403b824f065a09cc19781e9113e246450d41e987f20fbc1c789150cee533c0f486b506c60d3c8fd82a50c550d8e1f787f51232164cb69434f8c0e284c4bd8a07141a28244f0861b0ce210ec12f8baf141d0cbe4898a1b03d219240948a12865b0cb403b424f8272070403b824f065b14ac52096b105cb0cb417282a514750cb652085a314150b964c0861d0bca28f2139c38d072219fc2778460849f04e41278272854b165c59b4273838201dc44f89c712d62454519869701e2284c489898b280e0ab40e184bd13b1093e09c81c1123225220fbc393071e283c879897a838301dc3a3895682b3056430d8621148e071c59c4159838201dc1c9838f0aee291c0e381c516722ac41a792b8827301dc3a38353003e00c418081f7134a1cdc15e856f049e0374496942701be162c0c989eb065604e44b6835109ce35540ac4139871a0e440918139094a1182127c07703ee1cdc15e856f06a626941808747071e093c4b6818f05ca0cbc06d972b13b609cc51a825d054a5acc4f5869701e21fb43f786cf0ff220547f8836304662ce2172c18f0602007c01880e5144e162c25389eb0656048c09c41f7803e00c40fb88bf03f3501c07241f7803e00c48524159948e07dc34a80770e6e0af42b78353134a112c1808747005a0e4c1c884a508ba47c44f5825f065609cc06d892d055e064c09c812312da223c9938621146a2ce407681c705061f040ac81f924a509ce180801f0062276c06e82a52d661fb491b8b0112da093e1a8819f1b2d07de34a8077057a1cdc1a989a50e8e0e341c8846103ee1a346ac8ff113b628d459c825d054a5acc19681c70fda1fe4078896d03d30d44b68412788fa2822016c127005a007c01881cb81ca22fc06e4127a80e00b6127802d00ee049c13986411349049e127807704e6072c5008a030e8228144fb856f22f615cc12781cb00ee09cc5018a0113ee1d04502856f005a0e344d290730dba1b6436f838f13be07a44b186ed01ae186c4fa89fb024e0b941914127871a0e0c1c78fad21ea416c09383b12dd50b962b9824f04e6072c501807714021d04502802d071a41cc36f86d90dba27dc2b781e912c6139c01683e7003e14440d180a7044d07a64ef83f707ce0e3409182d11f5a3ef44058321098e1f040ab818d01b6248a0e5c07704e615cc1f3801f0e6e0af42b781cb014e45ec0f48737071a0b940d1841c83d301dc13982bd0ae61cdc2b781cb07ce007c8bd824f134a029c016863d0c42186c5238607012e15e4170893b0d6a1cc40f481a30a2107a60f481c7071a41cc4a0836104a22484448886f0f7a201c0ac86dd13da0b444b74941871a0e0c1c78f9b217a42dc2df80552a8124ee127832100ee269434d816104ee4a6a0e5c07704e61cdc15e856f22f624ec139824f0642072a49dc07704e61cdc15e856f049e00b42c581cb0c5f089c19141cb8ae601dc1398737057a15bc12789a5071a007c01382e5083a067c0d1966503950b961c6862f0e8e27ac172896c8c5f0e344f682e512dd162e1c9839122f209dc8f8456f87ee00c409d8677026d0af62c587470e8a29ba139c56f0c5e00b4127807707ce0e3400f82bd0e2a0c7c49d80ad04e61d144cf42bd8d0e00c41f3838d003e0af44fb84bb01be4e5418f8805133d24f62df9393255924d60d488ea857b099434388fd0062007c3a289350976037c15e91ef1277099434388fd07ce0e3400f831f015a09cc4db462f849e01dc00f803101ca1a1431784bb13ee24d4520869b0d86058494d49378d0a0e341c884608e235bdc87642e585ce0b922b7c01f0062290c2b784bb01ca290c25d802d003e00c449b80de8d931a1c36483150e2124de15e868723de0f9c1c6801f126d15be1c6839117f600b438a83e7071a007c2b78937863e02b413989b0926b29343a28a4292430e344d28ab1124229543a38a529243166c1c0491d941a24661c6838f0b460f3a48ac391071e2d42335c68b0a9515ce33589570ae6501c49e457392a2007c018826d01ba19ac4ab8573005a01dc1c6876112b641cc36e906c8cd715cc1278945005a01dc3a3874512b625444ae954f0d0a252c24089150a2625440d488ce8ae7093c4a2807707ee0e4c1c68391006213bc2b989570e8a25444ae895509761a6c8bf86c302c2252c09b89352cbe4a6c8bc8687128224f41718fad0902057448a88cf0352402a2b9c951049e25142778761122a12ec4a583f707ce0e441c7985105164a1423e894c89df) (q (ReplayFast.packedGroup 6 0x1dc06c80a90a1a2904055834500c22584144995306fa0b8415c82a301d20b1c1c9838f069615dc0ac80f1930205bc2bf8a3c81d302ac03b80d9015214341a28a4100c2007c0188cf30ded02a607880ab00c202a416184e301d20e3c5a9802700660e341e7858f03b60f440408511072257ec0b0807512221a6c1a284e702020a82054c07500c202ac09c80a9126203c4074815706fa056c18786af12ba22944f7415993d62ccc4d84157871a007c013838f07a20f3c65396648273055c2b780d90156018403a8a6d126225c41a1837f0272310a0abc0d90156018403a80a914da24c44b88343015e060c09cc4e108fe28e2054c0ab01e2018400f803101522582078c0e9071a0e3c1e880f1125603a4040890481e303c403a8a69122a5e3a08fc47f125503c606c8a6281db088406240e994260364055806100ee03a41638b3e81d301d450d801f004e02ac03089610586023406188ee81b3018405582c500ea03642d88a6881b302ac030807501b21acc08f40d9858a2582055c139025201844fb80ab0a21035e0b58f72815704a450089f701562744155825d00ea281426f84e713ea258c06c89df0d760bbc06b40d981e204a4500869100ee269403a8a0507260e4436791f106963fc4303861b1672291c19c81c70ffa21c4aac847b13f21a244f940d7825201d450289f709ce04a44b18a0101562744155867304de2512055c075025228141c98391280e28044fb894501b247c406b89f501d2139c4b180ab031a248c06d8b2281d304a403a8a0500c227dc2b780e90302258a074c391072601d40948a0501b247c40309407140227dc4a283f707ce056c055818d1246036c263850e81af0e441c980750252281406c91f1280e28044fb8945071e137c06b916f12c602ac0c6892281b304a403089f707ee0f9c346996a80c304a406c89f701b204a403081c100ea281448a89f5126a27cc23e892281b3018406c81c10062007c0d580de81b301d406c83451499036603082c506f2007c01880d901d233cc0e540e980ea01841528b0501d2501c19240e9911a00c45dd89b70e2203a206cc0d9111a26bc1fc83e70c022eea06cccf310d5018607680750252018450289f701b243b426f89f508fe24d449140d9825201844fb80d9034623aa06cc06101da062c055c12912c6277c35d89450f7e0b44091880910161fc43e08157094e27cc055892301b6274415596b281570cd412f80750252281403b89a502b20362030c07701da062c03a83f70066007c013803104aa02ac2868a4111ee0d1403081a10d1e269c4b48137124e0c2407489e704be1aec19a8b010496202426580d92f7a35543108a3d038e2702055c25503160fdc01881a5035a06ac09b88d31222232405580e911c902ae0758345120a097c35d82f5066a0b44055880909960364bde8d550c4223fc0e388de84ab25440d688ce82770cfc15c830d06f103de3c3810e81db04a4500813b148503a61a2921680eb04a403b871b01d2143445380f70e82280403a80ed027706b448440ed81da0cfc00f80310a5d03b603b874113b61adc34983f7072600c41c789eb066e255c09d80ed131a0b048798b5909c60dfc52d89c90686182c4b68123045e3ea2076c0af05de19cc15382551392070c076837f068625b4137d6a305a103b612e8287058624b4b5987ed017603b43fc4255854e0bbc12e834108ce138c52d82c3038a24b4b5987ed246e1fe416880ed81da25b451a84e1030501d6074812900ee03dc3a08a010e36143415c826f055a01dc3a089eb12ae0dfc057834300ea25b449680eb031a0952156c2b9067e0c341bd426f80ee1d041fb8031031606940d5896d026e24b44ab80eb04aa27ac19f830d23c9095635b8391071e0bd405584cb09a611c451a40f780ee03a438d850d0252280c535825504de28a407b8273890224ba07bc3f707de06ac03a80f70a2109be38d807701d2229c0b081291406095434682730a1a0ae4137837e84e70fe41fb8299067e16ba137c1ad1219095607480770e36229c12a826f0b4e2cfa137c07701d21c6c137425581d201dc38d825504df1fd459f4255931e03a453589dd0cda0aac03b871b114e0e341c7857904aa295459f858f14ba0f4428a8065238e1f443e9886d10be224c29686070ba618f212ac0e900ee1c6c4538599167d07a614a8289035a0dfa074c13901d229040e08a25280e09544ee867923a6643c2bc81e9142d09560748a4103822894338813923a6643c2bc8a1303d3244c2c9807714ce1a4c35b89d914a2262c52c825d054e14540f488fb146610ec3c587ed10ca09bc36f852c83d3112c27440e982721acc50b82a5123a04e435980e902a7070450340e982720b143498391071e282c8e985790b1a1694507897b038a501c4e9825d054e054c504928511f664c4074892512ca5e5c19e919482a70a9c505866f0d6e10ec0a9878908fa09bc49282e11f01054e28a869310e619145eb825d04be26f44e989e1061a5f2209cc12913fe24644f8412980ee04a438d8743057a227c48c8a1682530d4c03b812914de054c4d28a6b03d2295409c85790af618745234139825229bc03b815306a629ac15881e914aa28644d2838d071e04e43108255167221cc3ec83cf0b4e2f045584139825229bc03b81530e6e0d4c53582b103d2295450c8915146e) (ReplayFast.packedGroup 6 0x184094837b0ee9038e21b993d107d01d61fc839306322032030c12700c2009c071801f00620b041fb83e7098a0cea030c0e3024e0e441c78967004e0ab40f4833b00c229ac497847f146e2454238850100e901860718967004e049c1c6838f01160f3c1e88065010604e453180e3004e0e441c781e9067601842808471024e0e3404583cf07a201940418139055a047a0f4c127004e0e341c7808b079e0f4403280830272276409380e312ce009c1c6838f01160f3c1e88065010604e40f481f914c6018439f838d071e0f3c2bc973083f3049c0718967004e0e341c783cf03d2018439f82c30af20c1c4ab82ab2be907a61c6838f01160f3c1e880650106299c09cc579011606b43b881e90b1e1664057837d00c201d452e8a5532ce0b844c781c502722772071c1f901c6049c16d827304e2018216dc2ad004d07e6071801f00621d640fc427384e629aa138c75f05b5038e071812700ea1dbc01382ad0ee209c4531427384e628a2153c2f7004d038e013808b054e0b6c093801f0062038c34c83f907ee0994340929b0daa0c3400f803130f10ec61ec8a4286f7167401342d1890e1054b7440a9815216042be8a5a857b1a0c1d8427d80aa11d2136c4892735049e013801f006209f4156826d0d32037409386f1280d09b61bd8027055a09b4168427d804e022c1c6838f04fa0dec13682bc86f7009c00f8031055a0dec06f441d8116169c5a343b187260e3425e4365851a530a19bc08b071a0e3c1e783d1010616b2197c08101b90c2618e837c860b0e4c1c697ec85ff009c00f803105830ab406e426d804e0e341c7826d066e0a4c1429255055a1d3c5c484bb05810bde1c79980855b022c153c38d071e09f2136c02701160e341c7826d04fb02041e8426d8d361b0c09384e884931fd401341f787ee0fbc39484f480ef07dc501807713a107de0fb89dd05ee26ca0fbc2ff0611054e11b803d286104e615386ca824f0e4c1c884a680ef09b418283088067199c15894890d49009e5058a13004e25ec0fb8249142a00cc39f87710eca1d6c4f88a1714361adc09c859b02a60ab409389bc8067009c4bd8249142a058403b8061142e00cc4f88745143623f4342832e84931dacb58415380c21cfc3338393071a0e4445b886702a6281c344846123be12942e986e6824f0cc435b80610e7e0e441c7969d024e1c8a09cc3310d6e0ac4030873f0d420e441c78a0d166a0ec444b886d122e2f5cb4e8723137a049e265860708e2387c50484d312c900ce3b28393071e43cc04581ad06fa144c5ac870d0c79009e045801f024e2854013803304fa285c3b28077049227c40d6837d063a04e2124c74504a2286c12489bc84fb049c50a8a0d07220e3c030873f0ee21d6cb5d89f11436225c128886d122e26f4b4e84670996283c23897bf2c4900ce20e8a1700c21dc44f8825104a626f44d084670be2283c196857f2f0e274a013c127142a0ad4019801f004e00c421d841d142e01843b8875b13e2286c4a383310d6e018439f866707260e341808365102e205444d88670d4a09f43748579140e174c8ef441d8d06107221dc127142a283421d84eb06f6285a275c2b50066007c013803100c21cfc3b8875b2d7627c450d88a10662480c1b28301128d10ee0938a15065f281c0a9c47b09021f1a093c391071e1dac0a98061142e1d8485a892505164a14093408b920a0cbc045843b11dd022e0458942887724141c6838f079e007c01383d12cca23ec21d44bd8bda16642a144a784ca1a1c33144458d8619ec9e942bd858e24dc15e443b92126574478441d87260e342f6854a87b30b6c50f88fb0a890ec6334857b0d49022e045837b871a0e442cf43378d0a23f2197c91911dd0bee534860b14b10a9610990428153294c2bf8a4e8117243405482a5003e009c409808701160194482837b066e1dac3b6832f0b465a442a38665130228ec4ea89f7038a15f417d8f92866f0cdc484437b920a0a9400f80271026022c47f8363871a0e3c2c783ce869f0e341c78639079d0cde4a182a5003e009c409808711f602a40458905071a0e3c3b883cf0af20cdc47580a9121a0ad448288f5119e0c0439f86670d4a2264433875b122209f423f88f111925cc406d88e086974354863855121b10d164c6857b13050cee1c683910d1a118219cc3f907ce530c2fd4337854a235a19ac03d24890cbe33e801f004e022c043859d0a8d0cb61c9838d0cd50c961c9839104ca53ba184c99f05f6265a177cf0f1e210b9634c869b0ee9047e08f8a3285c7298c52c857b14a10a96152890485b7287c493848114850af651782bd143d0b4616382c1924e0b0451742c787ee0e441f7838f08e24a1407f84fa858719cc33389da858311fc52142bd88fa249a152c2a50df10ab6305833a854b169c477412982520184501407580c201d453742a381ea2f2a12ec13f07b109562e582da84970834bf842218a022eaa0f4c77103d1072e01e839c838f01149a241c1880a4db20d5c44509d506962148ac080c31b5c030418d81262eea0c1c039256d05be20690a882b360ccc594157883e5b5a09cc771194d04061f5948e81e31024ae040e98286547206cc403253d02ae280925681532434030c0e90156018403b80d90152290428682c712c20ae41be82e105460a241a299530202186c0788a428203)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab415a42c18a262c2215ac2b5057b00e477742b58826504477742b1807200ec77a42ad855a0ac42068fe90826019415a80371fc622ac0f18847107e210c3c188270f2255a455e806c856b171c04984130c6614f47f68431108220fc427882702de5b2c24299211fdd0ac67f48fe311563fd441f918725950ab6156803b1fcd0ab67f38fe92f5a104cbec901884f3054497f423b8dde4fa211cc04d083220fc42191870f2202d405995a126ce08ec11c80eb262d099621988410fee2aa205ec0bd14f1098e00f80cb3179098613082630efd0926380987f041623ca0fbd3a32461076e0b58423028e513a0ecc68925b1074eb96849701e904de225962a81eb032c0229469026e522c0c38c4301ea509c13c80dc8323545c18a949a82531d0c3a28b1a824f540cca3411f88de5342054c01f092e032ca21948b24fe475c205804528ce131427281a32959022e52b971880ef007c0e981d90069018614a81a50e79015e1c38487266500c609f93df287100b602d81da804f323c3be401f803e009c018802d07f20f9c1c68391071e049c02b876b079e16742fd8077099611c403088532215018603b8031005a007c02b876b07f21d5c1f78027071a0e3c1e785930c4e0e0c0308465221a441c53484cd2ed501de018802d003e015c3b58027071a0e3c1e786a70ede0ab41c8892b00ee11842808507203627fc0c9895480ef0184018802d003e015c3b58027055a24ac23e8a2480c300c4016801f00ae1dac1fc875707de009c1c6838f079e164c31386a7024e1a641fb839100c24a14149829b25361b54bb98129221a53d488b4061803e015c018802d0ed628ca02bc01f004e00c401682490b461a9c03082c100ad018600f8699006200b41c8838f08e201841634057803e1a64018802d071a0e3c353929b03ee41a4429906e803f009c08f836300620e3400f838f00ee42dc85c84130866015c41f4077803e047c018802d00ee1dc451e4077803e01dc08f8027083a26144fd82511386483c00f89fb14ba296c013841d130a0ad4018802d0e7e0e341c78a5f06620ab4494895303260c041b38817197a226cb5d8a4e80ef047c00f8031005a1d9451e407586e61df202bc8272b0d007e03b808b05fe009c1fc83e707260e3400f81910c0216643458548803f007c018802d00ae18e401b4057803e022c17f8031005a0fe41f38393072217ec3458075064a1ad4054833905721dd48f88a6713fe27a4174805681530bfc1f383f9011617ec03a83250d6a007c170831900af022c02b8031005a1cfc5318a67006627fa03ac3e707f217ec3458031005a0a3417280750671022e17f8265006200b403b870317f20a34b55407780ae0ac200fc0a9003e153c0138077083a17c457d40778af2009c0458b25010607ca02bc027071a0e3c02b8cbd00ae174c018802d0e7e298c19689d900ee2c94182973114ce2764183895480ef009c1c685a10701015e02b854f066e009a02bc0a9003e00c4016838d006e411402b8637046241d202bc695006200b439f838d071e00dc8348dfd20d6411431b841320ea10cc2a985551082211c41f87f724362224413944d2f4a0964b35931b0cde1adc198853110ca245c3fc872500ae11a41da401f841601dc0c8820b07ce007c018838d10090ac601883d28153153c01382e3015210741a24191806200b41fc83e7071a174c30185ff0d7a18d431c8bf91676396203bc20b004e00c401683f907ce01dc0c88077006200b43778027057a082c1c683912e260b04700922a83230d3c300407784160b0c158838d060a64b419682db05c201dccac819085b700c4016873f14c65cc44ec42c39812009a160c031071a37fa158c57906ad087e0a5821f01390a9ea388f3884e75cd43754271882649a4a7d413985d61baa094c2fb138d00c6018808b054e020c01340618e524a14149929a80630b6c138806102520714139824900620b0452c4061806201844ff412984e2049c0308129049209cc3538031056204e2138c031131504e6018892b024e0924030812904e60fe41f7813904e2009c52085930eae189c1234139849215e4093806102521cfc1b4819302710b062c9802685630e4c1c88331065629a48f889e88557104caf842738062047e09380610252047c3ba4271806209444e3413992aa00c612480310b46009a018c38d071e009c1e7812707ee0f9c018813904e209cc263850a84e7049c03081290a0e0e34013838f0f8a0f42138c031076104e601883b1099600c40938061025218dc2bc875b0a0204e42289087087220fc8c3904b071e4264965907a827304e4093806102521cfc51489f31442289c515866f05621a94459969c83d310cc5cc95648063009c156838d003e0e440189711004e0e3c156812700c204a431b839103d21ddc283850108e2222c13882ab04e60154160912c85570b048a64273855620c43d5827285570e3c15582c1848e08f44e4853b137d0aae9ad912c84e702d4a2a823d205909c600f808b024e0184094844b0c6e0e3c44583e7018202b410584312e8e210441f80010fba461c059815b0d5e09c4c8380d684e30e3caf390cb2bce524487541f9b20e53f47c841e9824e018409483f707ce1d6c2624139849204e42cc80268273092409c837b023f049c0308129004e1df453182ad122a047a09cc249024e) (ReplayFast.packedGroup 6 0x4a5a234c469026614beb57852e8a63210441f87dd230e55b4a5b82cd308914be02a95072cce641c296c15b0a573e1493e904c8a2b032cb7a90e888d304cc234850d80aa599cc83974d02b61372234c469026513ee07a84fc89df0574a6d446998ee0154c83915d115620fc8c3943908d252da276d6af1d3513ae24294a689d33e2493e906e89bb3e5493e909e899b17441bd43918196522c1c844c788961c62253c42b2b4a49b2234d6ed1fad119e06191e088c317341ccd603326a4df200dc01b29990e5e413941308c10b0621583b5094d095612a839908ce11a416083971e090b067828037018a171c31998e9098e1c0c16044c784460702234c13317da131c099840d31b6325cba68468898f171c2098633286610c441f98db192e5a3421590bc896b50e40ae87a70f9a58d2233c4670733095425a8bed072e41140fe9074872f50cc01b4255882609542e384c7115620fc41383972ace0004a0980371e1a18cc3db43979c3600dc2068133115620fc4138841103e213c2e384130c66559c228800107321c64a098397029e417c1f78f86898f0954233cf0b0266131c455883f230e119a263c133115620fc31985c700aa641cb46842b2125095601b82551c3612d225ec0c92f060a8220ed09903fa412a12ac133083a095425acf1303fa3c0212ac8ab1082207c42798db2086053c20684512dce4b0c1cc871930e6413424285231f0a41549b1946904aa52ba20ec133209622ac423921b083910ee21d915e883b107484c44b186b2542a253c42b2b4646bc1bd448faf3a415a234d0e707de3e92233c40d00aa641ca1c915b07de3f52230d68d08563c321cbc523072e12c47c141c7838e65f496a443b82b6057493e8fd8883b5e7482e42d385a65b02200c22f0cad04ce0998fe887cf0e8458743578d4629841f38d8e855b085c43c41339fc60d5c15681332d5e10021dcc15b045a0ee2200c073080237b47f9935f08b653d429c854108c65102200c20f08263fcca1b8405315e3fbc1f7974a862b1374276877a855b0d5c09982ad062a100448d8315b1b60c52200c51f200d0c5674b9005200e50cc18a401f803e12d21fcc01f11610fde00f9880839b007c0e643ef803e511a1f3c01f32050f8e00f8de887b3007c29a40d5803e03521e9c01f2b9d0ede00f9240876b007c36243b1803e54fa1c9c01f0d8d0e4600f9466871f007c8d3438d803e467a1c1c01f11790dee00f8400806b007c01a4133882604cc1ab9675259e4d947b9432d8e1a0dea099cff301de04cc1ab832d0e1a3f9c1bdcc9f04166042196c413065a3fe410788ab11c6210441f87dd230e579a1b4d53d10820d9e97987dd15010cb601e841328220cb47ff436388a20e621abc0ef1ddd04ce0778132865b5c1c778413388263f8c7778fe7065a23ca007c22f001d03be09991d701dd0d3e1669468866f116429f960286631cacbf3413382663f8a161c0ab098104ce07780c3007e04cc46682c2858f60648e8413381de636c198900d069e007c106822f012637a481082c7001f0b3c245816b28521e8c3da87dd001e04ca183c20d0b8a08dc12591b30fb61f743d488010fc62214a4091ab2852123c12c966b0c2205a4b4a835b2b610b1e0e98f7281df0b1c1838ffb1c3640147ff80ef1ee616fc20983871156562c41f9001230e1274a3b94b681df386c8028fff08260e1c24480ee860f0b1c70d8356858f0cdc7ff9043058e0d8c80283071ff50d8e7fd805506c6171cb3388ab0556056c41f854f230e4634b609363045a4b8ca9c43639ff6104c21890072c9a3fea19bc33706af5abc20c8cdb20450d3eb579022866f0b1c198801f081a511cc6d900d2042106421b8841107e1f748c380cb045e08348e495b50016056cc1782028663636c812831920190c96420883f0fba461ca354319aa7a0c36420883f0fba461c8d5800b27e90b1e7b9832506620b1c7fd8387200a3ffc1869042858f0cc47b9833709120b1c806902302921b9418c4337866e0cc67b983311ff63ffc821848902920cec82a815720020d16ab98125107d0cc67b9834531b60cc48064345b1b6407a0abc5c702ad0cee3708319a58a55ca163cf730912104c02a82c7273608bc8e8992f0632418a19cc5272f9610ca19bd6af20690cc620c8433108220fc3da91872d250cb61068fe482af18d40ab432b82d6599a192d7551ee60c94c6d9025201a407c2e28231041a0046a54848900225fba192d7551ff6401c7ff83870b8a524424494c486331e8c3da87dd2c72003e0078202862b652c801430d88260f8a183c41304c90c1641d85e285bb1b4c16e42ff80220f8a17dc63927cd0bde34e984085c7112cc7542db809e461c41395db2f760eda15ec4132e4a559445591a32a6e4d2c28a8675108607143c8952905665bf2156c2ad1fc50ad624895248563030c8eb42ad9fd2231477782ad1fd20ac415a82bd08263fcc45585b9108220fc3fb88272ad2119422d921f09223fba15ecfe9115620fc41382ad05620ad415e8ff4858f08447f942bd803e024c2018ff32d965cb49af8fef0416148ca9f85b729e10ac67f182c7057a3fa415682c70562637c9ff940f1df50ac615888ab27fe5ed477a42c7855a3fa403982b5012637b406cd1f508b64d7c9fd80d8855b3f8c15682c3ad5e3fca15ac8ab2f6a3f9a156cfe31fd2)) (q (ReplayFast.packedGroup 6 0x104c1c388ab2a8e54dc4208847107e3b5c7858db7006e36cc11a82330a9e537c42b91870b7616f4af494b70aae3c340ad816510e621c49c68803117603bc78a443b875e04cca888413087600e464585e48877013ca1b8f0c83074bcc0c1441da3a21fa43d442c38a020b0a1b2c6f109890d7e2ef832b87c217b2171c487258a10da16dd05107de4132155d2b506f503be1af87270b25013e0779853009d064693f80cb092e475c20580450336068c06e84c50322510a027c2ab05c60b6c02798db01de5cb4105904526be148ca7942e3b1b6013c1718365286e0caa1b2cdf501de5cb4105840b0a063e6422785530dae1704861432bb1b64132171c0ef0556636c15e85e4809f013c2aa42db812e0ebc8d18254857b0b8cbd842ab8556636c1d78133115620fc4658f84855703bc98481b084cb140c2a9404f81de174c4c9804f31b637e406c904482df011446691d723ea116c9af80d901020d94070404f81de0ebc04b804f04aa04cc04998db00aa641ca9d904d07c6414a027c04f01de174c98481b102de00ecc45934a8363636c74d415787c642f2027c0ef008a2334054940f075e025c2bc852f2612055c0d8804f08160f44b968265048e0bac670853b0bea3e62132c09307c63e24c0e906e8363636c758416f80760af20abd7b701de0ebc04b85790a5e4c242d7804501de0ebc04b85790a5e4c2446680a90126636c75f8e9107c60cac75c40ef82de03bc16d81b104ca101c02a81570126104c1c384fd0416636c6fa90e11c7a22acb33954720e216fca7a82ab108208b487188330a9e1fdc26785dd21ba148c710859708c10996644911a836303bc16d840d03620ebc9d2813300aa104ca9d99070866572441f9187296e50e421d822f21ba0fbc7d041b182ae06c420683af265a03bcc9c81f309fa17c41ea8c6e836303bc0b798db217503be13282db01de05bc0ab81b086c7101c0228093075a0e6422585cd095612141bd41b1836201541d7980d08890b1e28a8fa683630154a9d83af2cce5724155815b045a153c0d88133320e5d3427441b1a74a045c05c83e507d606c40d78bc90c5641d2132c0ef02de055c20983af31b6414482288ab080e4cb442085230fee09942df90430bba082c3d740ef82de055c16d80ef31b60154a9d85d31326103404983af208a37e4829932d181e17920b7c2c702de31dc84b416f875e05bc20693a502660b1c02a990708261074849843307de20fc4658f8e858f015416d82c702de055c1d78363088b04cc5d3974d320e056c28696af0a550d8e9d2811701720f941f5839507020154a9d84130862599c41f815b036206bc5e4968d24d62c4216dc157006d0b1e0b780ef875e10349d280ef00aa2e9c0ad99072e9a636c29541c98a4e0d8a0b7c15702de00dc8d18ea482df22ac41f918702de468c8e88e9a82df20fc8c397af23a23aea0abc097075e15e412a86010b4205bc0e485c70c66055cbd79869230e5a34a5b83f10856056c9b191d11d720cac74841579d4a07240b782c70076386c2d086330b8e103402a80930856055c2cb8af92d1a58741ce878d0896148caef8f830206481407041c982de178c2ae97af0c1505be0b79573107e461c8e8904482df16b470d85a10c66171c206857b0bc6264c049853d31d264d416081c92ae6171c420883f109e461cb4694b707e2056c9b18e9502dd0726c3485a10b8e18ccc7480450a7a2bdc70d85e31326025c1d7857904aa461c16d968d296e1a6c36184450c46056c0e4460bb1b63af22d6c5e30aa915ee2ae85e30af641b470d85a10c66171c2f18993012614f4c74993505820b1e163943721b90b1e163909283930e649e085ad0b921cb43aa8753039261822aec5e3212d0b06215859705821c4c2ae94a28bc7025c1d7857904aa178c300d3a507d60f9405c85a1008a104ca7d8117230e209cb4694b7231a561cb32815b045a153c011805900b606bc318996701b917ae0ad938889ff0fa41f2873302f213fa2f1cc77012e0ebc2bc82550bc65abc3008413070e17aa300c097075e15e412a97af08260e1c2df86012cee42f2300c5bf2a223e6ca6f92728bdb1144bd045e3812e0ebc2bc82550b4231dcb5785e28bd755cca1b85bf10823ae4a6f95111d21178e2f185e5a86e41322f1d57309fa082c420883f0fee461c41394b72b0e056c2a7938d20aa174636e91ea8b97122494345b18dca60ecbb645978856165a2d0c097075e15e412a85b1310a16849d2840d215516c6c4285a5ad5e414a2d0c5a10b4a16be0fe8e9a8b4b636c75f45a1b10a414c02784132cb9167e1268cdc8b3b00eca7c45978936173c1bd45938dba1d2a2c5cedd0b8a537a2bdc40d080e446a12ac13304aa14bc2bd4581853e0a640bf926e8afb089c661457b915620fc8c39667287215de0ad8573a4fe3b5a2a1caef15ea18e4288452f84aa14bc2a140d9812603622b7c43110821fdc2db972d08b64d7cc3a820b275d14be099852f0add04be3da87dd025d15be02a99072cce05740e98f908a5f04cc297809307c61556c6d90508aa710ac248926d0816024c1d885cf0a66549a2a8c5c727c91526bea84368a87095409998850a85151601b907528663ab22a1c055320e4284248966702b605749b18f9686bb12c482a835d208514eebf0906e88d317ac578425584aa11a229ac8410dba) (q (ReplayFast.packedGroup 6 0x4fb4844437985f61a442f68183012e013c1d7973720b60864111955b0b8e10241c7973723ca416c1d88503320223644cc92d306b626740d0837926223ecc145925485f7013c7f5804f0d660bec04b80c10d421a442f681830812013c1d785c707620e3c00c820f11b2088c3868c0b0d6a323448386c30d464242361d8f11f950bee04b80c10d4217b40c1804f05f51ad620485c7071e63c47dd46a18bda060c204803d009e3faca288c970d423e32347c2233201164e0218117310e116c9af84710b2519c6225970d1f3d17b6347869085f710242e386330d6a17ec17d870d0ce217b2347c04f28063a8a0c1c6970ce618cc2e3804f28661a3c85c9381285620740a381831f3d1af6a888f9e8d7707b4a2f46b782f22252347c67328661a3a35ac53d20d51ace3578c971fd51abe02790888d4b325c7fe4695828e3e32339c6730d23013c82446738ce61a5a25ac04f1fd612d47c646738d4a1a54202804f075e386c82d869123c24e941ea81f30cd64cb427e85f90ce606b46344691809e386c348905a8d4f058cb1a46a58d2a19942028055083e013c8e493e10f4a051c4158f8d26b61a861f790888d2b1a5c01b804f0d2a1994a0c906a8d2b013c835804f1c36416c2068055009e1a5499d8ea2894750642514697809e421a34ad3a50d230834027841d06b23faa347c04f041e421cba484a3809e41aa066c0cd0196128a344c095019600d2341c3cf15691a06ac9862a8cf30254a43837a8ce319c482d467398c231cc1808b7c8ce30d748178ffc876b1034b018f830d0a0ed4389466b9d46622c8244669b1163c02332c04f1e111916a90940482631ed497981470261188e0a6930e8c43082cb71461d87f60ee2308c1512085182e10798f68c03083cc5745ed86fa2b92264c1170991179610c98b08bc7056cbbf45d791125e022e0c3d5018a2bd22a8c4090c6a15422d7c5270b5b1144ad745318e624fba209d5111e410cb69f88d7c81df3a142bc8f0103e602fc0f18aa6809f013c07798db1e010b6e03b8cb883f7204415a815b08c64254a5b4183a30e5a34a5b83f128ed03be0778413070e060c29885d331b610c4420883f103e461c9c09045080a652c8c6943720a60b6c7c2814729be07ecc57418381de0ebcca594370a62636c825832d20a64134822818307c514c6a1b804f08262eecc6d9051209a22ac4718841000a4b3c2988f8486eb0dd435845a19f12544483745938a8214e4a20457b8c6a58322b0c151315d157610790448aaf2bf4a5b45558896404a2a9c5031611151608e87b08a77424c93e8f8e8a5f056c93e8f888a573a9ca19909e8a1b54447ca41fd88b65cba0abc497193103be02781571e02055c0778413007a07f4286832d93460cb4821814530a63e12286d56720950e5eb868f8483fb03bc0ab879720a1055e0ab850d006e013c0fe8f130c66171c2098055072e53ea28ac507161114360ab804f09db5abc78844cf9ba631c47b544c9856a2044c4381772509055e46380ef81de055c0278f0082af03bc0ab84cf1d36412cc3b84c8899f055c26780ef08260e1c01b904b286641442eb84311f0a628c42044619776238a0abc4cf01de0ebc23084ed209a3a6c97e815689db118407797d31d35118623084cf81de41120e0c557112216ec2ee40ef899e03bc0e0836920e9070626780ef06d200dc0e090ab118a15120e0c413075e08740e08c8b1d5a00041e697e1214247d484c96f10bae04cca888f9689d31b94c6b9248899f03bc02781fd1e2513261d792fd2fa66454099904d2a223e12230d2cd006d0cc637d85fa84e300e4a0841c1882600e464540ef81de00da0c1c02b02af113c09940ef81de055c9668183075e50dc0e0813320de10e441f9187287241cc7c4840907dd07060e0943720dd060e0778157259a4114230818284ab125ca1041c1892210ac281827082af03bc02783af017e060c12a833103820f4486088ed286e055a0e0ce9b20a237dc6f989cf04160702198ce9b1bee37cc10b89ce84ab060c02780bf01de118412a83af07a241cca1b88ed07c641ba12ac04f118a09547554183809e060c78042558b8e18cc0e098e90e1a088a0c1c18301de5abc027940f1e2103be01b833104aa03bc836904b2866118484b4331806e636c12a80ef286e4114a199051079a013c209904d085655cc2eb883f1f0a461c4139511093a52dcaf580c106626462255c5c713891186209820484c3089c658425581de01540278413075e0954c6d8df51e323c8c78f8dbf2866010c1e68f25286e3c8421595731082211c41f87f710ae461c41380b5296e561c116815b0a9e4e342b0905508c218c413087330e621da40d881a924d111862db8beb0bbd098641395870a9e57ac231842b079a50ccb4686310e361cc43a481b108fe49a413095e5169d0ee602a9187104e02d41dc94b6826f10d44208caf05f2148c09b444991721c9a130c3cd2c564cbc2cd801b089106c61f48499265e566a077c1b104c203ba222d4e1038109864629573007201542098387108220fc42192f3230e09843c88df7099103be077803700aa013c455883f1e22171c319839688770874c574183809e3c12077c4ed08260ebc077818b04aa547c01c8c8b209503be209843b01de00e4645904b1bee37cc7c28183322903be1d78133009e3c0402a8607009e) (ReplayFast.packedGroup 6 0x4d3a17dc5c7081a024c99c85d3132610a47f396ff07920ef4a43417d824a05f4360807905f612f42bd83e308321a4436298cf2daa3e1a348c4090b8e1a42362c03d08324824471457b897a0bec092817d0d8215ec20485c70d221064c6784191f0e3e440a586e68af712f417d812502fa1b0403c8f730812171c2bd86918e1a1b122bdcfef1fca0514b049560897b05f403c84bd07c63bbc060802b2d4e23441178a4489b70024a7e44bd80f204940be86c103023bbc0608f0d02c62a5c54c86350a210bee092817d0d820bec25e84db0832633c7c4452f8012513a26dd47d024912f636c8f0485f701e4092817d28fa3f9a0bec1250daa14bc37684db0af63c2c26584190ba6264c214805d0b8e385421c8959108220fc22592f3230e57f47c7853b0d1205f425e947f05f65ee22bdd2c92e9a1a44b768ed689b7049494080370daa14bc3748f0b0dda1064092928100f2142cab988f31082082c979881f2bfa072c9ae852308963e3c02080cb0af655dc06f909b121e136c04096808ddb14bc36a86ef0dea3c2c37692728deb4b2421c883f230e2104427970508a23c0c000814f2bb661cc11684ab1e291bbe29786d50dd23c2c3768841086e424a376d2f32ac2052c82e46e98a5e1b5496486e88d13010434446e99e1a058c348452f8db241b409286d50db21ba4376814d083210e4ba6852f2add1bb636a81250db21ba4ab9974d107e3b748c3927d02b656d41178f188dd341b421486ed029a106437446ed8832017479d957302c65d3441f8edd10725c5423180410d1251fc1e2436d883255cca9a883f00020db217dc15b09e20becada46d380821b4a374d06f0dcf55cc0b1956e8dab01e437386d51fd91b9e03c8fe70db3049494080790792069406093b7233a4dc236ad7071ddd1b4ea3f86888d9f0a2c9b7468fa30e08bcada412580c6049483c46038872057411795b7107d0496092806305ea3c1c82384018872083c20042f5807e6302092c06320f2018c17a80790266049482390592ed23e2a2aed0c92e9a3e7217ad047041a4162092c0630b8e0494206838f251201e4099904720b241f41ac822f02c6536a092c063050a0492176c14106890a163328f06824b01e409980631e0e0bb482c407995460bd414280790aba1b04301973720d63c248248f8d2112083c0b584232bba55c43ca91b3230e5a0c0924603850a1574360840905ea01e482d906b1e1241247c68219028a577492c879508960494b8490888abb180c17a828500f215747848e09210e114453e86cb1f19180e17a905b1e12157496090868abb01e483582f5850a1574360840900f2171c17a870d0c061a3c362c03d083201bcb8f97248d1f5cdc83790450d1e3e22301c6c10c051a3e21b883f230e52aa301d737083210cc41f91871e023b5ca558f0c85eb0a14214855d0d1e1b04204928100f2171c36282f5007a1064204806f2e4a082cab285230c06112c38386ab0082045c06480df310e00a400f970906050bd67818037083210cc4208847107e1ed442b91871e023b5c78a835b0d461d3436b8f991e1a0494245816b27da0bd49a146c596863c1436283e32ab64794111993713311b1683790570d8a3e2235ac22f29b9157635a855d2e0e10646ab88f28d97010408b964330e25c34065942702e605c413a86552eae1b1ebdc82a08abb1ad403c855d208a1004ab946c5828a0d12361d04b0432417235ac0791e0a3c2c780841908661aceab3883f00025b32357c16b17451a5e0a4848908a2584a348cba31e151996823821920b10a160319079050a018c03c8f0720d200f403185c7208e1064725972504160864291986520b10b5e20c803d155d0a1603c806320f23c1c83d970720d101e6202943300f219941e4805d08525b1c92f8269269e06941de86c108a64e7c33d97372ab6088c16b8243316e0a140b08df503e2261a16bc6f50b8e088caa2861b0daa0b5c8f2929d2cf1199603c806320f238142e98993058101e6a1986650792069403c8117050a07c4c484685834a19ee8f48673b12207c4145847280f31014b6383c900ba4d3c21483bd087e06940219433022e62440f8828b057611cc03c83a88ccb018c83c806320f6018c3328f07080a0fbc8238f8b0c0310640a386008ccb1994031904720fa10dc107884125e620fc8c387dd2bce026a332c0631e0d17b61e493b726e206948ce45b5828e0d122d5c14906890c2e11782cf0615164e420884f307d0c2e10681490616601c40744b58dae60fa103d0b91e3a3e7c01e8206894707340f842fb845a18c2160c44f0b25071eabb81f0830701049c840f382923b82031c04f20920bec0c181c70ce60ebc251840d0b8e024c215837b093218ccad185971c360114031922b1f060b0434399350d0a19ec1e880e101ca16ac2da992901e5128e02781c723a21e9441598491d45071e027904905f619cca1986330b8e060c2068e1b274a128c1f794cb15ae03d4250849f2b4a48ac7c18bfb038d128e17d8183081a4e9470d8697009e12d482d41838306199217dc40903060bec1f7804f1e1206440e942fb8b8e10240c1866501260ec40279089303a0bea1bcc20d001e3e3217dc04f1f19035e0b180d6830717b40c1869105f60de4bfc84a286f31a441bc85ed03060bec3579419009e0ebcc0e8acb1f7637842c946a19f1a)))) (q (q (ReplayFast.packedGroup 6 0x128421485c70c66158cad1957524560d047c143998186142c57743418df601ac9fb425d81862a9a0eac4290b8e568c049840d286a12642cb84ab0e56189c65d85690486198c1a086fb0eea19f47c140ef8ac603bc0ea868081df10a42b18643078a1b3458340cd81261034a1a84290b8e4e64c61845f106a17c49fb80cd0ad200942e440cd808e127c250849d07320334ae2916f0d9e185a073c4290b8e568c049840d286a19e41da80ef00d710a42b48521037a1a0200cc02900c6174c00c847920f238347848ea3007201ac3608f8d20920134073870d04ba100409f8feb2e6e1a843d18445194241aa222cc4b24ed1006845904884bb3e343ce87952366461c3509737041e3fac12e918a81cf00a400c8ea3009a02fc784904900c641e403586c11f1a00e482d98fd04321e548c386a111ce0f8a035c01900c641e40148f09210e039c83595bf0cd607cc05f806b029a051c7f58f8d2a222aac31a8509154d01ae01480191d46018c83c80e720d656fc335806b1e11039e00c9049210e00a475180e71e110f4e166865c86af1cfc28443318dc25d6a077c40501dd0bd63cc87912b4103be33c833127ed006601480630b8e03bc00c8f071d420bd43198357281e41a21abc419007210245f2866511c50bd6031802900323a8401b8f0724ce411a00cc02900323a1426c80ef0d82006476b80291d0a07cc33480bf11aa0f8cca68f0c8033174c4c980ef003210a42b186430c66171c9128197005217ba00cc0290032100474d4019806e03bc36080290b8e07cc1ab80bf05ea18d4c66820b07a615ec1f1801911aa622c822905527861a8c355890687a700dc20a8433107e461c9338345abd23e1217ac4290812174c4c985c72b460d1482298cd041617fc29c890105e90d5e0778037319a1a4410984bc868b622c55542f5885210242e3943527e6150497b41978b8e18ccad1840906f60f4cae5855081df00a403180ef1d4a3a8474284291d360bd474f84052b7e00dc1a28ea7086e02fc0cb86351d5e1424a499680868b10142e3838f0c023a3a17ac02901de3a94742907f1d35065e24384051b52174c4c985c7108220fc427819502d63a3c33c8345257503be077841900c641ec785904b24ce00dcc2e935481df00a403184451e0e065c2658f01017e5ecc78295bf006e07ccc4580ef155618d4284419780c63c1c01481970c6a18cc78a8f01017e00dc0f9988b31ce00ec17a8f04832f3c3402684290b8e5ecc78284052b7e065cab9883f230e576c11684ab298e3c54a498356888b018c01c84db208e10649338037096a111483444db807200a425a80bf0c06105426d8037086e547c4718841107e4bcc8c3936102a212f410784150072238c10584cb208a3f8c20294572976573408185ea8c07136401b926709b200dc2bd85c7208a1014ab9838f0bdb21043858f848af7499c82644dba6aa08b4c72934889b3617c9aa44bda4ce410a25ac0392e090de620a923e868b17ec22584b485f70f8426a42f5880a1a8ca498aac832f56fc21485c72b46174c4c98f67009a55cc41f91872bb608b4315862d0ad21cc4a909463290a5b3a0cac419230e20e426c95b4825b41fc8434125acde10e203cc353304100a6092812d032e1b040148093007e23341f1905b21120de4824402980f204940cb86c1025a065401441f99eaa1a8c7ad41959f1a04fc784402983f201e409281970d8204b417a83e3005200647c68f092ac2057492c879b08961f34953819485eb07e403c8125032e1b040968f8d1e12645c84442eda50217b20cbc12d210e07e403c812d032e03a47c6419785da10340fc8079025a0bd41f7905b029e41248448163032e1f2c42796e685db04b484382ed03f201e409682fb007a05347c68489297d0bee0968f0885db04b484381f900f204b417682fb257e3c2217dc49d012a04b4092842900ba171c0a6814f1b9e416c9b1804101961a24abb948b28fe05ec1e2839309e218c2176c1f900f204b47849495211109a6a3f863083f304b409281f931960d1483541f9825a1b648354079825a01e47f5417d908a5dba096c2ed00f2049413486c102fa024c1f18181007e233420c812d086620fc8c381f900025c94291855106ba0df417d83a982ba058c7c842fb8a223082176c079024a09a4360817d01260f8c20c8fe308663fbc41f80d70d1d09a61768419025a04942e3817d081a024c99c848504d20bec21988490f9e0ea47c7815d2ede110670d905c875310642198841109e5d3470d92c3029e3e1a17dd04b2e9a3e12176c12d024a171c0be840d01264ce4242807904d23dcc7f68451258e386c0a48fe484d304b41ca81250b8e05f42068093267200fc214805d093e1a24a3f83c501f6185a096c1250b8e05f42068093267201e409682691fce171c2068093267209a436082ed0c063e22176c5c7081a024c99c826907c600fc46686c1217a410c1768f9a825b05f470d8079024a05f417d85d313260d142e3840d01264ce424283a91ef2106421c8841107e1ed48c38f8902ba136c09643a982fa10341f78079024a0bec2e98993068a10e442487cf20da41bc82b86a720890d16049803f068a110217dce1b012600fc2e9899305f63f9c1a2c42907920ef41d442fb85f63dcc2208f79068a406a220c5c7081a024c99c928100ba5b1c1e484410d0a) (q (ReplayFast.packedGroup 6 0x22c39f851109791816045873f001e1814331c00f20a51976288865a8c0b1c7c288873f0c09196e20487de86bb0df41ae8d348cb310c441f91872dc1192e7e4848b1f8d19260278eb28c2f013c85b46058c2e364c1a992210c0a3272171c15105c5184e00790748117184c84486130cb21924325871f047a1cfc0078e1b20b60d6c32d969f011634fa32dccf52f7a337a32cc6130c92192c32d86588c870864321465ba5463c2232cc61320d5192e30990488c931844309c64b001e184c32490a1046e196405c824715991966a9e883f230e4e3c753464ba09a1926324864b0e3e105411b8435108e2224b22464b8c26192c3249309082a10d441f9187269a3a6a325c6490c26192c38f84151c3610d4423883f10ae461c9c7840d0cb259cc9d28ea48cb32a8c74e464b8c92412c07190448c93184c324800f2612192c20a8e231d59192e75f94ff02b605ac93f8fa88c93184c007907521320e1421b958d1082213c70d90650dc21f0a309c6131e1a184c00790a1209a4a8c8374643a5d2577230bcd932f7a34d2309c00f0c26185c20a86430c9208dc21a883f230e5204a1485768c93105430546438c2e1c7c20a84090e7e4114780803d1c9610d4105883f107a20e458c8d932afe068c93f8f848c2f414c789960720e9184e00786170c26428482692a31e19184e30b8643082a192411b8435108e22243094649882a412cb778f008c87003c3194635ae0a438a319cf132e0e426230bd06f001e41d4b168435108e222400782eb0c2717149954611801e423a301c03d2e8917ee0f9866b15550c2e202800f061634ec53280bf0e76650439a8295050e17ec32d86cd27ae07c4a06842d079262448b7984289a7364c61c84d31af9007e03189fd003d180688c8f5b254645622ffc039007a3b022f7d253222d172689685c9222d17ae5558ae504a22b322e4d4191eb1171e39d8735050e192435643f387ca0fca28cc0390a310a46368829089370fc4aba41b1893606c2151d88b1d5900ce3a3803283b31a7c0ec4263812a098a0cec19d054516ae21086128b3f0b94c5445938ba62faa2bdc00f1c41073e0079408833f067c0e743f9878e314217bc05b07f10a661d08b7484870a7414c824305ed15460d787610369136e32586590e251366bbe859f18c512f60608b0889733cb47d7814721fd12de099901c896b3c6c30890c8895706b42624499abba02740a28fbe88f330fc61e874118750fbe214805d0406069408e808c8707363c1c18d9084a734d4661825318fd09365558abb049a2b321f1cb1516321d0458b43d99b2636443a18d3487071d046c9434195ca2c543a28b1886172c5c58a874715c90ba665d92330c5900660d2801885cf4464aee8f5a85bb2f145c1825117510a4697192f523c904a658e812915d22b9a12ed055041a419a101c69f2ea507fe1ad8d34832f32ec121862c81e745bc9a740e781ce416a014d06701e600a47b240f382a205147ed40ef83564d3a073d84d01e63d42066c72b0a0a1dea031cd931b1e1d1469a402982923bb2012cb2116de12045bb4019ae76017c9a7400f801e018c83c80190126171c2148025005218cc2b18643244a03bc0cb4029801e00a475180250b8e10a400c80cd106a0366c6c80d8819b003c0148019004a024c1f1866b209241ac8448015807608bc00a40258032009407386330852171c2b1922501261034a1a849d019a03be1488c9a804b00a40078ea30032386c007908720b600a433581f30032024c2069435004a3e340a48f8d20b60b741678b7a804b003c00c8093081a50d424e908908460134824905b005219ac1069658802b013421195a10f4202d2007c00f00c603ba007c019012600541f185d3132610342e38429286a124c007863308f2568c1ec8550801f006470d85c70052006400a80932e4e0f8c0128ea71d1e3a6c74e820d001d009600c80930b8e0054b93802903e60f8c0ea988b004a00dcc458203082a10cc0ff820d0955080e2ce906e83ab413420a95230689009600c8093081a50d42e380150052174c4c98429106a124c24a83e3008e5214af9855108b212e425b92f704ba3e0c2b485c9004a57148b781ab08e60e0c0d9828b2f9218c200ac0191c36018c00a80ef80523a8420c804d2cba411a00ac019081a00541f780e7003200542e98993005203bc7528e9d1d3610341f78e8f03aa0c2c75740ef803200a4077904b32721064026965b318503be00c80153186024c206943507de12142e989930416075425a80ee83ff07fc82b40efa08603bc7c24015805200547528ea71d3a006474d98c3086e20fc8c38847243621043ee8415041608bc8e482590016080c17382e905c5005600c85d313260054066c34101cd005600c801509fa00a410580cd209664e48498415009a5962066c019041600542e98993019a126425ad5730957622c42380b1a43602c224cd043209a16ac7c241ff8076639a00ac01901261034a1a8045090a10e441f8499230e031c20c804d002a47248224015887220fc8c3804d2bb610644248385007654040ff80148933210441f8843103e461c3c8804d296232dcaed44798852171c31985632ae9100622583b58b2610da19dc04d320d075631a81d481df41540a4833a81cf024c20694350852171c9aa863301dd033606680e68683024c2069435093e) (ReplayFast.packedGroup 6 0x19f466045fba25211945ab8d83090235ba2fccc531926094465645e99e8a01542e0c4751ea112de11389aa87f308147a84383870612dc8eb83f9018512de19683f90a1607cc3358c7e87f30e0c1968b9707f10a6620396c72dfe0bb414c43f987060c6c1fc93f108b6142c33e8d7c87f3580c291840707f219e42e084b7303a4d6c7b98829092e1fdcb8145c1992e41e21fcc3f91fd6121c430907887070cb41c180c50bf515f60848f1689af0f246a64383870651f41c183c92ee10e0e19683830b8112a6326959e87073c241c1831b1fd641e4232946f288a3e321fcd125192e409a1c1c5c30af90cb618d83830bf2101c19683c722ee582c233833d0952114c27e820b07f2135cb2a8e771cea0d948ac44d7878e0774c2a90911c120d921fccecf1b5e36b41b2c50707f20d9499744a99d46649c8434337890e1b94254432d87060c6c1968ea3066e41e4c0e97f91f190cb62fc838306360cb42f490790cfa3fac20d96cb105a21742ea84d71f1917a61968337a0f252d4843432d9d9e36bc7618dad1d320cb419b935f08b6175429b8e9325ee2164c5a979e865b3b0c232850b1d8e121c2f48523065a580a2f4c66d1d850e0e1e685f90bd20e0c34284a52ee11a169ac90868bd317e4c0683cd0bf2582c18d93f1259a142c2f48a3f090e45dc2918423294119f623290788cf3082c5ea45e98a1617a2336c387083652822fcc5f91e1119a61e68595312219a48f4876330860f942c3959a8cd3010cb6383ab07ca4ddc92f459580ba0f348f3859532ea566a32ed70b022e62422fcc5f90635196e95982048c1f4d6c89246059eb617e621182048bd3626c89245c7853606fa2bec50b0af9170e10e8f088aff1064c004571844e314a269c03709a63c322adc00b306914f60ae976e8a3b0f246a6947d0a15136e65997de89a75b7c83744ab88320812216c8630c1644da200d1e92c550f6610e88f2874b045c5c04383880e02e413d435dae0a0d5e000986a867b0f1c2b184291afe0dda133c84704ce20fa18dd04d213e5abc8444311846e1baa171c0c3058b142c584427bab364a0414c96c684cf09ec90d888904cd0ade027907c838b08742dc8237084a1e7c20891ab254a4b2ca40966b0c1e0714b128051067a4f3a154c24719d10a8e1138aba851746cc90d821d0b7e043c11785c326310a261238c92850f5204137c7ab0cbd091610d8aa911021fac94c410f843a16fc956822f2f16493a076c4052c2e5d4200fc1ff01da0e9400f40ed801e1cfc07692211b261c7c0ff801f0a7a50cc36b804f1612043c0628dd52c0604cc225865b076a44ca087c00f0e7e03b491081ff003e503c0278d930e3e14f436b800f021e3754b0184012265043e0078d930e3e1474584804f0e3a1b5c087951b1e9a44041719132821f1cfc13796a9216a34d41448287059231fc128824519d1018e20296ff0532647a00fc0ed03fe1cfc031801f021e17e427e410f808e2bdc25d8508803f018c39f851100c6003c39f80ed2442007c38f8b1903522dac33c8508803f018c027800f0e7e03b40ff801f021e0d5c38384bb0d56647c99b9138821f007c031800f0e7e03b41ab87070d564cdc0f990ef05462aaa00fc10f00c6013c007873f01da48840ff81ad017e0a2c38384bb0d5657b4c8f85e9219e4404216835b003d0a2e39f850900c5043e031873f01da1c342844063801e1cfc0ff85c716121c7c031810f0516011cc60410f801e02e40f98c7f0546414a031c00f0b8e1c7c39f80ed00c6043c145c35d06fa19a4803410f8e1a2f7c7fa9099029a3c4a031c00f16121cfc076922103fe043c38386ab00c60684b5684d3088e5782087c00f01da1cfc910804f1612171c38e871f0516062c390869309b60aa40328e252d4a363c03181a1034e295cb8c8c3916ba15c467480eb056e362c48f87ad021d0aa639f96a51b1e018c0d081a714ae476c61c8b5d0ae231fc07582b71b1615fc0e2855b1d064f3a145c73f0e121aac137c2e11b1e018c18d83110342069c5ef8d011a3230e45ae82a90cda09ba076c1ff051663a4007873f0c0a174c4c980ed0a2219f428486992a1261d2076c04f31d216dc29e85fd28661cfc0078a3f16120f641c18d932b1a1c7c16280ed06f90b1616298e907f61014255913331f6629a185c04f208d0a2e39f800f0cba144400781ff0cba1cfc145804706ae323433e869b01b10a2e00781ff0cba1cfc1ab828b0cfa5ef4185467d9a7606b41f1465d8e7e36442e3865d0e82474c6c7451d809e546c86743a5a81e0d5a145c1ff080a1cfc00796d92382652448786ab191a57b41f983a505160a24326801707aa11cc28e83c48b8f1cfc6c997bd2442171a33cc70709761aac6bc84811b45197639f83d90b8f171c64e4605b2824884c7441ff83fe1cfc04584bd0d0a19e40ffc4bd0c0a022c39f800f207640040ff865d20be0df41ad80a920be3df41188d0b2d0e337a0ffc08b0c0a400439f850f0cfa417c1be81fe8cfb386c25e465d8e7e1972302c605097a022c39f867d0d0b144432dc65b06b919f63028679897a022c39f850f1c360d72302c6790e3e022c302873f001e144433e45ab908e20fc44488390b5519f639f82372f2519e604584bd0c0a003c39f86790cba0df480a835b048e08bc66f4679801e1cfc2878e1b06fa19a60ff9014897b))) (q (ReplayFast.packedGroup 6 0x3c02168c50706c900ce18d801508463c7410b803d20aa00cc28395dd25e60b4475a80bf26490b4678e82172bba1e5416888a921aa4a04c0f90d885a3209c9ad90c68067005418d82d10065125610b82de8643437c94090e285bf121c13c42d1870a0afc1688f1e857f085c48540f98196010408b97112e1900ce1c2904321a23c742438151007a085c2118e47013d0056019801501f241ca0c4c55b1081036eb97867f0816326424a83730e0a141c39682df0642036c15f81b30d620624ae3829b2465160e51f976a8a2b141c3828373036a60b43bc835103110e2690d8889230e0712144c22914f1077e175828881f35abc07c41558a0e5cbc382837300ea19fc3bc93d90642036c15f81b306a25adca9986b1092a32641f2876320d103e6019906b002b160c0aa80150186475c2c1801501f20e2418d81df300a3a2a0efc04d320e3fca00ac0f90712160c18d8415002a388c769401582aa005418d80f90712160c28381df1d550e76c0d972e83bf105401d84332aca20fc22591872d8a57a47ca40158636055407c83890b0600542bc804f017e1454769913d2bb245ac2b1893900760e74b0e86752bb216740ef8b128a2b02fc28a4015ab5a0054755458381f20c6c1c481550b06105421a883f230e4dac7f94583a15a4c2420a8f11007a23ccab2982b05dd13ae275955289b7013c84140d783a6035c059439b809e3c1a1c4d6af01f10d961e58d4c83df056c0f440f9a11a0c6c0aa83650712030c8eb80c309b6170c061839b02c618146218583053603e40f78227049a5ad4a8b4583830e2f2cc9485828c0b089c548439b8846081477b4389863600cc0aa83650736035c30781810c0a4a041c4460587021812307c4231fd6183c24581b88c1f325c7e0439b83a60e6a302ccb31882058c7f54583869a17aa14fcc432916061c0c1c29f03050e6e06084db0b06030424b839b079617fe020936329162bca1cdc5c3073517a69b1948b0192061a2c1c5c301820e046598ab889b7060406b8a9887133e34245838887373fac784839b20f10d960aa836506363a8c0268423070a16fc8d49541059a5d747c641f583ea21dc005978886cb055418d93090c0a05549848f0902aa4c241b284db250200f42e1809b0b0608ac1e58cb08b071e7444485070e0a0dcc3bc871b254a423a26dc15526120c6c7849309007a170c04d8795104e4d6c83c4483870208ac66443658066055403eccb307024c242e18cc904565cbc225807d1e110556019815506ca41ca154c2370551106e006947086cb05541b29096824f049c21c439f800246aa1b2c31b06ca1054359843687335c1c788436582aa42320cac5b703290d3e21497a8855f646cc834155ad5e055213ed74d1f2d055613e81550636108c763804d273646a4242834f0c9509be1c2826f271d09f618d8155324e3a8a0aac03320d6421c13e815500660abc18d432d870a0d92157c2af090e0cb49408389870a3fac847836584de651a196c2af070232cc2858d84855f02e402e982509b509f6843827d20f106e69a981b884fb09f418d405780aa106c9ad805710a21f0a0d6c04f1e690556b578155063606b42f4429984de4b2a0d6c21d035a055418d95dd0f2a209c3078389035b00cc835418d935a5daa0aad6af02aa00cc18d906b031a4a0478485c32bba1e548438487084631b4847418d9e1200cc8358cb30b861e020aac03306363c2483585ff2c321e641cf88212ff500ce019868f065a01b6027908080670634019829901721472019c18d0d1e39c4196803300da119c1e39177080e582c22981551b620d947694155867a0f1c6a684390a0e20fc8c3866e80db0634019868f065a0ac40368ed30a0e0aba036c43910861e44423878308b607ccad682af00da141c2c1916880670634347832d063605541e38399078e582c84b8437108220fc42191e1109e461c4258eab089660fc19e83c70af219bc5088d4d2b1a068c0d686b9185234b455f80331ac6120c3ab97ce8cdf4e3c8b541558d1e055428582af83e656b463f4155865a1a3c18d818d031610e4423921b0d5607ccad686a718fe06a40d181ad09fa2e0c5988c0318ca082c12b8037131210e442387831082213c04b858308960e8464281550cde3b420aac2af087220fc8c38841109e0554337d58d076a2afc35c866f1032611a2c1d60318f2148c24085828d5756b45644271ae16497a0c6c271031a0cb4347831b0d563c42356c77b27b60d440d946aba50212de21b884106ce42aa0c6c27100ee063425b4271865a0c6c34784151e2209c475546a783e656b455546a1800e5632348d603262a130a0aad5e9046605547098e0f01761eea347d6af06591a167a785071e8d16c62d885cb08964d1476f44019c5210021bac3750ee501de1e4805d008601da33ec229198501e636b807889f74fdc27d46738a0e0dcc03a972f2cfe06da196c32d211919360f98aa08ae30f94b63439f88460fe21c1c4472f8a0392196c32d070619ac18d857123fa3a8c1178423073d15c619683830cd607cc2e1857084f3054413c4383865a19341c1466d81720a62326c3c900ba010c5cb85c3096e01de9ba83e5077e497c22380770c9a10fc254962a8c9b45bc33943838706603432642ffa24a0bfc7e04279a36e09e2326c31b0b8611dc32640758a0e1c1403a464d844e) (q (ReplayFast.packedGroup 6 0x3f3c8a2987b2299057e96590b880670054019905081f349fc7d34061863600540198061200a03e40af8ebd03cf0cec86b415fa1ae3c94802804f219a1054a3e90c1322e3e9c24b8959089617a207cc0150066435c7928061200a0c6c20a90e101f2547c75e40f9806600547928061200a438486b804f219a142c07c83c901822bba07cd0d725924302030c033002a415418d806101b6435c283841501f210c441f91871e4a3af401c90d72a3252ec05f932281f33c9407c947d218103e620a89591216112cb978f0e80c300cc00a90d720aa0c6c870806101b63c9420a80f91d7a00e423040f981f216d47d340f980ba0f240248117011a4a4c0659871284e0aec8f78077250219a414440dba1ae013c8664061a1ae438479284152dde4302019c03301b6018400a831b01f2057c158947d0615057e35290c728fa119a07cc0db00c2005418d8215009e057c7ff850b01f2135c864415f842a018418d80db02be142c26b82e282bf121c172813281b7036c00a815f21760c6c01980612092079c0e98f9b09160b9620a8437320e210400694a682bf0c6c00a803300c2036c82481e702be0b94158838502c60abc0e9818106a20f2c6144351882a15247d242e581f20abc86f83cb2ee1079e7fc8fff070a1054ab9884103a65f5c7b94195807651620afc15f0c2e0e1420a804f086e432442081d32fae3e720afd0d102be122c0e98f9e81b70c6c00a806105ca1294285848701b6079cbd18583218610a40b184872ae6641c41f800d032a56320f3d7a31ff1036e7fe90b91df23ad40b1842308a20e1424380db21b24a0486a852703cd0cce30b90b885cb121c0af8133009e654485b415f9ffa218486340db8cbe1eaca254061806600546fa9055063641240af806105ca036c11c8507082a10c442087f709fa082c22d869084735f9487140db8472011c1728407012610a4199850704864efc1b987052e5e01d4a4d877908b2036c62443338852105471e804d086220fc8c395e9297602d47d0815b045a032c9b196c107f6127c315862d26ae15a42b684d123e20444a1342e585ca08e6c068649082a013c8648431107e461caf485d51f39018618d8015006641240af823905ca01841e391772c16148c19e84fd0416216c8294061a0920184182cd71047a414a0cbc43710821fdc1da844b09fa580c105931280c3412421b883f230e210411c8df500c2410c8fe830480c357a47c28243008e032ca3d96f900c2580c9a284a900d745bcbdc811080c3090c214845f08ae548495a856900d6065c34083a100c10c163fb884f0dca0c1419b42e58cda3a6a11cd04904721054218883f230e21043ee884f009e011caf494bb1f3a056cb6084fd059a082c162810332765462162c0cb01be61c42258313066e410a11cd049009e6034759415f8636005482a803320920b140af823921763ac420a8431107e461caf494bb2f8e3e6a11cd04902be3a6c82484150862105401d9417070a210440f961d089608e428384ea847338ec71c823885a3013c86494ff02d606447ce42c58636005401982c52091079e2df81e6858b4c2410fd04b02bf5e8c822405f8172045c1994033802a0c6c10a84150066017c778815f0cb23a1a0afc04f1e36057c28e8f1882bf013c78d8ef101822bd415783cb1e45017e18d8215002a017c21b884125e660c474d40f986763ada02fc31b002a08540198df501820b141858fe30056087c0c08f8502be04fc53a4033802a3c0416880f9006600546fa905506a201d4b97867f0e0a0dcc283877905ca02fc28a8673036a60b4b0f947b2eba1aa422a9533279a017cae291f086a303e410a831b002a105417b98d31d6d0bde21b884125e616fc350932085a3085400a82df01f20c6c10a801507e903e618d8215082a00cc00a8df520aa03e41a882d105ee3c7c24383c914225baa200ca3f2ed63c9a168c0f906e63c64bd18f1f0a0e5cbc03a82d10082045c0d9845d08010d4618d801520aa00cc10a80f905bf013c78d40f99bea03e428383730e0a1de417280c500ea5cbc16f867f0082045c0d983510802534407f876288035a44358987120110bdeb9780750cfe0dcc38282e50a0e100c643949b2cfe2c2a16fd72f009e112c20a845b12b242da07cc0f905be4f8c185427ba76e01741e48043250209ec1f28401077d0b7e07c8373022e0c2c03b92810cd21ab40d1828920963e140a3987b02d621349fc80248513045c1b986ad03460174344936328fe0fc492f418d822e025406584772df255dc17b931f266a151207cc289053e42ec24380f90b6a3e6a07cc117008237d4b8680f90d9661c446e844321860c4c0c6429f8c06412a144c04f082a42dcb7790c8843f125c020927f019617fc621829f039a0f2c0f84215802a412203bc07707da0b7a062c3e507e23262019c01520aa0c6c82180330512412424a821f018a0854948421fa086013c28b947d1e36013c10f8ffa8a2f3c6410f8ff8892b0a2482182150a0e19f21fac217009e146475943658d3a0f0a16fd6ff0792010c03b81f7057f0fd428b925e843f5d0410f428985123c0420a9043042e125485d98d11d6e410c24a804f2192085c1e497f685133c7410b904305be4342019c015063600cc15f8288855f105415742898182410c78e8ffd042e052c1444033802a0c6c01982bf857e) (ReplayFast.packedGroup 6 0x96208fc427228a1244b3d8e7500ba109c101947d222e50ec8a8811f0ec50d5e0ba81b4854f0a9c0a3951105ff0d447e742a785fe416c1b9821d0a0a02743ce887f11120a9c847434b8b2a2d5217fc427043a0544372809d0f3a1e6c43f91b52f4e54447e78489095e112c2289117022e0f2492f962b2e1662420a9c2ff02a6416c1b9821d0a0a0d2c38287790e36045cb18815b06ae109495288892ae10d2e8a2837922490a4622584c282a70874148814502a6113cc1b4153aa22054a148c21d0a0a02743ca9187104e0a44965914509220d2c8f1815e869757ac929847d26390a463ca91870f3a222490d829085ff08c41b9850505fe051ca888fcf06f23f0217fc505043a02741b9834b06ad057e88b815f220d0a468968e5f1cc20712118d05b02a20874118809c8453423411480e30e56141410e82ff25020a441b980cd1182554436b87050dfe45042a383c33122443a148d05b01c608a417f821d26f20a441f3879d013a4a2c073947d1f750f9e145905a85234a0410e80e326f20a440a288a91f950a4610e95dd0f2a1ecc3ce91b32502038c9bc943b22820a447e542ff85fe0dcc460870503d50bfe1f382fe866b149c19a42ffa0b6087417f809c87cf4de407383b38082132217fc7950f661e748d9821d26f20e848928fc1052320440ad8f768453038c9bc872b0a0a0bfc940822906e6033446095510dae1bfc2a39891021e3f34b0891148453038c9bc842b20b608641d98fcd04520a4496f43c3807a21ea1d9d05b0dca043a17fd37905fe44ac2ac8fcc85ff4de410e82ff06e6230436b891b1f82051c04e879b236a5d6a17fc21d094a4de482d80e707663f0404e879d23660bfc1179282876712949bc80e7043a0e863958505083e48f404e815b0f2a187444e4379846e16e402a92cb2c7e1e8c38d87f718b61de21b3c23704321e8c3d487f7243652741808258846308c41abd155123644b21a5c79d111221fc153d49d0dae1de438d92a482a73f3c7e081531f750a36118809c84935674bd342318f2a461c3ce887f2f4e4b2c89541eba28643440aad125083e0fe2076d05522ae44bc48d8f5a81c700cc55180e280231714118801081c700cc00780e302e600cc0f5815501c6092425285d31326013c7a78dcb0d0a1c0407683e71a9909260f581550066038ca19800f04923c8c7938f21313e3c6a124c1eb02aa09240278f48849300cc0aa800f03d609240278f472a7a20fc20d986a8493013c7a641eb82aa038c019800f03d605ce08b817283d73d4c0078f5908423c74a198f551e8a0ecc2eb882e82ab00cc071800f022e05cc0aa81eb208e013c0aa41eb83d6013c007811702e610b20f5c415001e045c0b9843510820d9c26d41cb94e62c0c23f847d162a16a457f41558066038c0aa935f022e116ca3e97850a820b04070828d0d3239f403a91ee82ab00cc071815521a6434424390d3001e4364210943321aa045c0b9834b218e11dc1c38465076620a4416883310ba13543048d810aea33920aac03301c650cc007811702e605548a69127235a45220aac03301c60d440aa4173880a50cc1e496c72dfe624402e84570a7245c41e18b8d053619ea0b8d1ad1f9505560079159228a121c0079145041e39d473b8155042a3f3c3ca938a82ab1014b86844b08be115caca941b02a2416c381947b18cd038e01981550492038c82a8df51e3a36fc0b88c711e3d05c679084871e3205c43578ed882e3045c0208dbf1bea1b6c0ad817302e24f140f68b811e35038e12481550066003c2e981cb1326038c0f58f431b8a31c20f5c5d31326133c2e9899303d610dc420883f103e461c18d948102b605ac36d8eec83d7375c6388f7081c70554019800f039609240718f411e76045c0208dc5009e08dc79a8ca917023b740f583a081c7055478681550066072c0078f1301c63c2a124c1551e020554019800f039609247a18f411e76095621c823730d620fc006918728523b7412a82a6849305540e58033001e626478a82490862210440f831b8e02141c26197752a190a7e22581e8849305540e58033001e62641248f69053e3d72124c03302aa3c540e5800f049210dc41f918701c608dc1fa94291dc50a7e1ab956684933d8c5d183f502d63baa0e5cf0902ab00cc18d81cb0812055482a85070e02526c00782492c5a42f4861904f1f3610c4c1e848b108228fc419860906f1055618d80330396003c14f84d7001e10dc41f9077009e10242838701293605547c4960520ad0a7e019829f2146141c124c41904910ed62838248853f00cc20a890b0862082c420988f0e1a1c0427c41cb863600cc007844320aa0a7c1da81cb20890e8608b804108a9072e01e84152ace242c218820b1082207c36183a103950a7e221831b0066003c14f83b5a1d642f4b9f90dc853f110c82a831b0066003c14f90bb218654f441f987b0082045c1da8f9a88870c6c019800f0886134426bc351223d134601e83692e0a457a221c0330886003c24ac35120e9115636d987102e605c45164443b00a0c6a1fac11700820ed636d970d019661c4a1396912eae5b6c0d081a30d590c6e019831b20910e862918c4686a308dc21285c5041e0d9c91787a3073d0c6e007908f254641aa172d125235a4502171c23730790a2601e8634826b04d487b81451f7904d60a88134842b))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc7cd88c3251501d602790b7219200f41d99663219d00a600880e3005201d4227820702a6458c2558f6482a7013ca8896af1ede3f8489e814702a5094e1b8836b0541081e2278acb022e14141b99833036605dc0bc804f040e094c0f4913084a7013c08b850506e606cc0bc81773066113c56581e909563d1a103c1170a0a0dcc0d9817902ee60cc56595112d5e07a40278f4b040e3f0a0f4c05d084e0f24c4894d1077e13c4aa84003828e496c001852e80eb00a400880e300ea01f40f496af0aa6458a0f4c01101c600a403a807d04a601f4a8881e880fb141403e4075802201d4171d6af2159094e7b79707224107a60f48eed1e861064bf141e988325bbc7df8147087501d60088029022e038c28283730366056c12981e900ea3cfc14f8f6080eb14141b9983305de045c0d98179159605dc21394d105c65cbc03a844b2d2258cc105925320e50b8e2829833022e06cc0bc8acb02b600bc06682e322c10bbe02781170a0a0dcc0d9815b22620a7c88541e985de14141b981170366056c18a841906ea5cbc22581e91e090dd62829833022e06cc0bc8acb02ee109ca68802f1e723d7c0668739267d0c560278f471e6a0a7eb978419053d0bbe177850506e6045c0d9821d02b61064ab88889062a1c14b9788c10ef2112c38d92a524a641d218ac5053066045c0d98179159608740179573019a210432b92f3046e577488e42ef843a045c28283730366056c02784192ae2222413a83b30e0a1de438d92a509b509d61ec910884a7038c014801104ea129408b850506e606cc0bc815b30662b2c02082ef00ba109c017877d0ef61bfc278861f077e0c7c041825285df013c5d1910a84eb129420780e3022e14140148373036605e40bb815b30662b2c020801105de0bfc02e8427005e1df43bd80cd062a1bcc37f84f10c3e0efc1e28275063e020cb3e82a1130e15ac26642ff809e2e8c79a42ef894a038c08b850500520dcc0d9817930662b2c020821d05de0174213802f0efa1dec06686ff09e2187c1df83c5063e020cb3e85f885df087400880e30a0a013ca8882ef040f051c5ef402981c65444008820720ce0bfc227871500520dd48b18f65043649ea1bac3751ede49e4b3443758dca2fd217fc20700220bfc7b7912109f201ba17fc011040e013c833821b06ea0bfc7a74375840e419c10d801101c6544493c849886df013c76f928f2abe172a1abc21b02a249241ed98ae866b12ac83142918dae0a4217fc22b19620f2c2418cb31e090bbe7dc806f1dbd0a9e0e29132845343d4796928f2ddd081e07185050456081c1778cc2840f56ac661407f8a0a02e408b81b706e601e2008c011154601fc8484175a0b61c549238149151901fe0718505002202e403e801100f302e401f93bc8023038c03c801120aa37d471b850500fe5cdc20494f70e02526c0ba943308b2114ca8493e70a7252142cf872906e905d682d800f21b208f4103407f80fe056686884052866003c08b95111f3e12240ac90c7084e497cb7f98910a7245c20acd43321aa003c86c86532c9501fe85c807f21a103461e5876302b258f203fcf1d07f24afa008c0111e1100b6213925f0cba5bfa008c07901c6004401697370922416ca1082a6805b004403c80e3005a451c0a38228805b0de4282870306e61de43be87290e5e00b4a1983f5084100b61bc87030a0a0dcc3bc872f0efa0dbc808802d005f109c0208117036605dca68969101c219fc30f402d8e0614141b987790e5e1df41b79011001e0a54b7b849d02ea0d5cb1b802f01a251cc1239285023a01fc016957d07e6161cb1d42958d2a421a08fd145028e047a008c079001e038c008840905ca456411b82ff2866454c8d6912f084e497cb7f8335052a4f5a17fc00f0c010b962489420802301e4007801106a2456216ec2e522890046071801100f21c0c28283730ef21cbc394877d001e045ca8893290366056c27884f305ba0bfca198421ad222ef216ec05d077e0f14041967d05b90bfe11d8795230e52040b8423baac241aa0b8d145225a50ac88b415988de11ac2af8567248608ec0ac401181c6416c03c800f022e544417f9433080a0044213925f31225c2cb7f4011a0b6003c0b8842105ca109410c80108843003c20dd3e1225905c67e081711f9d0bfe00782ff06a2445a17fc21905fe00f404f879d2366003c125974922890bfea88800f05fd104600785c887f3051c35e407980f241221fac50502ea045ca3943c3aa223e7c24483c287cf0e1c24487ff109a172a1e1c41f00aa045c0d9815b0aae000ca27407980f23c221bcd51101cd0cd692f967d17510b9e940872b00ba14141e49891269e0694aa8846f248501f61b9932880f3038c03c91571cf639e410e807d2a223f440a391470922140c8f1911905ce22a43ce879522a6486c4449187038a456494080ec854f0514114d5111fa101f603c9157043a39e473d809d0f3a1e5490d8889230e07148ac807d2502454c19a911902a70f245e6407d81da01e6114807906a2455203cc0e30452054c153821d00f20de420881dd0082045c5c09891210e01f48354379a28a5cbc110844b080617ba03cc21d20b601e40a2811f0b7208dc2128367016a0004b0c924f0f3a0c0442a411faa223f3a03cc153054e0874282809d0f3a21fc90d8889023e08dca4e92a500f2) (ReplayFast.packedGroup 6 0x4b0a08fcf59023e05c20a9caa30059014614a823a805b0144828802d02ea51f40088169005a05d4336805100ca054c9408f11038a106421a90972156210441f82370a1a4bcc8c38b932bb5054e1e48037022e054c84e41c5896e14aa0bac16900a201b20b4c0512119054e098989081ef1704006893c80a300b4c06802d00a251f40b4405180a23c0407b8051002200b40b483c920961b740a99281055a414a0b4c0f700a20c2a07bd04900a300b4028816901ee100cb7f8523083253aa07bc0f7073601420b4c0f700a200440168f0b0dba0e6c1e48419085e211c444815325023c4c08e8311084e153cb1e41538e7e00dc3518d632d4a359203fc04f00fe3d1a07bc4ab00a101fe20c813680a3045c016807f079a010c00880510792421c22d873f191a100caf984a92e1211c407b86a316d235d423e8d8281ef17ec8a4407f8b860982028c1170022170c25280f7005a1b7425280430e7e014478485c3094a01fa098c043069501fe7c6829500fd03de39f905b0dbe08ac07b402d826241440989045026200b40a9930900221064b36820b02ab10bc420884f0fee207c82586dd06bd04c60989073026200b40088153261202e439f806d3046425c2288aff006e5b6499b4153805a054c0aa90c108323c9401e846082ab054c82281531e0200b42c9806e82a704c401680111e2241cc0a9815507964a0420c84350732425c8558d4d046e140c2d5909e82ab00f439f841900de559cb9095d116f2112c01b8041022e621cbc180c90d46243c6c78b690a0611f42398d8282a7013c8e5806f221504d611b85aa82635abc016411db1323c347898237021f16ac21a40f78e2a332a071c4190866210440f87f7109e0ce42ef832b1ebd00b6824802d21190346c38831328d100b68358011005a4c2401f80d101c61b7484340e3822e1cfc02890871f1a1144244887d2559034601680b900224c2482d86df0e7e1c548438d9102ea609c284402d805a423204cc35b045e190a016cf090022043c36e86d7005a1cfc04c80d106a2081448d91170846441c88892810a06603c88996d93141034610e95dd0f3a486c8d9822f267a096416683530c5d026610e8e6b1cd2443c45495dd22821e743ca921b1112461c0e291452502055203fd1b7329d0146a8880cb28f61424a13870f1b2100b6784801120b61b7c0874029b0c63d5a008c02d0052004405c8875081a0b8c82a402d80522a8c071807f005300440718029001e00b482a804f00a250cc20280991e9e3dc421383c924be5bfc11b91c319c102661a890ae80a3415400780511e8610647b8986b00025c14ab28f6508961244281901280a3415400780512e6e124428184f906d2448c2aa925280a3106482a835122ca5bbc891402d802200a400780e300a2026401682df0022038c014800f0132174c4c9802d00a2013c8678e2f083254f442080d105824322068c04f0a0a28fca8881311f39026602880110052003c0718f010a0a0b9404c84172a2255cc420904b2dde3e6c51f813081330a24861405181c600a40078051013200b6202802c8133038c0088029001e013c282809905523d3204cc0110052020e007836909b5014607180110052174c4c9800f023a034404c85050316045ca8881351e823cf476e8dc11b860194a9e986b107e014c0288b091a9a2d748c38083290231fc0b481e101ee0a0a09acf132a7a210440f831b01e361ac00097051e15034602e8427040614140684099823a038c0088029001e045c21395110a0a054c11b953d30d660f432b88410002056c10592f3013203c40d98373026a5c5c291952d2d1217f20a9d51120ea2b4401e84192ae6392cb9288410416148c97985fd01321c0c882411d8022013c014800f023a10647a68f352a7a61ac4208001103e559c18d8f46823b004402780e30a0a00a42e98993001e045ca88811d083207a411b953d30d660f442086570002056c97982192fba02646388153036507a6027910d007a559c5689132823b038ca888011001e0f3c20c957310824bcc08e8237048e33820a9c37309710476027910d1f8a0ed4ab1913280eb159c0f6811d312100be73382a68053038c014802f089e412c00880e3005e00a482a85051bea544408b807506e606ccc19815b009e054c7928fa7219a10640a382e72ade54f48784153822e14141b981b302f205dc0ad98331bea54440f4804f1f3a3c6c20c8217000501d601780291bea41540719511022e01040088c8300ea3c947208fa7009e122486684270792497cc4882e72e160eac2258f0f2b2901d601480e3002200bc82a9511190614146fa8117009e01d46df8ed91e360b9c244840080eb013c82186e51bea085c04e879d0f3621fc8da97a500ea0174213820305ce172c7d440758b963e72017c0e3005241540088153005e01d479290c121c2077e01e8419073901d608b850506e606cc0ad80751e320a7c78f4075822e14141b981b302f205dc0ad983300ea077c85d870511820bacc1e41df9bea109ca68857f006d01d610b8074805f129408b850506e606cc0bc817702b660cc6fa8041040e0174213802f29a21df43bd80cd0dfe13c430f83c5063e47fc5dd81df19925d2441b4207809e2e8c85b41538052038ca8880112086054c79290c11f4e10640a2930482a7038c01480111e02410c10b95110832)) (q (ReplayFast.packedGroup 6 0xb5c0ef9042818b0034047803d012e392cab984191aae2104ab292f30896558c1cb40b78cca392a047c00d209101660d980810369012e145879c801b0034984804b1e0a012c02c8495001e12ac8394059a0d6012e025800d2612004402c8f09011e091c06283cb02d202dc31c8f1501a2047205bd3091e2636cc0088bbb044e18f4788873f0112535405b97a51e061f8cbcd8301170d0346b9b8050818b047c31d87011e2654f4c358841064a000440f820b2c35023e00784ec8113141c1e580c52e5e0dcc38287632c7a10fc19183270b1a157c34691f10eed0166b03804b00b24a8c8474059807a0ebc007908d0502602a025c00d2612012c02c804b20d6013c20c820506a241cc007910c8097012c00693090736012c00693091e11012e044804f00960d44841404b8096022601e940120f101660d68f3680a30f2c09680510b22054a028c3cb00ba010408b88a3025a4dbc2c884473085012e027800f001a4c241cd803d2396392a006c00d1546003402580b9007e004402883cb2c9e1644068963c80a30224006404b801a2a8c028808f00a201640068011009e106405c803f022e599405280230096082c06f844b086661ac420908321020be431b9084811f013cb57913080b3003405c8117079e565c02f91a5011e016c0e3400d80b2003479c81d706a244720ebc05100b2003420c8f39001e0814839400d80a20164027801103ae3cd420c81e11e8208dc0f7800d0c720f2c7a1842f108e16ac4448f3b084e5d8cb1e400d8022014402c81d703c207bc7a08419023e0954ab98f3b30d621040068f412a22162a0f7cf41046e10640278f351e7e18ec1e581e91e76109cb1e854f04e610d20f4c419086e121c636883e83c3014402c81d7001e5abc79f41d783ae01640289075046e55ccc35983d108200040ad92f30db663fc7c441d780b2003c83984ab00a106be8989619005f1e548c3879d1112486c732802f226105c68c4948080b301640eb8f0a81f7045c020805d01f5016608b804100a200440b8839b00ba016407dc12d0796164407d405980a205c40088059035e003c20c811f2c5e10cca818419022e05d45d1815b0366141476b816928523c320d7c171022e0104028801103c206bc1cd805d025a0f2cbfe80fbac7a610c21380fb088e22b406f41e1906e10642d68432835f013c9408f0680b306bc02c800f00a2075c20c8f2f02be3d8a0ebd60700a10716027907a835f01440b8841902ea3c0c34b8ed682eb5c3436d844b03dd05c6b83805082d308dc789415f861a10ca02cc11700820144008804f00b2057c0b4928f1e8e09d4898415f80b2045c020801102be05a602e83cb025a228c2c8963d3086109c223936e82bf0144027928f045205a40af98031e95057e0af836e82d3014436d816902b6054417f415f82a2057a0b4c04f2102013c783815f8dca057a071d28d20c60874796405980a22eec02c96af02d101665dd805102e232cc07186e500b1038e65994e501c505c6ba48f1082d301bc7b0415f807a49c421d40598f023c0a02bd42703ae037a028c051154641ac843815f0022015c39f863d00a202e40b495f707ca0fac41a80b92bee00fc0b081172cca008c02d80592aee509c06f825305425d5c0db84ff0a1105a602b905b0dc20d6c39f871502be004431e928100a202e401f811700be59942d385a300460164985936f01ba495415c8d33169611fc6a04057a122057c0288057002103461f293a480af18dc05c803f02c2045cb32802300ba016c02c80df0caa490c0db81af0a0a056c843803f0172029443a83e9022e015c068908d1f920e14847829920f1015e82d8057225665548a540578dca41e402b908882bf0144044c0110c76047c05c803f10ea045c1f283e907d6029411280d106e601f4853932920121d6c04483cf00ba4b9cbe694b303e10226044808f00b607c20a9c4272c7904b602083a4823f1904007863e81331e741c4879480a30144835408b801e18dc8ab4051825a3c22016c5c3211900460288099005a003c008808b023e4c2420484912e6e140c8218153048e05a40af99251e4d057e0af817082d3091c0b4417185ae430a0afc8872cc1054e82190b921b2631c78e411f805a2a8c04c8f01013241140af811e81330264028c051005a1014b7f800f022e05ccc48842704e10266016800f0022022c04c824702a505a61758ce882a7140c1178ce8813300b45518011013200b4045800f02a605a40788f0482d3132c0af906d2a7a210441f85a125e6461c1cf98fe82bf5c1c6a8806e82a718cc83a4099805a0044045800f0132054c9849737048e08f482d8223041a324a0a9c02d1546047e008802d01163c24843951120d60a5495f40998c2200b2028c05106164124028c02d001e014408f804f09b60d447834051805a0144c068f0906a21842028c02d001e0044045805102a6013c9849737083202641a88f35070a54446e48dc71e5a0c1c76f4099809e4c24b9b8f4d220202648864153802200b404580512e6e416c1ad9309082208dc0af8153220d057e96597c10f51054e3218f4480a300b40078051023f02e412398f280a30144008802d0116013ca888f07009e41ec834803d0832013c04881471f1501460a9802d0022022c0079511023e3c2402890870f2a1e6c8c391b502be4b2c7e081470912) (q (ReplayFast.packedGroup 6 0x434c7cf800d005e0264868850506e6023a04cc4030441023e0a383c2811701e4025981d1f3d012e045802f0022047c00681fd009501e6824800d005e004408f80790096022e1a8908e80f3100c0ab404b805e004408f804b00f2022c0078097005a0a541d0408b801e246c8a5407987ea4222025c04b00f1022604b891b005101e6c0e8f8c8097003401783af0022132c007809702c211dc025815b278a121c0f5404b81965be4abb970d28f64d8c1f883fb106a548498f8545037a098a017c04b005e01d60069433250201d2017c00d00960044017805f8c76016620296ff0a72045cc48805f02e500be0179043001a012c00780110852497c30d808b023d012e006804b259a003402580590022047c047863a80970034c06802f2086016403c8089001a50cc0254089801a434486c8089001a50cc91d90d680f30034c06802f2086016403c8419009e3c6c25a8285315d01e6008863b001a435486390d900f20226c068f1c80f34344006815102b2434ca1190610ce101660068079259a003403c801100b2047a03cc00f005e0034824980d005e012e06d804f2192410c0278f1b042e0222017c00d005e0f2402e804b00f201d600683c9008600440b0863b0c7a0144c48811501321a742c280752dfe0eac1f283e90ec659ec8f440998792017492f9843115a15c2025c04b001a00bc008800f250210a408f925f0c3610641e4805d022e498c0ee92810852497c2b4866d00ee56f49d085053322056c35a408b8792017408b926302620694940970f0852497c2b4866d00ee08ac9d0942d03e21414cc880270576509417e404b805e022c025407d82a2086404e879d0f3621fc8da807c811751f4006404b801a00bc1e4805d0096003c03cd433080a5bfc08b81730a72498c02fc42722e2497a025c00d005e0044025863b025a01462c8859b24be0f94b7f404b801a00bc94083c9034a19b402e81172e1e498c07381dd00963d5c107809d01621e72025c05d001a0f2433681a525025c3c073905b009600343368f088097086c025809c805f0044006805100be50cc31e8079259a1cfca19928f301a013c071807f005e44047288267086101fe027913b1e9608dc457402f809e00bc7a68dc704ce54f2017c04f06ae06bc899802f000202741b391aa80f3017c0068051286660349668079225644941188f4480f3014400692cd301a017ca19905b00f23d647a882491ead01e682d820f00f2450c8aa8151051901e6107905b046239ac7349145259602641b3809c80bf01fc00880510c6e0034947804f079a50ccc0692cd01c6017c1e692cd2866603402780e300f2022c898842f116a59a2045c3cd259a50ccc06804f01c612ac03c407f80a201fc82d800d301a004431b8f5b06b650cc7ab92cd048a3d4203fc051001a4b34c06905b002218dc1e694330086083c04580e7013a1e743cd887f236a07ac03e807e8117045ca88970d30e24fc42849407169901fe04583311f99014603f8051001a603420c804f01363cb430591008137013c04d83191e99026e20c821931ee136a03fc00d0022014431d811f00fe023e380850708b6130a03fc00d00a201fcc068f551e8a46b47ac407f85ba416c0a8835108350146008811f001a0164006800f00fe0144021980d009e3d1c7968f4b2ae6210442787f7022e16c2028c011023e003402c807f001e0034028980d1ead014682d807f00224a3c08f800d301a3d147a886e500a23d4c28293790e563b841bc84890dca0f9c2db83b9109a12b2028d80d00a101fe008800f251e047c006807f00b20cd4027820f09561584898407f8022047c006807f00b3141c08b97f9089e4d7c22d91f52b76130c070876700b240248f7407f801e025c0f5905b041e004408f8151013a1e54413807f011349241f0827880ff003c89583a126b6452a03ec1510bc262e42744079809e3d3c03f8f4a80bf43fc833813720c501467a88487084603da006c0d100a2003485c807900be013c85b83cb002218e482a800f2186106407d9737217a0bac087405f801a0144068807d216e0f2c02f8051001a410c03c800f2172106478c8435108220fc979918705d6084c9a0407d80a2003402790b880f303440088079079601f401f80b92c9e57dc2c883e52c7901f6028800d2182034403c9281218642e428f8f1880f30144006833280a301445518051017201e4b36820b011e4c24006841920a2055410f905500fa413203cc07900a30344006801100a20224007863920aa023c04d9737013e10647938f21085e20fc0ba88392afe3b6204fc0510112026c386808f007a392c626843881130034780809b011e0144068800d00220c2c940863d2e5e1884044409b801a03147804051801a3c0404d80d1002200f40278051016d026e0068f1d0136410c00798c721b1026e006809b1e0200f47878e4a81370044006904301a215e471a8e311e3a435c10b809f21a2047482a863d0dbe181c94090c7007a026c92794e524a61e542dd85bd0a5211348c3882711064634ac3886f049d047601e800d21ae004431b850721b216e4927829124a5027e01e81510dca027c91c879b07c246d495540d1801a411408e8aa301a20034780411d81a2003408e93091e01054e20c85af08650476047800d006e24e482881c92095034600690450022047c006808f018a) (ReplayFast.packedGroup 6 0x189a04fc417082a43aa045c1b5011606da04ec41900762b6cab281030896038426193dd29fd026e2dc84172a7a211c444860d107e461c01d9417009a167456d97012a8e4d4407582b3048208fc8c94099808a5b72047d7b3000d022e0ad81032bfd001e74d90450132001c045800f20a2013c8238419011615bc20c80932e4e6414047408b811641446fc80d88117022c8294007800e412a04cc099060a003c20c809b1e4a00e49ea9005089e43a421b883f230e4d44af4815b01f1026e20c98d3083210cc41f918726a2056cbbf95e929063c842278ef08043100c40d8377078e005c010869f074e4af419e4099800e3c7c20c8099001e634c8704099800e08e2045d35f2e5a148c105885a80ef5bb47c7406b882e459a009c69f06c9001e74d830b208a0c1403b800700d607546fa84070126165c04584fd0416013420c84290866210441f884f0fee1f748c380b31bf23e142df84890bba5404291801306c6048c104408f886620fc8c383452099022e007905080d7001c27e820b001e101c828806b26f2387482a85b70a6a10e2035d04d083201340079051086620fc8c380b302b621044279547045a011c6fa81970dca410c06593632d825be424f95c300d60b1203bc467000f001c045808f0832547c00780772009023e778808f009a641c790849d28ee2e9a047ced92a0a3bc2045c08b000e1064a8f97e5200d022ebf28f26800f02fc0458305011e062c0078099085237d47908dbf1db2106402684892ae6210441f9187016a02cc1168165000e0f1c1bb856301a62bbc26f8630800f10640078f25000e529a04cc099007201340ed82f71f4d0266ca68ed8811f17b4ab94007800e023c47c408b817e0c14007808b0826544403b90e88117003c04582f720a1022e24384150852003c0c58df51b7e3c940268437108220fc8c380b5297605b42df94a70d4223e404783770ac6034c045408f920636f46dc811f17921cfc474854d29f1022e2319187107202d426a822d2f29022624e842b072101668c380588107188c21c407f801e3ab202cc16300b211b4ada4079801e01b200fd067003e417a03bc41931a501d61e391770a6e582c203809306ee0cf42cb81d880bf12741c84059890e5b2202ac23d06d9012e08f850f161100d639f8637006500be21383cb2c7a01743694027829e009a016c21904363d5a014c33f06865572013c1630c9e651a00dc00d004e4b34001c02700ea0034c06800300360b7c78e401b8006009c03a800d2866603400d804f2d5e3d2a00dc00d004e000c01a8075286660347ab8f451ea208441c3841f0b7e006c7ad86dd273a24f443b84890fb63b841e993188037000c006802f301a009c03a8f45006a107c02a8f5128663d5c1fa826d1dc1004602790c88007000c008802700ea0c2a008d0490007006c0068027286600bc01a8075002200a431e83f50a0a0dcc02794332396045c0e281b302b6000a014c02700ea006c027800d2866472c1e680110c6e01b4027907b009e106409b90848037006c013807520f1006e0068027286600d403a980d003600a40f5401b805e045c0068027079a50cc021801102c218f470683730a0a06cc0bb817903da55ac00d9576805300d4a88800d004e50ccc06802d00524f82016c011004e00d42158117001a0f3402181611c1a06c4016853f0b36498c00d802101be115c1d182aa805b003401383cd00860eac22f84572b360fac0088637006a10ac20f80552a2200bca19980d005a01d40b0804b03ba1644b2b822d0c621cc4387822701122e6c076404b822e010c931801b0f0a55dc27f956a806b00340138075301a016402f82df00be00340139433301a016403a804b009e00d202fc00d004e50cc03a980d0096016418581c5009e472c03f907d009e07a48414059804e01d4025800d2866603402c8f1d1eae3d147a88f531eb20e1c243829880b34124013807520f200340139433005e00440258075079a0584c06802d1c1a063402c8795052a027202cd18725960852025c011004e18dc284800d00ea0f34021811708ee2d34b5894070036037201acf491e8e3d2c0f48f4c804f004408f802f001a07f401781170022047c1b9800d00b214140d9803500ba0f242139891077e04c427887770e06009c31d4035806a004408f802f00b2013c08b83730a0a06cc0ad804b001a603478d8f470832017c0078f4d2a46520202fc04b001a00bcc068011023e0fd401a804f1dbe122420c8f1b022e0dcc28281b302b606e47a54059801a017c03b800f00b1017e01a800d301a0e6c025c00d0022012c31d805900be0044025863b001a016401a80110096020c31d404b801a00bc008811f001e009c025805f861600d2013c05d0852080c013404b806a003c0254003809e3e2c20c80028097013cb579080806b0044006980d009600d47a2805f006a0034017980d00963d14008811f1b9e003c013c42924be15a430d83c900ba4d3c1b9804302c201dc9d0850508d60fa4cc892610d6e006401382c907dd00d68248011006a18ec006804b00b241e201ac079001e012c0178011023e0dcc006804302c24224282872b085641e402e83c9269e0bb492f82030ad211aca3f93a124c20fb4cc88777006a066c098801a80f3003c025800d099601dc32d912a80970034c068f090022047c04580790096)))) (q (q (ReplayFast.packedGroup 6 0x4c26d804f00264204009806b0266001cc068013009e147c783406b8026013c03590cf2d5e44ea035c04f0026105c03590cd0872049c958883f226a3f0c8c396ed290101ae0098051809e00ceb5790468027000c0098fed0026426407b80130066049c849403381ee004c04c90dc8027000c0038013012e03e40098097000603dc060810e8027004c0018ff5000e004c0198063000603041e48405246201ac27e85f1048e6492019c00301ee020c00383c920723bf4802903f00a210e409a8014802700cc00383c9080a48c42a08539323e112c031800301ee017400980c101f610640038073008610d4420884f0e320404a0a90a08203053cc6084fb1f6d03ee003800307921014918804300c6030403580fb0be213f207dc24719d22f7c0a798c1046e410a035c0f70006142a019c0f70006020c03580070792043c21a80c11082582c028884f089600cc38c873f0a1e03ec1f884fd01ea06047ee8c3881f70f24b05917700ba497c1df970b01f503de0018083000e035408080f722c23d841b490e081ef0404001808301ee04448028369207d04460018083020203dc088812521e1044600380d5020203dc20b8bbb2de103de07b8101800e000c06a80f98182018a07bc003000e0354213925f0a9e020c7b68f25082e03e2001c003000d020e041841901ee174c21a8841109e1fdc08780c100a200cc080873f21c643747ff850f0e3e058c61c8cf71b2504062e980510066001c1e4960b089604045fb90ea821f043c00341018ba6001c1e4917700a2148c2ed80328107040484c81011fea020c080800701aa001c77f805d084e497ca3f80072e9a1a247754101882e16e4003842724be153ca9e9373108d03de07b85d3000e0404060810f84f618ec025873f0065040620c8007079245dc29194ea80a3001c1e4960b22ee017431d80510b0a498c8f4984281f747a493140f9aeee54f207bc00701aa109c92f85d3042203049b897fd054503561e4805d084e497c04991772c165c2c93194a501a903ae11781f5232d036e1bb8661004101be06d8c90803b0614080400780de001cb57801c81a3059cb11409f886e447a00ec01d013e3aaa030c56301a618dc0588060813f0074075800f01a2011cc608ead00de027c00340eb803a003c0378007087203ac1928eac81d7083c74240db989e32aa068c06f1d3d03161178ac481172eec113988b0c9901be04596af003a01bc75540b1885602c205dd34f069e0f5a05cc41730d60004ab24053846e4cfc0278417070a54f4c35976b3096211c000805311125c94ab292a50a521494b11843d270d01feafe815d02e101be037801d00fd01be0378e1b0116007404fc439061a3a72037c00f003a027c746808b041e003c00e809f00de3a3204fc01d013e3a1205bc03d2a7a3134b31409f86d2022a00ed1b100390276a7491b88017125c1c84009859e057409787a329fa002c004812b0411026e05c837a8133058c3ae408fa4fa056c5d1408b9d360076003809f003a106401d808b011e505c219883f230e0134b80859d15b64d44aa381c3056607943e88df70175023e874804d2ae653fc420884302d6207c3c880991f4d022e003809f083200ec8289417016d0076045808f0186475c045801d000e027c04e80c300760e5404d8579083202de02697010b3a2b6c219954703860acc420883f03ca4bcc8c387d126a202ec9908dbc813b3c94c6290048117001c045808e8137047cc14408b8a06027200ec08f003a030c8eb8007013e0074061873f011e00ec04584190066036cab28433180a23cc225884125e6558404d870509861dac05b85d916361204a2b40b7a00a079c874408b811e022c07588108137410c10b814b2009022e003809f016e007401d8e4b318a287200ec73f000e027c047803b1bea141c04582bd083200ccab28433180a112c41f85232e5e5b14aa995270986461c37e80c525ee007401a8cb320a1007604d863b0abe0894290801d1929031671f95e91bb9022e04785070e7e001c04f803b017e031420c80332aca112c26187670116001a062c0070076619c0478007017e031406887670a0e022a068c08f0a0e130a062c08f017e37d406880c481db10ac2358563201d034640881770a0e129c395955b08565c241f58cbb02225faa062c007011e027cc0780bf007602dc378972f20861244b84951107ca59ec9708a891c960bc456c409b809e433404d90ce816f3c9c04d8f24813f023c0688007016e0314076800f072a41540ff863f0076003c04f95650896013c252804523ae5cb42fa84c315aa06a406f8023088e03dc16890ca81ef0f142c783be818b023c0688007001e02dc04f80c5056103b604782b101a3003c05b809f011e001c01d80d101b655946028e4b0896148c10598590549036e790833b1de10346007809f072a034482a84bd0c7e10cc2bc883f230e036c79095e90bc64d4206dc43310861e4441f918710824bcc60285230076559422591911c96558410598592086051406d927f01d7056ca7f40db9bb645b2068c00f013e031601d85070e02606c26140b7816e001c04782bd056102e6234972c816f003c05b97e51e4e631480340b7811e001cb9b90430812003cb8495110896587441088432a7a3c9c7d4814524b102960228875014a0fa407a408f811e412a058c72b0c6e) (q (ReplayFast.packedGroup 6 0xc89240b38006431a04fc0031cc50276001912e8137000c763409980063b3a048c0031d69023e001906a80ff000c844407980064122039c003212101be001908680db000c84740598006382202ac0031c1901460018f36809f000c78e40438006373a017c03b271e1e8c40f93b104dd007e00190870006007c7f5402b80063faa00fc011006e000c984972d0416003456790488023000c784400d80063a8a003c4d900dd000e006801f0056010c017804f00060044007909932a24282001c011001e000c003911d1e82447c04f803f02c621243e798c12c6a43f2027c02b003e003420c8011001e013c01e95352131010e027802b003e0034008800f2132023c021402b8056007c028800c805700ac00f802f001a1064008800f000e3c4c850803f119a058c832817d01523e5a015c00d0056007c028c4190122013e00f8072805f198c008402b801a007c0158491000e00bc02e84270406004420485d31326003c0288f12805f013c20c8011001e001c7a6803f119a10bc880884901521f3c29e8fc4805712440088409009e174c4c9800f219e00ac7938e43084e026a00fc02f0832003402a803d2a6a007c825823700fe049cc1e815b0a75015602a802f801a00bc20c801f00f210d441f918700b2049c8d5958921250166006802f0832007c21a883f209601640364079899600bc00f806d01e2003400884390172211c228921b2f3a1102036c00d20965d342968ba2805f003420c80110006001c7829045007e10c442398c12436123a00fc00d031600bc04b80c100da106400380b300f2007c1e58098803f00f4008953d2e2e238c420852304164bccc4781cf2ac21c0438685e70296007a03cc419001a01b401780b30316025c060800700f20272059c04f002223cc05b870d0cc9027601e8011006e54f44718ad11082082c08f988f0e1a5a9499b825c8133150c00840798796004400782470f7100be00684190022001c03c8099007e2334017812702be417a017d04d31ca00ba04cc00d1e02049c786402f801a00bc8264079800e026402e80110812174c4c98491084e080c02880788133003402784190022001c1cd9047007e2334217823720b2211c1ac972d24365eaa036c06d0871024601e8011001e23ccba397250122082c2258523029661648324079801a10e441f91870ea201de0ad815d0ae50156006800308720154036c83f230e01b202ac05520d901b600680030ea2056c0ae927f1f1100360368079001a1064c018fe280e7000c309801080db01cc006806d0022001c01f88cd0832003c7f18ff502be3f92039c00d1ddd01b603c8011001e3f8c7fa835d1fd90146049809a802301cc04e960700e601b420c8435107e461c42087b500ee01441c280b300220574a1494fd2e9e122c100406d80ee024c03684270832027404c84392e5a102c2488841107e082c1bd87dd230e08bc8e485b723ed0046008909e81670264003801b0022074c7ca409980a2004404c909680db0044036405180220144003409d8022414204cc07300225d345d1815b02c6137203bc0111e2101ce008800320e5014eb298533097d004600884ab002203e40038419300200dc027851f00a501ae205949a808709f484c401180221064003806b009e010c21b883f230e00bca698053b026411a021c007003601ac09992811fea001c00d807901ee010a017c1630ea10046008806b000e00bc0399281209a386470b8053214101ce00882b680d70044080806b006e01cc157807702a6026203bc415000e006ca0b8433000220fc8c380d680e700dc99f822f209901ae00381010022006c7868037055e3bba017c00320dd0046b5780b300d601dc04e801100e6001c940838520a65e44003802f1f0901ce0278ba32dda1572008c579000e0044190805d084e0f2c03983c0816701dc003801b008604cc2138007079601741e0854f2502106421a884711120c447fa409dad5e001c001804f216e0174213928107960f04861854f2a7a211c444813880ef0404035807702a600da03bc099196610e420c8b1f107e00048c380b329fa01da04cc00700363fb2041d577094501e6003801b01f501ce2a7823d309501ae03980790202102c04983b1000e2f54105804f0b6e106404e96af000e01ac8234079800e01cc006807907364a040414073813216940038bd5041601ca080d6af01f103ee0018fe681f3000c82240f79bd6379c02940999e2601e47808db71b66014a041ceef083220dc2199725107e00048c380b329fa15da03cc0031e0901ce11e85b92a7a0624aa3400d800e000c006405180363fca021c00700363f8a001c00300e60144001c003000e10a492f856925020f2400d800f00860bb40fb8407018101ce03c800280d74a0401b403382ba6022001c06b09b6013c20b8007000600cc2e9899300d605bc039845b0ba6264c3868b9f1c0a62b2039c007003604cc8238f070bca4162019c06b210200cc035c00728fa000a009c4032dfe4dd415f93a08007004c0e280030026136a001c00300d6004c0398133082e013c0418097050a5bc2041c133082e013c2188847243601cc0419059208e08dc1ac82590416630a041c04f1e360c3479640738266105c0278431107e461c70d80732a6a00048d5904680e7013ca9e974d107e3b7c8c380591e921274a3b875080d7) (ReplayFast.packedGroup 6 0x144439f80150e7e0ea40c08a970ed61d943b8875b15362a745498a9f024f199c1ac83551a9103ee48d80b681d748ccb5a813c81b3051464b815081ab047c0ed8b14816b08742be4027812a10ac01340a9965a2c9c23d8b28812f116c0709887252a09dcc88400988060022031c6dd0d4607a202fcef900190146203928126e900de1f585cf0b9a54841d64033a8ba52da017c5cf0a61009e2cb8497012a14cca95401f827e042401c92070065002e2e692b508c61912004cc3100150016036800183c2007c30380371c36009c0028247000205c411b81cf024e0d640d84005800a1144013801f006e386c0e78009084a014408a4027803e00dc01786070152091c11e806f0152386c20681cf029e2e94285927d09ca009a01bc005006e01e2028c5c501b1007e00f818c806f4a8c008401f803e00dc2528001812e000201bc06f000a01e42dc842508a2036401b807f02aa04ac53d815b059a52043d187dd267900de243832c804f386c02f400580f202d4002808f012e03ec0378e1b039e009c02894330c0e00dc03f80d503cd01460178bec800b01e405a800506a20142002c02f0182001430381332866018c075413383ee06ba05ac08f003e01e4203802f332602d45cb80eb83ce00da05ac4072b36148c0c6842501d5007e03c802f018208dc303824717763762002c0b5000a04cc04b8a85003d04ce05a802f02ea04cc0028ef1026e062c7ff4137950a001205ac0b5000904ce099813702eb001421282372aae07ac00f4137826600141c2802f084a40142dc8137012e06e400f4137800a00bc099900500764ea47784133800a0134b99878f25e600ec2128109218a05740ad819503ca04cc0178065000a079477c80c32ef104ce00892770b260b1a07dc4a500010016017802b01f6023c0028065005e2fb4008400580ca00bc0618133271e1e8c3d287dd0f2250f40028137239a082c8d04137a71e1e8c3ee82372932071a099c065005e030c8f0804e81f707bc01c804d005e07d4099813718aa1f5c0ba940f01f507be017842503fa07bc09941fd884a04247bd82f3046e05c20fac109084a07d20fcc18928a204b20f0c02f005506e69bf881d230e1ffc24284891ee652349b14155825649f403f40d9828605748c28718805f004c06c81b9150a055401798c300f2082c9c78acf0f4a20ac03f96cb006e023c6ea80d683174f44c6387a320861c340fe40d98316036400f4155803601e4017818b0372025c00f800d009a01fc23a818c805f05540dc8e1b00f208dc0e780132a2200ba0aac18d031606e404b801f02aa10941c285b900264dfc40e87ff09125444095415580f2062c0dc8097003e006c26581e102aa054c9c787a30f521fdc90d88892f4e08440fc41e1831606e400d84cb03c213f4105800d271e1e8c3d487f7243622240c681f9846e16e495285df2cd609646af89332d3907860dc818b012e007c0fc938f0f461fdc3ee97a72a2207820fcc18b0372025c00f801b032e5e9c43b9511023a12240fc4035801e00d20c1c293030507fe1fd849a8153386c05441fda5e611120fcc42518d907de1a8809083eb08f417941ef846e07ae107851a83d32c54b528b168373004406cc35100f100fe372975a8027006c0064001803e004406c8001259a00fc00981e903720b8405441e980f200240dcc1cf119a0632004c20d001106c6170818b02ba05045b6893f1741002621280090255004e11e84250816062c2e9808f00f20844b96822505c2004c24b927f03a651a40ad831729b6535c1b0807280270e1421281b1037204aca6a80eb02ba21dc3f185250a520a1cbd2971d091900060c58013000207cc0ef83d701862a92000c001084a01e411b803f119a073c1ac972d0152082c277812a8003004c01b808f00f2063433c80008027004c06cc18b0561004e009805501b1004e01b801303cf01e48d680d68013171400441e5809a079205ac425009a02d20f2c38b271d00062dc918f2372000490e8876816b0f7cb99400982820022016c4970bd1007e037802b003e006c016801080d70c5c035402d805a386c0e780a9047a0034017c425009a02d43d187dd00f2092c095402d8816003403c802d03ca4e3c3d48889046e063403f802f0b724cac283807283cb102c281802e83c3092c096402f831a00bc047402d889e4d6406b807f30324b2a001c0030059039e00180e683bf000c33541db800607e20ecc0031b59075e0018dae83ab000c73941cf8006416a0e4c0031b99071e0018f56838b000c73741c3800639b20dcc0031c0d06c60018e0a835f000c74441ad80063b820d4c0031eb5066e0018e7c832f000c766418d800642320c4c00322550616001914a82fb000c8ab4175800640aa0b9c003217105c600190d082df000c71b416d80063d420b4c0032285059e001914082cb000c8a34161800644fa0afc0031ea50566001914e82af000c764415580063b020a9c0032229054600191068297000c88741458006444209cc003223104de0019016826b000c869413380063ff2098c0031f9504be0018fba825b000c7e6412b80063e32093c0031f8d04960018fd0823b000c749411780063f0208ac0031f3d044600190d4821f000c76541018006452207dc003205103e6001915281ef000c89340f180063b0a06bc00320f102e60018f44816f))) (q (ReplayFast.packedGroup 6 0x7405683e926c617a4a458c430caa5c8c98f84a30119007600a80a50196025402080f507e20fec250805700e20b6c00e96c1003e2f1c613818f1a55007e1879958803b4da4b91872d0c610056052805d0d1200549b185e9291664ac2e38186802b01740658041093e015c04080f28013000c28580cb00f20304004804b2502021c1b08ae306fa02bcabb8bcb05a60dfa004c003081e01e4060850b0e7e00d400a813d00120f3c577400980ba10a4285809502c62a5c004801d01de0dea00ec163152e10a40658095008200241bd81ab00ae5ee4042819d2466055455340098c32060a001c0090186475c00e91f526be000c1ea82271776166455d4003894a002403c80c323ae007400f80230092116c9ac8003191a009c1b0802d038e04b40ae822f041e5612016c11f01aa2c5457f821d0d46120478b810e8007475c28080028047030c099401f8806012422d80cb18625bec07298bb2d55007603c80090186475c00e8023005a0f440ba802706c22b74057801f07a2030c8eb8105007a2a52016c0230012030c8eb802d003f071c096801f032d00b603c80090186475c00e80230062009c016803d82ba01dc05a811c8063124421585810186140415a88110e5611bc235817f051e0d3402980c50c61008e00e80790012030c8eb927f02b6008c0188501015607ecaea80b901e2038c2be4023a4fe056ca65801d00f2002406191d7004600c6013802d805a071c0cb820f0af900b61b093ba804f05f404c80b50351008e248842b0a0249b4013925107ae2bba00ec0090186129409980790012030c8eb927f171e033c07e80ff01760f4409d80d914e22bb4084847d2b5206ba004c079008200748fa845b004610ac24880090b0200b48eb93012772020404b402d8856100c00492cd28fa116c0208175191a0094018811f0182124406484c1005a05fc2738343068100c61b0815d00ee04b410e8120805b047c54c402582fa027448d81a880474b349af845b23ea129403c802d0752060401191d728f2032404084a9088e0384b488303004a02a428881930e7e00543b88c1f09023092011c0c1026500760208079003a024cb96840b041600c401e842b0922165c1d885b70216008c2c0807306c204840ae809f310e5f440894121883a045a089c40b012614cc95a979f0d0e038204fc3610816475c0498041020601c40cc83b70f961f2429987f7230e52dc90f818880475d74c5f8023059a0754a64809e82171244161403d88165cb425280790002074c1d48181007a1444043836118420c2426184c5129e13dc23c408782b2325c04e403d8e7e00d400a83cf184e1cfc3b587650ee21d6c6158121185a049c60e4031803a102cb968093319610a402e8203006212442cb83b10a661734a31979f2cbe0892018c01d319610a402e820300464a041d481810062144408f8c388063007403c873f002a06340208031310e632c214805d0406008c0c083a92502102cb968093007a0e0c223847301be509c14b949f04fe12cc5958c2103262dc201ec42904060f14ae2861526724bdc22e86fd01c2130cb4882770d161dc401280a9039e064c0a08c23025e149c098403180ba10a420591d70126044c040963d269e185423984932671008e20580932eba074cb458089093a0b54299401d803a04a401181c702a600f40fc402380f204dc00e812902ea03040c5819506c2008c03b93ba80470d84020821d0062328c3ce921b04b60774043802326f6494a018c12f00620542082c19506c2132c060800102b605fc09f8329069a0d0c1a48733020a042c5618ad315d608cc12f86bf0d261fec224418b826e04a400e8079020605d40c5813e832b049404e81392e3606a20c5c15d00ee045ca0c812e827f04fc1b081990f961f249799187296e054465180b8827f049404e81a9027e00ca0bac0c10a0202ac001c8112baa073c49f8003156504a600e813700f20304a6581290277071c0a99419031104a6bae927f019601040ba80df01ba112c055940702761b240c581290cee0ff20c5c1392b5206a20bad27f02f61244a45975d0196046c0c5837f02ea065435d86470d321a6c021819b025208748728ab4832b05d493f807306c22b8c57284e1033e168c570812915ce12ec23d8ade82eb047c97881748317046c02085010156575426180e50dfa47ba00ec13700f200740c64175831606a2062c3bb0189014e248842b07fe0fac2e78052803b10ac02e820325020304020801d285e021c0ba8195023e473c06a821d03160d8457281cb16122aec1be831d09be0f8a0cac2b508de06520bac491012a032c93f948b01ba07340bd8a2c803b4a0402e80c1022600740ba934f032a047c8e280d5043a06c41b08ae516122aec1be831d0faa0f8a0d8c139115203e20cac501102205fc1a68183845e2b1a0bac0c1010a05d408f91c501aa060c0c58a99162a05743518130831704e4b6f80f8830705fc1a683430bd505d62808811154e05fc1a6834302ab2b1c1288ae2803b046c089842b00ba080c940849100820254065927f29161a2403d82a1072615b4bdc81bd0af611ac00e413782aa03042528133008249fcbae8b8f188651d41a481132b06060c09b85a70395055606084a5250204dc099413d89a6061209bd27f2eba2e3c6218349053607c40c1413383020ea403c8001152e) (q (ReplayFast.packedGroup 6 0x5cc23a814a8023004c032800d87ae0e040f981df18d632cc04740098b7e08bc004400584220012005c18d001a00740018011003602fc00f8023002e00e400a802d0032002c10e81190f3a1e543cc879b10fe209c3c891b5004e00a4ca780248053045c092841f260e0b2a013c1190f2a209c31b8027022e051c5444027800614149da400b885637d40b781150166009cc7f86370f2a00bc005401981f605c200ac01f003a00340088003003602fc0118017007215e41ca83af078e158c0d29511002a01bc013821d02321e7443f91b30032051c54385bf255a465c0dd86e301a1006610e8018804f045401890548033174409240158c6e1cac00a938c802f000c00d802b013600a40ec81d7078e0ddc40d856301a6069423780170162026436e951100fa0474c2d81cf04a6006200fc0030036003400e81af009e0134011816d003e02e420f951104da06b200fc01d001a0044001801b017e06bc011816d009e072402180d3078e0ddc2b181a5016206a436e9511035a007c07387151519007e23781c90086094c00c92ad10ee1f6c8c3822f267a048cadc4019885629fc5418a8d09be13843188a8f2e7215443a283471515002e024800b2d1a14fc01b4011801a007c03280bf002200e40138033003204440b380f9043a1b746524019823e00640b8806320a900ce01c804d000614149bc80330222059c0988119028e1e543cc879b230e1e448da803f039e0dcc0db81b514fe040c0ad8066806700e40268003003205c408a98ff0f321e6c3c891b500d200fc08183dd039d00c60a386dd0be500b6a8880028053246c0784027801a008c00e401f801a0074001801f003602fc011809b2a22616c0f981df14ed008e2278002803f006c0d7400d831a007c00680270af2008c014800101ee04d40e281c3083e087408c8f170a361e743ca810d020e08d4119887f104e1ff4ac38871038100ae00d80908053000c00d8156801b007c00e80030852006c01380db078e0ddc19e83bd0cc24e14291800d026a055c0b0821d02321e7443f93ab00c20562006c33d270a148c1bb866108520f1c1de80d308c6158c001801b084601e410e800d0232146c3ca822d107218c438d82fb29cd009e001801b003e008c09a81010032055a011c423003e081403c402183c60844b2c401f8006057c027801b035e013400f847502d9007e00181c902be007401180210172607400f40238006006c05f81af0116013a00fd7f9035900161178004803b023c0098011031a019405f800300f2089c10b82052e92108c037807f0a062ada009c0130005006601c811903c60bd2005c8272d1a57ac1fd800a800b095c3f287e30fce1f748c387912bce5682001c02b000a003c0018004802b48cc31440098846122c3f09540800f11c4c41988680070054061800723c201e40018015001200641138bbb0179005600e800700060054049805100de0124095815d0286122406b94390aae00cc3d180c70206213c26380de803b001c024800300f2025400a840700a202b400e81cf273202241ac850b01ea128438b801f029e2f0c5f192dd0dca2dc40b18184803f02dc64b8160803b0054a658095000e0144001806f003a51ec0248407015a47840658a7b071e0c4c2e692d501ba5484038829d037e098a00ec0d732ae01fa00ac18d00f2000c00380c1002a089c2c98a7900330534008401582da05a417680fa800f000c003806f00be023a004c16d02d202d404d40078006001c037812b01d2023a003c041000601e404a80cb001210ac24e801524fa532ca45817b0032007400f80230a2649b40f68027014600a408d98bb2aee509c06e992b24aa0df42a5940709ea18940034029a44e0fdc0034027a4fa05ec24e948b085649b40f69469019602540208089015a55dc18982a125aa03742b2925531f602042d9838d09e9008e93e842b0e5618dc01183eb05d1008e31b872b24fa05ec24e948b0196025402080892aee090c15083f73071007ea658019079e007c289811f1a99007ea65872b00460fac93e849d291651a421580cb106a007c344805b263e48cc328957705b1008e1e7849d28d2032c04a8041011202b4abb83130702128c96a80dd2cfe01c416d8b9c803b532c00c927d02f61274a4594690856032c04a8041014e2f3c1f5801d0046144c93681ed154e009c258991c804f0104abb830f07ee0552011c49d08561cac31b98ed197603aa00ec3cf0082029c1f58bcf2916032c04a883528be020c1124019819601749408689003a00641f5801f893a51fc2bd81d101d50066215805d04061274a45946924fa032c0208089015a55dc189832f0031007602e86890856080c940927d02f61274a4580cb012a01040538bcf07d60894a3f957707ee15ea00ac0090196000c03c80c1002a0074289802506c22b8c014837d2aee0dfa00ec0c1002a103c060849d0856032c04a804129965bd4a45839102f655dc1138bbb0d0618dc12183f703da093200ac40f08560174101809500f6127406596f529160e440bd95770542089c5dd97b909c22ada004c00300f2142c0048015003a021c1b0801f07d24d8c2f4948b188651d491398fb2e4634c469b847f1691007e00e80a50a16032c02080ad01ea015c08d807101021a241fd83f11a56138c4a78268803b0054a65850b019602540208035079e) (ReplayFast.packedGroup 4 0x806d001e063400580070012004c001844f00f254440378005025612240064005b1160012006c04d2736016420f807501ad002600681cf0006002c003801300225444037808f0dca0024095400d811e004c03280030016001c008806f008a09aca88842b007611449bf800d00aa04ac40e8823104a12248da879317e64d9c03981030a0a1cac1b98637118203340d991830dfe1aa40bb817901ae03b4363401180b20992004c489029255ea003c07f00f2001c009804d0039001e03f80130012000c00593030baa01e422d93b926be47d40238c95080e0894b9792110486004406d85890a6e001c0ff940513690046211806503e6077c0088c7f02d6068c6014011809a008409840098026013400480150026004401a801b0013023c00580172e5a082c03f838500f2002409540178022002c01a80030032073c00f85090e2a008c00b81730272086c1ad8b0d198a34e405081a1034e590a00bc0130032007c00b81ce80471b7c3728164803f002c0c880028033004c0268019003e005600a8144803f004c0088019006a006e03f803b009a006c00ec47500dd006e0b8905508a21b742fb40198016000c8eb972d24fe5d740d1806a802f01bc228937f104646d419b807e802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38573 : (runProg 6 (evenMask 217) (s38573,get4 s38573 0) p38573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h48 h56 h71 h74 h78 h82 h85 h88 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s38573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R Z7429 u88 88),(R u1 Z3 1)⟩,⟨(R u21 Z1057 21),Z4544,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1904 101),(R Z5201 u48 48),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2803,(R (R Z6364 u18 18) u82 82),Z2803,Z2803⟩⟩,⟨⟨Z185,Z3817,(R (R Z7536 u18 18) u82 82),Z185⟩,⟨(R u27 Z1372 27),(R (R (R Z4758 u8 8) u36 36) u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u44 Z2239 44),(R Z5400 u48 48),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),Z6664,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z560,(R (R Z4034 u8 8) u56 56),Z7703,Z560⟩,⟨Z1516,(R (R Z4876 u8 8) u48 48),Z1516,Z1516⟩,⟨Z2464,(R (R Z5634 u48 48) u56 56),Z2464,Z2464⟩,⟨Z3198,(R (R (R Z6947 u18 18) u82 82) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z772 u71 71),(R Z4288 u48 48),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1658 u88 88),(R Z5082 u78 78),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2662,(R Z5828 u56 56),Z2662,Z2662⟩,⟨Z3322,Z7304,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,Z7456,(R u65 Z24 65)⟩,⟨Z1141,Z4600,Z1141,Z1141⟩,⟨(R u37 Z1972 37),(R Z5261 u48 48),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,(R (R Z6388 u18 18) u82 82),Z2841,Z2841⟩⟩,⟨⟨Z285,Z3864,(R (R Z7559 u18 18) u82 82),Z285⟩,⟨(R u91 Z1393 91),(R Z4784 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z5446,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3052,(R (R Z6797 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨Z618,Z4076,Z7767,Z618⟩,⟨(R Z1549 u78 78),(R Z4904 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2537,Z5699,Z2537,Z2537⟩,⟨Z3221,(R Z6977 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z811,(R Z4332 u36 36),Z811,Z811⟩,⟨Z1752,(R Z5104 u78 78),Z1752,Z1752⟩,⟨Z2689,(R Z5869 u56 56),Z2689,Z2689⟩,⟨Z3382,(R Z7337 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3690,Z7487,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1168 7),(R (R Z4660 u48 48) u56 56),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u121 Z2096 121),(R Z5299 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6484 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),(R Z3903 u78 78),(R Z7649 u88 88),(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1425 91),(R Z4812 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2377 u78 78),(R Z5484 u56 56),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 Z3123 57),(R Z6840 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z674,(R Z4144 u78 78),(R Z7804 u104 104),Z674⟩,⟨(R u91 Z1584 91),Z4994,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,Z5750,Z2584,Z2584⟩,⟨Z3265,Z6999,Z3265,Z3265⟩⟩,⟨⟨Z936,(R Z4396 u48 48),Z936,Z936⟩,⟨Z1814,(R Z5136 u78 78),Z1814,Z1814⟩,⟨(R u37 Z2712 37),Z6061,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3456,(R Z7362 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3757,(R (R Z7518 u18 18) u82 82),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4710 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2164 u108 108),(R Z5363 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2944 121),(R Z6571 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z4000 u8 8),(R Z7675 u88 88),(R (R u74 Z508 74) u78 78)⟩,⟨Z1500,(R Z4851 u8 8),Z1500,Z1500⟩,⟨Z2415,(R (R Z5547 u36 36) u56 56),Z2415,Z2415⟩,⟨Z3174,(R Z6924 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z731,Z4210,Z7840,Z731⟩,⟨Z1626,(R Z5040 u48 48),Z1626,Z1626⟩,⟨Z2624,(R Z5782 u36 36),Z2624,Z2624⟩,⟨Z3302,Z7024,Z3302,Z3302⟩⟩,⟨⟨Z1007,(R Z4476 u36 36),Z1007,Z1007⟩,⟨(R u37 Z1885 37),(R (R Z5175 u48 48) u78 78),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),(R Z6264 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3525,Z7396,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R Z7433 u88 88),(R u1 Z9 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4560 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1939 101),(R Z5215 u48 48),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2821,(R (R (R Z6370 u18 18) u82 82) u104 104),Z2821,Z2821⟩⟩,⟨⟨Z189,Z3824,(R (R (R Z7541 u18 18) u82 82) u104 104),Z189⟩,⟨(R u91 Z1380 91),(R (R (R Z4764 u8 8) u56 56) u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),(R Z5412 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R Z6723 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4040 u8 8),Z7735,(R u44 Z583 44)⟩,⟨Z1520,(R (R (R Z4885 u8 8) u48 48) u56 56),Z1520,Z1520⟩,⟨(R (R Z2482 u104 104) u108 108),Z5650,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3202,(R (R (R Z6951 u18 18) u82 82) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R Z776 u71 71),(R Z4299 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5089 u78 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2676,(R Z5841 u48 48),Z2676,Z2676⟩,⟨Z3339,(R (R Z7310 u18 18) u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7464 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4616,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),(R (R Z5273 u36 36) u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2854,(R (R Z6398 u18 18) u82 82),Z2854,Z2854⟩⟩,⟨⟨Z296,Z3874,(R (R Z7563 u18 18) u82 82),Z296⟩,⟨(R u27 Z1397 27),(R Z4793 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2350 u38 38) u48 48),Z5453,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3096,(R (R Z6802 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z634,Z4104,(R Z7772 u104 104),Z634⟩,⟨Z1553,Z4929,Z1553,Z1553⟩,⟨Z2558,Z5705,Z2558,Z2558⟩,⟨Z3240,(R Z6981 u88 88),Z3240,Z3240⟩⟩,⟨⟨Z821,Z4352,Z821,Z821⟩,⟨Z1761,(R (R Z5111 u56 56) u78 78),Z1761,Z1761⟩,⟨Z2693,(R (R Z5976 u18 18) u82 82),Z2693,Z2693⟩,⟨Z3388,(R Z7341 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3696,(R (R (R (R Z7504 u18 18) u82 82) u88 88) u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R Z4668 u48 48),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2112,(R Z5308 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2931 121),(R Z6491 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3976 u8 8),(R Z7654 u88 88),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1429 91),(R Z4820 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2381 u78 78),(R Z5495 u56 56),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3138 121),(R Z6858 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z681,(R (R Z4152 u36 36) u78 78),(R Z7808 u104 104),Z681⟩,⟨(R u91 Z1591 91),(R Z5005 u48 48),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u82 82),(R (R Z5761 u36 36) u48 48),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R (R Z3285 u48 48) u56 56),Z7004,(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨(R u91 Z964 91),Z4412,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1848,(R (R Z5151 u36 36) u78 78),Z1848,Z1848⟩,⟨(R u101 Z2732 101),Z6067,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3469,(R Z7372 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3780,(R (R Z7522 u18 18) u82 82),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4720 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2188,(R (R Z5375 u36 36) u48 48),Z2188,Z2188⟩,⟨(R u57 Z2948 57),(R Z6605 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z512,(R Z4007 u8 8),(R Z7679 u88 88),Z512⟩,⟨Z1504,(R Z4857 u8 8),Z1504,Z1504⟩,⟨Z2420,(R (R Z5568 u48 48) u56 56),Z2420,Z2420⟩,⟨Z3180,Z6929,Z3180,Z3180⟩⟩,⟨⟨(R u7 Z738 7),(R Z4228 u48 48),Z7850,(R u7 Z738 7)⟩,⟨Z1631,(R Z5051 u56 56),Z1631,Z1631⟩,⟨Z2632,(R Z5787 u36 36),Z2632,Z2632⟩,⟨Z3306,Z7029,Z3306,Z3306⟩⟩,⟨⟨(R Z1015 u18 18),(R Z4500 u56 56),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1891 101),(R Z5180 u78 78),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,(R (R Z6294 u18 18) u82 82),Z2784,Z2784⟩,⟨Z3550,(R (R Z7402 u18 18) u82 82),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,Z7440,(R u1 Z16 1)⟩,⟨(R u21 Z1099 21),(R (R Z4575 u36 36) u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1958,Z5235,Z1958,Z1958⟩,⟨(R Z2830 u56 56),(R (R Z6378 u18 18) u82 82),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z193,Z3839,(R (R (R Z7545 u18 18) u82 82) u104 104),Z193⟩,⟨(R u91 Z1384 91),(R Z4769 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),(R Z5424 u48 48),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6767 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4048 u8 8),(R Z7743 u104 104),(R u74 Z592 74)⟩,⟨Z1530,(R (R Z4890 u8 8) u56 56),Z1530,Z1530⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5676 u56 56),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3206,(R (R Z6956 u18 18) u82 82),Z3206,Z3206⟩⟩,⟨⟨Z783,Z4312,Z783,Z783⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5093 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2680,(R (R Z5848 u48 48) u56 56),Z2680,Z2680⟩,⟨Z3353,(R (R Z7315 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7474,(R u65 Z32 65)⟩,⟨(R u21 Z1152 21),Z4632,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z5281 u56 56),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2858,(R (R Z6461 u88 88) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3879,(R Z7633 u88 88),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u27 Z1401 27),(R Z4801 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z5469 u36 36) u56 56),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R Z3102 u108 108),(R Z6819 u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z643 u5 5),Z4120,Z7784,(R Z643 u5 5)⟩,⟨(R u27 Z1560 27),(R Z4948 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2565 u18 18),(R Z5725 u48 48),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3251,Z6988,Z3251,Z3251⟩⟩,⟨⟨(R Z825 u78 78),Z4360,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1782,(R (R Z5120 u48 48) u78 78),Z1782,Z1782⟩,⟨Z2697,Z6020,Z2697,Z2697⟩,⟨Z3437,Z7347,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3745,(R (R (R Z7509 u18 18) u82 82) u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1206,(R Z4680 u56 56),Z1206,Z1206⟩,⟨(R u44 Z2128 44),Z5321,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2935 121),Z6497,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3982 u8 8),(R (R Z7661 u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1470,(R Z4824 u8 8),Z1470,Z1470⟩,⟨Z2398,Z5516,Z2398,Z2398⟩,⟨(R u121 Z3149 121),Z6871,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z691,(R (R Z4164 u48 48) u78 78),(R Z7813 u104 104),Z691⟩,⟨(R u91 Z1598 91),(R Z5020 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,(R (R Z5772 u36 36) u48 48),Z2600,Z2600⟩,⟨Z3292,(R Z7010 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u91 Z973 91),Z4428,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5155 u36 36) u78 78),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2748 u85 85),Z6080,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3508,(R Z7376 u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z172,Z3789,(R (R Z7527 u18 18) u82 82),Z172⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z4741 u8 8) u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2217 u108 108),(R Z5379 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2952 57),(R Z6618 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4016 u8 8),(R Z7685 u88 88),(R u27 Z531 27)⟩,⟨Z1508,(R (R Z4862 u8 8) u36 36),Z1508,Z1508⟩,⟨Z2427,Z5579,Z2427,Z2427⟩,⟨Z3187,(R Z6934 u88 88),Z3187,Z3187⟩⟩,⟨⟨Z751,Z4252,Z751,Z751⟩,⟨Z1644,(R (R Z5066 u48 48) u78 78),Z1644,Z1644⟩,⟨Z2642,(R Z5799 u48 48),Z2642,Z2642⟩,⟨Z3310,Z7036,Z3310,Z3310⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R Z4516 u36 36),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u101 Z1895 101),(R Z5185 u78 78),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2792,Z6328,Z2792,Z2792⟩,⟨Z3566,(R (R Z7407 u18 18) u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7447,(R u65 Z20 65)⟩,⟨Z1109,(R Z4586 u36 36),Z1109,Z1109⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5253,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2836,(R (R Z6383 u18 18) u82 82),Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3859,(R (R Z7555 u18 18) u82 82),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1389 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z5441,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6785 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4060,(R Z7747 u104 104),(R u74 Z603 74)⟩,⟨Z1537,(R (R Z4900 u8 8) u56 56),Z1537,Z1537⟩,⟨(R u121 Z2519 121),(R (R Z5689 u48 48) u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3210,(R Z6972 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4322,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5099 u78 78),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2685,Z5854,Z2685,Z2685⟩,⟨Z3375,(R Z7332 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,Z7480,(R u1 Z36 1)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4648,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R Z5294 u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2896,(R Z6469 u88 88),Z2896,Z2896⟩⟩,⟨⟨Z390,Z3883,(R (R Z7644 u88 88) u104 104),Z390⟩,⟨(R u91 Z1421 91),(R Z4807 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2366,(R Z5474 u48 48),Z2366,Z2366⟩,⟨(R u57 Z3110 57),(R Z6824 u88 88),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4134 u78 78),Z7792,(R Z668 u78 78)⟩,⟨(R u27 Z1570 27),(R Z4984 u48 48),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2573,(R Z5736 u48 48),Z2573,Z2573⟩,⟨Z3260,Z6995,Z3260,Z3260⟩⟩,⟨⟨Z830,Z4376,Z830,Z830⟩,⟨Z1791,(R (R Z5131 u48 48) u78 78),Z1791,Z1791⟩,⟨(R u37 Z2703 37),(R Z6053 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3447,Z7353,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3752,(R (R Z7513 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4696 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2160,(R Z5333 u48 48),Z2160,Z2160⟩,⟨(R u121 Z2939 121),Z6556,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z500 74),(R Z3990 u8 8),(R (R Z7665 u88 88) u104 104),(R u74 Z500 74)⟩,⟨(R Z1495 u85 85),(R (R Z4845 u8 8) u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2406 u48 48),Z5529,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3160,(R Z6920 u88 88),Z3160,Z3160⟩⟩,⟨⟨(R Z697 u10 10),(R Z4182 u78 78),(R Z7817 u104 104),(R Z697 u10 10)⟩,⟨Z1620,(R Z5036 u48 48),Z1620,Z1620⟩,⟨Z2618,(R Z5776 u36 36),Z2618,Z2618⟩,⟨Z3297,(R Z7014 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z982 91),(R Z4456 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),(R (R Z5165 u48 48) u78 78),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2771,(R (R Z6238 u18 18) u82 82),Z2771,Z2771⟩,⟨Z3515,Z7386,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z178,Z3811,(R (R (R Z7531 u18 18) u82 82) u104 104),Z178⟩,⟨(R Z1355 u82 82),(R (R Z4753 u8 8) u78 78),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2222,(R Z5386 u56 56),Z2222,Z2222⟩,⟨(R u57 Z2956 57),(R Z6625 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4023 u8 8) u48 48),Z7693,(R u91 Z550 91)⟩,⟨Z1512,(R (R Z4866 u8 8) u36 36),Z1512,Z1512⟩,⟨Z2431,(R Z5591 u48 48),Z2431,Z2431⟩,⟨Z3194,Z6940,Z3194,Z3194⟩⟩,⟨⟨Z760,Z4272,Z760,Z760⟩,⟨(R Z1654 u88 88),(R Z5073 u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2647,(R Z5813 u56 56),Z2647,Z2647⟩,⟨Z3314,Z7297,Z3314,Z3314⟩⟩,⟨⟨(R u21 Z1044 21),Z4532,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1899 101),(R Z5190 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2797,(R (R (R Z6356 u18 18) u82 82) u88 88),Z2797,Z2797⟩,⟨Z3572,(R Z7424 u88 88),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7430 u88 88),(R u1 Z5 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4548,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1936 101),(R Z5204 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,(R (R Z6366 u18 18) u82 82),Z2804,Z2804⟩⟩,⟨⟨Z186,Z3818,(R (R Z7537 u18 18) u82 82),Z186⟩,⟨(R u27 Z1377 27),(R (R (R Z4761 u8 8) u48 48) u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R Z5401 u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u121 Z2977 121),Z6693,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z565,(R (R Z4035 u8 8) u56 56),Z7719,Z565⟩,⟨Z1517,(R (R Z4879 u8 8) u56 56),Z1517,Z1517⟩,⟨Z2465,(R Z5635 u48 48),Z2465,Z2465⟩,⟨Z3199,(R (R Z6948 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z773,Z4292,Z773,Z773⟩,⟨Z1659,(R (R Z5084 u56 56) u78 78),Z1659,Z1659⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z5832 u56 56),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3326,Z7305,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,Z7458,(R u65 Z25 65)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z4604,(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5262,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2849,(R (R Z6390 u18 18) u82 82),Z2849,Z2849⟩⟩,⟨⟨Z289,Z3866,(R (R Z7560 u18 18) u82 82),Z289⟩,⟨Z1394,(R Z4785 u8 8),Z1394,Z1394⟩,⟨Z2325,Z5449,Z2325,Z2325⟩,⟨(R u44 Z3069 44),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z621,Z4080,Z7768,Z621⟩,⟨(R Z1550 u78 78),(R (R Z4914 u48 48) u78 78),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2541,(R Z5702 u56 56),Z2541,Z2541⟩,⟨Z3233,(R Z6978 u88 88),Z3233,Z3233⟩⟩,⟨⟨Z812,Z4338,Z812,Z812⟩,⟨Z1755,(R (R Z5105 u36 36) u78 78),Z1755,Z1755⟩,⟨Z2690,(R Z5870 u56 56),Z2690,Z2690⟩,⟨Z3384,(R Z7338 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R (R (R Z7501 u18 18) u82 82) u88 88),(R u65 Z65 65)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z4664 u48 48),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z5303 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2916 57),(R Z6488 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),Z3907,(R Z7650 u88 88),(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1426 91),(R Z4815 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2378 u78 78),(R (R Z5490 u48 48) u56 56),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3132 121),(R Z6848 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z675,(R Z4146 u78 78),(R Z7805 u104 104),Z675⟩,⟨(R u91 Z1585 91),(R Z4995 u48 48),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2588,(R (R Z5754 u36 36) u48 48),Z2588,Z2588⟩,⟨Z3268,Z7000,Z3268,Z3268⟩⟩,⟨⟨(R u27 Z941 27),Z4404,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1815,(R (R Z5141 u48 48) u78 78),Z1815,Z1815⟩,⟨(R u37 Z2714 37),Z6063,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3458,Z7367,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3763,(R (R Z7519 u18 18) u82 82),(R Z139 u71 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4712 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,(R Z5366 u48 48),Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R Z6572 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4002 u8 8),(R Z7676 u88 88),(R u74 Z509 74)⟩,⟨Z1501,(R (R Z4852 u8 8) u48 48),Z1501,Z1501⟩,⟨Z2416,(R Z5550 u36 36),Z2416,Z2416⟩,⟨Z3175,Z6926,Z3175,Z3175⟩⟩,⟨⟨(R u7 Z733 7),Z4212,Z7841,(R u7 Z733 7)⟩,⟨Z1627,Z5042,Z1627,Z1627⟩,⟨Z2626,(R (R Z5783 u36 36) u56 56),Z2626,Z2626⟩,⟨Z3303,Z7025,Z3303,Z3303⟩⟩,⟨⟨Z1008,Z4484,Z1008,Z1008⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5176 u48 48) u78 78),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6272,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3545,(R (R (R Z7399 u18 18) u82 82) u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,Z7434,(R u1 Z10 1)⟩,⟨Z1095,(R (R Z4564 u36 36) u48 48),Z1095,Z1095⟩,⟨(R u101 Z1940 101),Z5221,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2824,(R (R (R Z6371 u18 18) u82 82) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z190,Z3830,(R (R (R Z7542 u18 18) u82 82) u104 104),Z190⟩,⟨(R u91 Z1381 91),(R (R Z4765 u8 8) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R Z5413 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),Z6728,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4042 u8 8),Z7738,(R u44 Z584 44)⟩,⟨Z1524,(R (R Z4886 u8 8) u48 48),Z1524,Z1524⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5659 u56 56),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3203,(R (R Z6953 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z777,(R Z4300 u56 56),Z777,Z777⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5090 u78 78),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2677,(R (R Z5843 u48 48) u56 56),Z2677,Z2677⟩,⟨Z3341,(R (R Z7311 u18 18) u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7465 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1147 u82 82) u88 88),Z4620,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u101 Z1998 101),(R Z5274 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,(R Z6454 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z297 u78 78),Z3875,(R (R Z7564 u18 18) u82 82),(R Z297 u78 78)⟩,⟨(R u27 Z1398 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z5457 u48 48),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R Z3099 u108 108),(R (R Z6803 u18 18) u82 82),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4108 u56 56),(R Z7773 u104 104),(R Z639 u5 5)⟩,⟨(R u27 Z1554 27),(R Z4930 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2562,(R (R Z5710 u36 36) u48 48),Z2562,Z2562⟩,⟨Z3245,Z6982,Z3245,Z3245⟩⟩,⟨⟨Z822,(R Z4354 u56 56),Z822,Z822⟩,⟨Z1762,(R Z5113 u78 78),Z1762,Z1762⟩,⟨Z2694,(R Z5982 u88 88),Z2694,Z2694⟩,⟨Z3390,(R Z7342 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3727,(R (R (R Z7506 u18 18) u82 82) u88 88),Z88⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4670 u48 48),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2117,Z5315,Z2117,Z2117⟩,⟨(R u121 Z2932 121),(R Z6492 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3978 u8 8) u78 78),(R Z7655 u88 88),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1430 91),(R Z4821 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,(R Z5504 u56 56),Z2382,Z2382⟩,⟨(R u121 Z3142 121),(R Z6859 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z685,(R Z4156 u78 78),(R Z7809 u104 104),Z685⟩,⟨(R u91 Z1592 91),Z5010,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u82 82),(R Z5767 u36 36),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨(R (R Z3288 u48 48) u56 56),Z7006,(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨(R u91 Z967 91),Z4416,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1854,(R (R Z5152 u36 36) u78 78),Z1854,Z1854⟩,⟨(R u101 Z2734 101),Z6068,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3470,(R Z7373 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3783,(R (R (R Z7523 u18 18) u82 82) u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4724,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,(R Z5376 u36 36),Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R Z6607 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4008 u8 8),(R Z7680 u88 88),(R u27 Z518 27)⟩,⟨Z1505,(R Z4858 u8 8),Z1505,Z1505⟩,⟨Z2421,Z5572,Z2421,Z2421⟩,⟨Z3181,Z6930,Z3181,Z3181⟩⟩,⟨⟨(R u7 Z739 7),(R Z4240 u56 56),Z7852,(R u7 Z739 7)⟩,⟨Z1635,(R Z5053 u56 56),Z1635,Z1635⟩,⟨Z2636,(R Z5788 u36 36),Z2636,Z2636⟩,⟨Z3307,Z7030,Z3307,Z3307⟩⟩,⟨⟨Z1025,Z4504,Z1025,Z1025⟩,⟨(R u101 Z1892 101),(R Z5182 u78 78),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2788,(R (R Z6295 u18 18) u82 82),Z2788,Z2788⟩,⟨Z3551,(R (R (R Z7403 u18 18) u82 82) u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,Z7441,(R u1 Z17 1)⟩,⟨(R u21 Z1103 21),(R (R Z4576 u36 36) u56 56),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1959 37),(R Z5240 u48 48),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2831 u56 56),(R (R Z6379 u18 18) u82 82),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3841,(R (R Z7552 u18 18) u82 82),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1385 91),(R Z4773 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),(R Z5427 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6771 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4050 u78 78),(R Z7744 u104 104),(R u74 Z593 74)⟩,⟨Z1531,(R (R Z4894 u8 8) u56 56),Z1531,Z1531⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z5680 u48 48),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3207,(R (R Z6957 u18 18) u82 82),Z3207,Z3207⟩⟩,⟨⟨Z789,Z4314,Z789,Z789⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5095 u48 48) u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2681,(R (R Z5849 u48 48) u56 56),Z2681,Z2681⟩,⟨Z3359,(R (R Z7316 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,Z7475,(R u65 Z33 65)⟩,⟨(R u7 Z1154 7),(R Z4636 u56 56),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5285 u48 48),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2886,(R (R Z6462 u88 88) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3880,(R Z7637 u88 88),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u27 Z1402 27),(R Z4802 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2356,(R Z5471 u36 36),Z2356,Z2356⟩,⟨(R Z3103 u108 108),(R Z6820 u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4122 u78 78),Z7785,(R Z644 u5 5)⟩,⟨(R u27 Z1564 27),Z4967,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2567 u18 18),Z5730,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3257,Z6990,Z3257,Z3257⟩⟩,⟨⟨(R Z826 u78 78),Z4364,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1786 u36 36),(R Z5122 u78 78),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2698,(R (R Z6045 u18 18) u82 82),Z2698,Z2698⟩,⟨Z3441,Z7349,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3746,(R (R (R Z7510 u18 18) u82 82) u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1212,Z4684,Z1212,Z1212⟩,⟨Z2148,(R Z5323 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2936 121),Z6536,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z488 74),(R Z3984 u8 8),(R (R Z7662 u88 88) u104 104),(R u74 Z488 74)⟩,⟨Z1476,(R Z4838 u8 8),Z1476,Z1476⟩,⟨Z2401,(R Z5525 u48 48),Z2401,Z2401⟩,⟨(R u121 Z3150 121),Z6882,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4172 u78 78),(R Z7814 u104 104),(R Z692 u10 10)⟩,⟨Z1606,(R Z5022 u48 48),Z1606,Z1606⟩,⟨Z2606,(R (R Z5773 u36 36) u48 48),Z2606,Z2606⟩,⟨Z3293,(R Z7011 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u91 Z977 91),(R Z4432 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1867 u104 104),(R (R Z5156 u36 36) u78 78),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2753,Z6084,Z2753,Z2753⟩,⟨Z3509,Z7383,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z174,Z3792,(R (R Z7528 u18 18) u82 82),Z174⟩,⟨(R (R Z1332 u10 10) u18 18),(R (R Z4747 u8 8) u56 56),(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R Z2219 u108 108),(R Z5380 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2953 57),(R Z6620 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4018 u8 8),(R Z7686 u88 88),(R u91 Z541 91)⟩,⟨Z1509,(R (R Z4863 u8 8) u36 36),Z1509,Z1509⟩,⟨Z2428,(R Z5581 u56 56),Z2428,Z2428⟩,⟨Z3188,Z6935,Z3188,Z3188⟩⟩,⟨⟨Z753,Z4256,Z753,Z753⟩,⟨Z1648,(R Z5067 u78 78),Z1648,Z1648⟩,⟨Z2644,(R Z5807 u56 56),Z2644,Z2644⟩,⟨Z3311,(R (R Z7293 u18 18) u82 82),Z3311,Z3311⟩⟩,⟨⟨(R (R Z1038 u82 82) u88 88),Z4520,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R u101 Z1896 101),(R (R Z5187 u56 56) u78 78),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2793,(R (R (R Z6353 u18 18) u82 82) u88 88),Z2793,Z2793⟩,⟨Z3568,(R (R Z7408 u18 18) u82 82),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7448,(R u65 Z21 65)⟩,⟨Z1110,(R Z4588 u36 36),Z1110,Z1110⟩,⟨(R u37 Z1969 37),Z5255,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2837,(R (R Z6385 u18 18) u82 82),Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3860,(R (R Z7556 u18 18) u82 82),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1390 91),(R Z4781 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z5443,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6794 u18 18) u82 82) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4064,Z7756,(R u74 Z605 74)⟩,⟨Z1539,(R Z4901 u8 8),Z1539,Z1539⟩,⟨(R u121 Z2523 121),(R Z5690 u48 48),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3211,(R Z6973 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z808,Z4324,Z808,Z808⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5100 u78 78),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2686,(R Z5857 u56 56),Z2686,Z2686⟩,⟨Z3376,(R Z7333 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7481,(R u1 Z39 1)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z4652 u48 48),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u57 Z2067 57),(R Z5295 u48 48),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6471 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z400 u71 71) u88 88),Z3884,(R Z7646 u88 88),(R (R Z400 u71 71) u88 88)⟩,⟨(R u91 Z1422 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,Z5478,Z2367,Z2367⟩,⟨(R u57 Z3112 57),(R Z6825 u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4136 u78 78),Z7794,(R Z669 u78 78)⟩,⟨(R u27 Z1571 27),Z4986,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2578,(R Z5747 u56 56),Z2578,Z2578⟩,⟨Z3262,Z6996,Z3262,Z3262⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4380,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1799,(R Z5132 u78 78),Z1799,Z1799⟩,⟨(R u37 Z2706 37),(R Z6054 u88 88),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3451,(R Z7354 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3753,(R (R (R Z7514 u18 18) u82 82) u104 104),(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4700,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u74 Z2161 74),(R Z5353 u36 36),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2940 121),Z6562,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z3992 u8 8),(R (R Z7666 u88 88) u104 104),(R u74 Z501 74)⟩,⟨Z1496,(R Z4846 u8 8),Z1496,Z1496⟩,⟨Z2411,(R Z5532 u36 36),Z2411,Z2411⟩,⟨Z3166,Z6921,Z3166,Z3166⟩⟩,⟨⟨Z724,(R Z4184 u78 78),Z7833,Z724⟩,⟨Z1621,(R Z5037 u48 48),Z1621,Z1621⟩,⟨Z2619,(R Z5778 u36 36),Z2619,Z2619⟩,⟨Z3298,(R Z7015 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z985,Z4460,Z985,Z985⟩,⟨(R u37 Z1880 37),(R (R Z5172 u48 48) u78 78),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6247 u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3517,Z7387,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z180,Z3813,(R (R Z7533 u18 18) u82 82),Z180⟩,⟨(R u27 Z1364 27),(R (R Z4754 u8 8) u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2226 44),(R Z5390 u48 48),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),(R Z6627 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4024 u8 8) u48 48),Z7694,(R u91 Z554 91)⟩,⟨Z1513,(R (R Z4867 u8 8) u36 36),Z1513,Z1513⟩,⟨Z2432,Z5595,Z2432,Z2432⟩,⟨Z3195,Z6942,Z3195,Z3195⟩⟩,⟨⟨Z763,(R Z4276 u36 36),Z763,Z763⟩,⟨Z1655,(R Z5076 u78 78),Z1655,Z1655⟩,⟨Z2649,(R Z5817 u48 48),Z2649,Z2649⟩,⟨Z3315,Z7301,Z3315,Z3315⟩⟩,⟨⟨(R u21 Z1046 21),Z4536,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1901 101),Z5193,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2800,(R (R Z6358 u18 18) u82 82),Z2800,Z2800⟩,⟨Z3574,(R Z7425 u88 88),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R Z7431 u88 88),(R u1 Z6 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4552,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1937 101),Z5205,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2805,(R (R Z6368 u18 18) u82 82),Z2805,Z2805⟩⟩,⟨⟨Z187,Z3820,(R (R Z7538 u18 18) u82 82),Z187⟩,⟨(R u91 Z1378 91),(R (R Z4762 u8 8) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,(R Z5404 u56 56),Z2276,Z2276⟩,⟨(R u121 Z2978 121),(R (R Z6717 u18 18) u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4036 u8 8) u56 56),Z7721,(R u44 Z572 44)⟩,⟨Z1518,(R (R Z4883 u8 8) u48 48),Z1518,Z1518⟩,⟨Z2471,(R Z5636 u48 48),Z2471,Z2471⟩,⟨Z3200,(R (R Z6949 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z774 u71 71),Z4296,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5085 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2674,(R (R Z5839 u48 48) u56 56),Z2674,Z2674⟩,⟨Z3327,(R (R (R Z7308 u18 18) u82 82) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,Z7459,(R u65 Z26 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),(R Z4608 u56 56),(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5265,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2850,(R (R Z6393 u18 18) u82 82),Z2850,Z2850⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R (R Z7561 u18 18) u82 82),(R Z294 u78 78)⟩,⟨(R u27 Z1395 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R Z5450 u56 56),Z2329,Z2329⟩,⟨Z3074,(R (R Z6800 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z622,(R Z4084 u36 36),(R Z7770 u104 104),Z622⟩,⟨(R Z1551 u78 78),(R Z4918 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2547,(R Z5703 u56 56),Z2547,Z2547⟩,⟨Z3234,(R Z6979 u88 88),Z3234,Z3234⟩⟩,⟨⟨Z813,(R Z4342 u48 48),Z813,Z813⟩,⟨Z1759,(R (R Z5108 u48 48) u78 78),Z1759,Z1759⟩,⟨Z2691,(R Z5871 u56 56),Z2691,Z2691⟩,⟨Z3385,(R Z7339 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3692,(R (R (R Z7502 u18 18) u82 82) u88 88),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4666 u48 48),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5305,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),(R Z6489 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3927,(R Z7651 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R u91 Z1427 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2379 u78 78),(R Z5492 u48 48),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3136 121),Z6855,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z679,(R Z4148 u78 78),(R Z7806 u104 104),Z679⟩,⟨(R u91 Z1586 91),Z4996,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2589 u82 82),(R (R Z5757 u36 36) u56 56),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3271,(R Z7001 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z945 27),(R Z4406 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1817,(R (R Z5144 u56 56) u78 78),Z1817,Z1817⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6064,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3463,Z7368,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3775,(R (R Z7520 u18 18) u82 82),Z141⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4714 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2175 44),(R Z5369 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2946,Z6577,Z2946,Z2946⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R Z4004 u8 8),(R Z7677 u88 88),(R (R u74 Z510 74) u78 78)⟩,⟨Z1502,(R (R Z4855 u8 8) u56 56),Z1502,Z1502⟩,⟨Z2417,(R Z5562 u56 56),Z2417,Z2417⟩,⟨Z3178,Z6927,Z3178,Z3178⟩⟩,⟨⟨(R u7 Z735 7),(R Z4216 u36 36),Z7842,(R u7 Z735 7)⟩,⟨Z1628,Z5048,Z1628,Z1628⟩,⟨Z2627,(R (R Z5784 u36 36) u56 56),Z2627,Z2627⟩,⟨Z3304,Z7026,Z3304,Z3304⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4486 u48 48),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1889 101),(R (R Z5177 u48 48) u78 78),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2780,Z6276,Z2780,Z2780⟩,⟨Z3546,(R (R Z7400 u18 18) u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,Z7435,(R u1 Z11 1)⟩,⟨(R u21 Z1097 21),(R Z4568 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1941 101),(R Z5228 u48 48),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2827 u56 56),(R (R (R Z6372 u18 18) u82 82) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z191,Z3833,(R (R (R Z7543 u18 18) u82 82) u104 104),Z191⟩,⟨(R u91 Z1382 91),(R (R Z4766 u8 8) u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2294 37),Z5416,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2982 121),Z6729,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4044 u8 8),Z7739,(R u44 Z585 44)⟩,⟨Z1527,(R (R Z4887 u8 8) u48 48),Z1527,Z1527⟩,⟨(R Z2484 u108 108),(R (R Z5665 u36 36) u48 48),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3204,(R (R Z6954 u18 18) u82 82),Z3204,Z3204⟩⟩,⟨⟨Z778,Z4304,Z778,Z778⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5091 u78 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2678,(R Z5844 u48 48),Z2678,Z2678⟩,⟨Z3351,(R (R (R Z7312 u18 18) u82 82) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7466 u104 104),(R u65 Z30 65)⟩,⟨Z1148,(R Z4622 u48 48),Z1148,Z1148⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5275 u36 36),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2856,(R Z6456 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z298 u78 78),Z3876,(R (R Z7565 u18 18) u82 82),(R Z298 u78 78)⟩,⟨(R u27 Z1399 27),(R Z4796 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z5460 u56 56),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3100,(R (R Z6804 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R Z640 u5 5),Z4112,(R Z7774 u104 104),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),Z4934,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2563 u18 18),(R (R Z5713 u36 36) u56 56),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3246,Z6983,Z3246,Z3246⟩⟩,⟨⟨Z823,(R Z4355 u56 56),Z823,Z823⟩,⟨Z1763,(R Z5115 u78 78),Z1763,Z1763⟩,⟨Z2695,(R Z5998 u104 104),Z2695,Z2695⟩,⟨Z3432,Z7343,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3742,(R (R (R Z7507 u18 18) u82 82) u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1202,(R Z4672 u48 48),Z1202,Z1202⟩,⟨(R u44 Z2119 44),Z5318,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2933 121),Z6494,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z3979 u8 8) u78 78),(R Z7657 u88 88),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1447,(R (R Z4822 u8 8) u56 56),Z1447,Z1447⟩,⟨Z2394,(R Z5505 u56 56),Z2394,Z2394⟩,⟨(R u121 Z3143 121),(R Z6860 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z686,(R Z4160 u78 78),(R Z7810 u104 104),Z686⟩,⟨(R u91 Z1596 91),(R (R Z5014 u36 36) u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u82 82),(R (R (R Z5770 u36 36) u48 48) u56 56),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R (R Z3290 u48 48) u56 56),Z7007,(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨(R u91 Z970 91),Z4420,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1860,(R (R (R Z5153 u36 36) u56 56) u78 78),Z1860,Z1860⟩,⟨(R u101 Z2738 101),(R Z6070 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3472,(R Z7374 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3784,(R (R Z7525 u18 18) u82 82),(R (R Z166 u8 8) u36 36)⟩,⟨Z1307,Z4728,Z1307,Z1307⟩,⟨Z2211,(R Z5377 u36 36),Z2211,Z2211⟩,⟨(R u57 Z2950 57),(R Z6609 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4010 u8 8) u36 36),(R Z7681 u88 88),(R u27 Z522 27)⟩,⟨Z1506,(R (R Z4860 u8 8) u36 36),Z1506,Z1506⟩,⟨Z2424,(R Z5577 u56 56),Z2424,Z2424⟩,⟨Z3183,Z6931,Z3183,Z3183⟩⟩,⟨⟨(R u7 Z742 7),Z4244,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1636,(R Z5059 u78 78),Z1636,Z1636⟩,⟨Z2639,(R Z5789 u48 48),Z2639,Z2639⟩,⟨Z3308,Z7034,Z3308,Z3308⟩⟩,⟨⟨Z1035,Z4508,Z1035,Z1035⟩,⟨(R u101 Z1893 101),(R (R Z5183 u56 56) u78 78),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2790,(R (R Z6296 u18 18) u82 82),Z2790,Z2790⟩,⟨Z3563,(R (R Z7405 u18 18) u82 82),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,Z7442,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1104 21),(R Z4580 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1960 37),(R Z5251 u48 48),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2833,(R (R Z6380 u18 18) u82 82),Z2833,Z2833⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3854,(R (R Z7553 u18 18) u82 82),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1387 91),(R (R Z4774 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z5431,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6774,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z596,(R Z4052 u78 78),(R Z7745 u104 104),Z596⟩,⟨Z1533,(R (R Z4898 u8 8) u56 56),Z1533,Z1533⟩,⟨(R u57 Z2490 57),(R Z5687 u48 48),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3208,(R (R Z6958 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4316,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1712,(R Z5096 u78 78),Z1712,Z1712⟩,⟨Z2682,(R Z5850 u48 48),Z2682,Z2682⟩,⟨Z3372,(R (R Z7317 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7476,(R u65 Z34 65)⟩,⟨(R u7 Z1156 7),Z4640,(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R Z5292 u48 48),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2887,(R (R Z6463 u88 88) u104 104),Z2887,Z2887⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3881,(R Z7642 u88 88),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u27 Z1403 27),(R (R Z4803 u8 8) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,(R Z5472 u36 36),Z2358,Z2358⟩,⟨Z3105,(R (R Z6821 u88 88) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u78 78),(R Z4124 u78 78),Z7788,(R Z665 u78 78)⟩,⟨(R u27 Z1565 27),Z4979,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2568,(R (R Z5734 u48 48) u56 56),Z2568,Z2568⟩,⟨Z3258,Z6992,Z3258,Z3258⟩⟩,⟨⟨(R Z827 u78 78),Z4366,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1787 u36 36),(R Z5124 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2699,(R (R Z6046 u18 18) u82 82),Z2699,Z2699⟩,⟨Z3443,Z7350,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3749,(R (R (R Z7511 u18 18) u82 82) u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1223 u56 56),Z4688,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u74 Z2150 74),Z5326,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2937 121),(R Z6538 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z489 74),(R Z3986 u8 8),(R (R Z7663 u88 88) u104 104),(R u74 Z489 74)⟩,⟨Z1483,(R (R Z4839 u8 8) u36 36),Z1483,Z1483⟩,⟨(R Z2403 u48 48),Z5526,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3155,Z6917,Z3155,Z3155⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4176 u56 56) u78 78),(R Z7815 u104 104),(R Z693 u10 10)⟩,⟨Z1614,(R Z5029 u48 48),Z1614,Z1614⟩,⟨Z2613,(R Z5774 u36 36),Z2613,Z2613⟩,⟨Z3294,(R Z7012 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u91 Z979 91),(R Z4444 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5159 u78 78),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2758,Z6090,Z2758,Z2758⟩,⟨Z3510,Z7384,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z175,Z3799,(R (R Z7529 u18 18) u82 82),Z175⟩,⟨(R u74 Z1345 74),(R (R Z4751 u8 8) u78 78),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2220 u108 108),(R Z5381 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2954 57),(R Z6622 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4020 u8 8),Z7688,(R u91 Z544 91)⟩,⟨Z1510,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1510,Z1510⟩,⟨Z2429,(R Z5583 u56 56),Z2429,Z2429⟩,⟨Z3192,Z6936,Z3192,Z3192⟩⟩,⟨⟨Z754,Z4260,Z754,Z754⟩,⟨Z1651,(R (R Z5069 u56 56) u78 78),Z1651,Z1651⟩,⟨Z2645,(R Z5811 u56 56),Z2645,Z2645⟩,⟨Z3312,(R Z7295 u88 88),Z3312,Z3312⟩⟩,⟨⟨(R Z1040 u88 88),Z4524,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1897 101),(R (R Z5188 u56 56) u78 78),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2794,(R (R (R Z6354 u18 18) u82 82) u88 88),Z2794,Z2794⟩,⟨Z3569,(R (R Z7409 u18 18) u82 82),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7453 u104 104),(R u65 Z22 65)⟩,⟨Z1111,(R Z4594 u48 48),Z1111,Z1111⟩,⟨(R u37 Z1970 37),(R Z5258 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2839,(R (R Z6386 u18 18) u82 82),Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3861,(R (R Z7557 u18 18) u82 82),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1391 91),(R Z4782 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R Z5444 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6795 u18 18) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z608,Z4068,Z7757,Z608⟩,⟨Z1541,(R Z4902 u8 8),Z1541,Z1541⟩,⟨(R u121 Z2525 121),(R Z5691 u48 48),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3214,(R (R Z6974 u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z809,Z4326,Z809,Z809⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5101 u78 78),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2687,(R Z5863 u56 56),Z2687,Z2687⟩,⟨Z3378,(R Z7334 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7483,(R u1 Z42 1)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4656 u48 48),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u57 Z2070 57),(R Z5296 u48 48),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6472 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3891,(R Z7647 u88 88),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1423 91),(R Z4810 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2369,Z5480,Z2369,Z2369⟩,⟨(R u57 Z3117 57),(R Z6826 u88 88),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z670,(R Z4140 u78 78),Z7795,Z670⟩,⟨(R u27 Z1572 27),Z4989,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2579,(R Z5748 u56 56),Z2579,Z2579⟩,⟨Z3263,Z6997,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z872 65),(R Z4384 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1812,(R (R Z5134 u56 56) u78 78),Z1812,Z1812⟩,⟨(R u37 Z2708 37),(R Z6055 u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3452,Z7356,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3754,(R (R Z7516 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4704,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2162 74),(R Z5356 u48 48),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2942 121),Z6564,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R Z3994 u8 8),(R Z7673 u88 88),(R (R u74 Z506 74) u78 78)⟩,⟨(R Z1498 u85 85),(R (R Z4849 u8 8) u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2412,(R Z5535 u48 48),Z2412,Z2412⟩,⟨Z3172,Z6922,Z3172,Z3172⟩⟩,⟨⟨(R u7 Z726 7),(R Z4188 u78 78),Z7834,(R u7 Z726 7)⟩,⟨Z1622,(R (R Z5038 u48 48) u56 56),Z1622,Z1622⟩,⟨Z2621,(R (R Z5779 u36 36) u56 56),Z2621,Z2621⟩,⟨Z3299,Z7022,Z3299,Z3299⟩⟩,⟨⟨Z989,Z4464,Z989,Z989⟩,⟨(R u37 Z1882 37),(R (R Z5173 u48 48) u78 78),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6248 u88 88),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3519,Z7389,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z181,Z3814,(R (R Z7534 u18 18) u82 82),Z181⟩,⟨(R u27 Z1365 27),(R (R Z4756 u8 8) u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2227 44),(R Z5398 u48 48),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),(R Z6628 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4028 u8 8),Z7695,(R u91 Z555 91)⟩,⟨Z1514,(R (R Z4869 u8 8) u48 48),Z1514,Z1514⟩,⟨Z2433,(R Z5616 u36 36),Z2433,Z2433⟩,⟨Z3196,Z6943,Z3196,Z3196⟩⟩,⟨⟨Z766,Z4280,Z766,Z766⟩,⟨(R Z1656 u88 88),(R (R Z5078 u36 36) u78 78),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2651,(R (R Z5819 u48 48) u56 56),Z2651,Z2651⟩,⟨Z3316,Z7302,Z3316,Z3316⟩⟩,⟨⟨(R u21 Z1051 21),(R Z4538 u56 56),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1902 101),Z5196,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2801,(R (R Z6361 u18 18) u82 82),Z2801,Z2801⟩,⟨Z3575,(R (R Z7426 u88 88) u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7432 u88 88),(R u1 Z7 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4556 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1938 101),Z5213,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2806,(R (R (R Z6369 u18 18) u82 82) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z188,Z3823,(R (R (R Z7540 u18 18) u82 82) u104 104),Z188⟩,⟨(R u91 Z1379 91),(R (R Z4763 u8 8) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),(R Z5408 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),(R Z6719 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4038 u8 8),(R Z7733 u104 104),(R u44 Z574 44)⟩,⟨Z1519,(R (R Z4884 u8 8) u48 48),Z1519,Z1519⟩,⟨Z2477,Z5644,Z2477,Z2477⟩,⟨Z3201,(R (R Z6950 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R Z775 u71 71),(R Z4298 u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5088 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2675,(R Z5840 u48 48),Z2675,Z2675⟩,⟨Z3337,(R (R Z7309 u18 18) u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7462 u104 104),(R u65 Z27 65)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z4612,(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨(R u101 Z1995 101),(R (R Z5270 u36 36) u48 48),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,(R (R Z6394 u18 18) u82 82),Z2853,Z2853⟩⟩,⟨⟨(R Z295 u78 78),Z3873,(R (R Z7562 u18 18) u82 82),(R Z295 u78 78)⟩,⟨(R u27 Z1396 27),(R (R Z4792 u8 8) u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,Z5452,Z2348,Z2348⟩,⟨Z3089,(R (R Z6801 u18 18) u82 82),Z3089,Z3089⟩⟩,⟨⟨Z628,(R Z4096 u48 48),(R Z7771 u104 104),Z628⟩,⟨(R Z1552 u78 78),Z4928,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2553,(R Z5704 u56 56),Z2553,Z2553⟩,⟨Z3237,(R Z6980 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z820,(R Z4344 u48 48),Z820,Z820⟩,⟨Z1760,(R Z5109 u78 78),Z1760,Z1760⟩,⟨Z2692,(R (R Z5974 u18 18) u82 82),Z2692,Z2692⟩,⟨Z3386,(R Z7340 u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R (R (R Z7503 u18 18) u82 82) u88 88),(R u65 Z68 65)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z4667 u48 48),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z5307 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R Z6490 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z406,(R Z3974 u8 8),(R (R Z7652 u88 88) u104 104),Z406⟩,⟨(R u91 Z1428 91),(R (R Z4819 u8 8) u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2380 u78 78),(R Z5493 u48 48),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3137 121),(R Z6857 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z680,(R (R Z4150 u36 36) u78 78),(R Z7807 u104 104),Z680⟩,⟨(R u91 Z1590 91),Z4999,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u82 82),(R Z5760 u36 36),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3277,Z7003,Z3277,Z3277⟩⟩,⟨⟨(R u27 Z954 27),(R Z4408 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1847,(R (R (R Z5150 u36 36) u48 48) u78 78),Z1847,Z1847⟩,⟨(R u101 Z2729 101),Z6065,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3465,(R Z7371 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3776,(R (R Z7521 u18 18) u82 82),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4716 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2185,(R Z5374 u36 36),Z2185,Z2185⟩,⟨(R u57 Z2947 57),Z6579,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R Z4006 u8 8),(R Z7678 u88 88),(R (R u74 Z511 74) u78 78)⟩,⟨Z1503,(R Z4856 u8 8),Z1503,Z1503⟩,⟨Z2418,(R Z5567 u48 48),Z2418,Z2418⟩,⟨Z3179,Z6928,Z3179,Z3179⟩⟩,⟨⟨Z737,(R Z4226 u48 48),Z7846,Z737⟩,⟨Z1629,Z5049,Z1629,Z1629⟩,⟨Z2630,(R (R Z5785 u36 36) u56 56),Z2630,Z2630⟩,⟨Z3305,Z7027,Z3305,Z3305⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4488 u48 48),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1890 101),(R Z5178 u78 78),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,(R (R Z6293 u18 18) u82 82),Z2781,Z2781⟩,⟨Z3547,(R (R Z7401 u18 18) u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3598,Z7438,(R u1 Z15 1)⟩,⟨(R u21 Z1098 21),(R Z4572 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1957 u104 104),(R Z5231 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2829 u56 56),(R (R Z6377 u18 18) u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z192,Z3835,(R (R (R Z7544 u18 18) u82 82) u104 104),Z192⟩,⟨(R u91 Z1383 91),(R (R Z4767 u8 8) u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),(R Z5421 u36 36),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2998,(R (R Z6765 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R Z586 u10 10),(R Z4046 u8 8),(R Z7742 u104 104),(R Z586 u10 10)⟩,⟨Z1528,(R (R Z4888 u8 8) u48 48),Z1528,Z1528⟩,⟨(R Z2485 u104 104),(R Z5671 u36 36),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3205,(R (R Z6955 u18 18) u82 82),Z3205,Z3205⟩⟩,⟨⟨Z780,Z4308,Z780,Z780⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5092 u36 36) u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2679,(R (R Z5847 u48 48) u56 56),Z2679,Z2679⟩,⟨Z3352,(R (R Z7314 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7467 u104 104),(R u65 Z31 65)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z4624 u48 48),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R Z5276 u36 36),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2857,(R Z6460 u88 88),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z320 7),Z3877,(R (R Z7566 u18 18) u82 82),(R u7 Z320 7)⟩,⟨(R u27 Z1400 27),(R Z4799 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),(R Z5465 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3101 u108 108),(R (R Z6805 u18 18) u82 82),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z642 u5 5),Z4116,(R Z7775 u104 104),(R Z642 u5 5)⟩,⟨(R u27 Z1559 27),(R Z4945 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2564 u18 18),(R Z5716 u36 36),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3247,Z6986,Z3247,Z3247⟩⟩,⟨⟨(R Z824 u78 78),(R Z4356 u56 56),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1765,(R Z5116 u78 78),Z1765,Z1765⟩,⟨Z2696,(R Z6000 u104 104),Z2696,Z2696⟩,⟨Z3434,Z7344,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,(R (R (R Z7508 u18 18) u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z1203,Z4676,Z1203,Z1203⟩,⟨Z2122,(R Z5320 u48 48),Z2122,Z2122⟩,⟨(R u121 Z2934 121),Z6496,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3980 u8 8) u78 78),(R Z7658 u88 88),(R u65 Z443 65)⟩,⟨(R u21 Z1455 21),(R Z4823 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2395,(R Z5514 u48 48),Z2395,Z2395⟩,⟨(R u121 Z3144 121),(R Z6862 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z687,(R (R Z4162 u48 48) u78 78),(R Z7811 u104 104),Z687⟩,⟨(R u91 Z1597 91),(R Z5019 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R (R Z5771 u36 36) u48 48),Z2594,Z2594⟩,⟨Z3291,Z7008,Z3291,Z3291⟩⟩,⟨⟨(R u91 Z971 91),Z4424,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5154 u36 36) u78 78),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u101 Z2740 101),(R Z6072 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3475,(R Z7375 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3786,(R (R Z7526 u18 18) u82 82),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),Z4732,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2214,(R (R Z5378 u36 36) u56 56),Z2214,Z2214⟩,⟨(R u57 Z2951 57),(R Z6611 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z529 27),(R (R Z4012 u8 8) u36 36),(R Z7683 u88 88),(R u27 Z529 27)⟩,⟨Z1507,(R (R (R Z4861 u8 8) u36 36) u48 48),Z1507,Z1507⟩,⟨Z2425,Z5578,Z2425,Z2425⟩,⟨Z3186,(R (R Z6932 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨Z747,Z4248,Z747,Z747⟩,⟨Z1642,(R Z5064 u78 78),Z1642,Z1642⟩,⟨Z2641,(R Z5792 u56 56),Z2641,Z2641⟩,⟨Z3309,Z7035,Z3309,Z3309⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),Z4512,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u101 Z1894 101),(R Z5184 u78 78),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2791,Z6314,Z2791,Z2791⟩,⟨Z3564,(R (R Z7406 u18 18) u82 82),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7445 u104 104),(R u65 Z19 65)⟩,⟨(R u21 Z1105 21),(R Z4584 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1961 37),Z5252,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2834,(R (R Z6381 u18 18) u82 82),Z2834,Z2834⟩⟩,⟨⟨Z247,Z3858,(R (R Z7554 u18 18) u82 82),Z247⟩,⟨(R u91 Z1388 91),(R (R Z4777 u8 8) u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z5432,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6781 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4054,(R Z7746 u104 104),(R u74 Z602 74)⟩,⟨Z1535,(R (R Z4899 u8 8) u56 56),Z1535,Z1535⟩,⟨(R u121 Z2516 121),(R Z5688 u48 48),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3209,(R Z6971 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4320,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1732,(R (R Z5098 u56 56) u78 78),Z1732,Z1732⟩,⟨Z2684,(R Z5853 u56 56),Z2684,Z2684⟩,⟨Z3373,(R (R Z7318 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z7477,Z35⟩,⟨(R u7 Z1158 7),Z4644,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z5293 u48 48),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2890,(R (R Z6464 u88 88) u104 104),Z2890,Z2890⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3882,(R Z7643 u88 88),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1404 27),(R (R Z4806 u8 8) u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z5473,Z2361,Z2361⟩,⟨(R u57 Z3106 57),(R Z6823 u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4128 u78 78),Z7789,(R Z666 u78 78)⟩,⟨(R u27 Z1566 27),Z4983,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2570,(R Z5735 u48 48),Z2570,Z2570⟩,⟨Z3259,(R Z6993 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z829 u78 78),Z4368,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1788 u36 36),(R Z5127 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R (R Z6047 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3446,Z7351,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3750,(R (R Z7512 u18 18) u82 82),(R u1 Z103 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4692,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u74 Z2152 74),Z5328,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2938 121),Z6554,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z3988 u8 8),(R (R Z7664 u88 88) u104 104),(R u74 Z499 74)⟩,⟨(R Z1494 u85 85),(R (R Z4842 u8 8) u48 48),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2404 u48 48),Z5527,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3158,(R (R Z6918 u18 18) u82 82),Z3158,Z3158⟩⟩,⟨⟨(R Z694 u10 10),(R Z4180 u78 78),(R Z7816 u104 104),(R Z694 u10 10)⟩,⟨Z1615,(R Z5032 u56 56),Z1615,Z1615⟩,⟨Z2616,(R (R Z5775 u36 36) u56 56),Z2616,Z2616⟩,⟨Z3296,(R Z7013 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u91 Z980 91),Z4452,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5161 u56 56) u78 78),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2762,Z6096,Z2762,Z2762⟩,⟨Z3512,Z7385,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z176,Z3810,(R (R Z7530 u18 18) u82 82),Z176⟩,⟨(R u74 Z1352 74),(R (R Z4752 u8 8) u78 78),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2221 u108 108),(R Z5383 u48 48),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2955 57),(R Z6624 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4022 u8 8) u48 48),Z7691,(R u91 Z548 91)⟩,⟨Z1511,(R (R Z4865 u8 8) u36 36),Z1511,Z1511⟩,⟨Z2430,Z5587,Z2430,Z2430⟩,⟨Z3193,(R Z6938 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z757,Z4268,Z757,Z757⟩,⟨(R Z1653 u88 88),(R Z5070 u78 78),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2646,(R Z5812 u56 56),Z2646,Z2646⟩,⟨Z3313,Z7296,Z3313,Z3313⟩⟩,⟨⟨(R (R Z1041 u82 82) u88 88),(R Z4528 u48 48),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R u101 Z1898 101),(R (R Z5189 u56 56) u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2795,(R (R (R Z6355 u18 18) u82 82) u88 88),Z2795,Z2795⟩,⟨Z3570,(R (R Z7410 u18 18) u82 82),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7455,(R u65 Z23 65)⟩,⟨Z1115,(R Z4596 u48 48),Z1115,Z1115⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5259,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2840,(R (R Z6387 u18 18) u82 82),Z2840,Z2840⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3862,(R (R Z7558 u18 18) u82 82),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1392 91),(R Z4783 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z5445,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6796 u18 18) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4074,Z7761,(R Z616 u108 108)⟩,⟨Z1544,(R Z4903 u8 8),Z1544,Z1544⟩,⟨(R u121 Z2529 121),(R Z5698 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,(R Z6976 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z810,Z4328,Z810,Z810⟩,⟨(R Z1737 u38 38),(R Z5103 u78 78),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2688,(R Z5864 u56 56),Z2688,Z2688⟩,⟨Z3380,(R (R Z7335 u88 88) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,Z7486,(R u65 Z62 65)⟩,⟨(R u7 Z1167 7),(R (R Z4659 u48 48) u56 56),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u121 Z2093 121),(R Z5297 u48 48),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6476 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),(R Z3895 u8 8),(R Z7648 u88 88),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1424 91),(R Z4811 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2376,(R Z5481 u48 48),Z2376,Z2376⟩,⟨(R u57 Z3118 57),(R Z6827 u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,(R Z4142 u78 78),(R Z7803 u104 104),Z673⟩,⟨(R u91 Z1580 91),(R Z4992 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2581,(R Z5749 u56 56),Z2581,Z2581⟩,⟨Z3264,Z6998,Z3264,Z3264⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4392,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1813,(R Z5135 u78 78),Z1813,Z1813⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6056 u88 88),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3454,Z7361,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R (R Z7517 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4708,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2163 74),Z5358,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2943 121),(R Z6569 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z3996 u8 8),(R Z7674 u88 88),(R (R u74 Z507 74) u78 78)⟩,⟨(R Z1499 u85 85),(R Z4850 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,(R Z5538 u56 56),Z2414,Z2414⟩,⟨Z3173,Z6923,Z3173,Z3173⟩⟩,⟨⟨Z728,Z4192,Z7835,Z728⟩,⟨Z1624,(R Z5039 u48 48),Z1624,Z1624⟩,⟨Z2623,(R Z5780 u36 36),Z2623,Z2623⟩,⟨Z3300,Z7023,Z3300,Z3300⟩⟩,⟨⟨Z995,Z4472,Z995,Z995⟩,⟨(R u37 Z1883 37),(R (R (R Z5174 u48 48) u56 56) u78 78),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6251,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3524,Z7392,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z184,Z3816,(R (R Z7535 u18 18) u82 82),Z184⟩,⟨(R u27 Z1371 27),(R (R Z4757 u8 8) u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2233 44),(R (R Z5399 u48 48) u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),Z6660,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4032 u8 8),Z7699,(R u91 Z557 91)⟩,⟨Z1515,(R (R Z4872 u8 8) u56 56),Z1515,Z1515⟩,⟨Z2434,(R Z5633 u48 48),Z2434,Z2434⟩,⟨Z3197,Z6944,Z3197,Z3197⟩⟩,⟨⟨(R Z771 u71 71),Z4284,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1657 u88 88),(R (R Z5081 u48 48) u78 78),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2656,(R Z5820 u48 48),Z2656,Z2656⟩,⟨Z3317,Z7303,Z3317,Z3317⟩⟩,⟨⟨(R u21 Z1055 21),(R Z4540 u56 56),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1903 101),(R Z5198 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2802,(R (R Z6362 u18 18) u82 82),Z2802,Z2802⟩,⟨Z3577,(R Z7428 u88 88),Z3577,Z3577⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38573 ok38573)
