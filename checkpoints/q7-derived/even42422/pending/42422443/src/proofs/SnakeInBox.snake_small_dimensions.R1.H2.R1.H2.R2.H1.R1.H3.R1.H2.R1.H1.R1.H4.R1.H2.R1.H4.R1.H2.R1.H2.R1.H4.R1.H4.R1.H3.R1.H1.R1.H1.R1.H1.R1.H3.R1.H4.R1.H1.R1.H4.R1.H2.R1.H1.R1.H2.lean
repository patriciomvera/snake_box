import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s43220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 7315267629) (lf 131953476108340) (lf 7315267629) (lf 7315267629)) (node (lf 5839167571) (lf 131956697989220) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 9445426597056309575692) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13892837521) (lf 3539321) (lf 13892837521) (lf 13892837521)) (node (lf 417827) (lf 123158725328920) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 990868890009886732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443416757) (lf 1044919782925189146) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404224882845128286226) (lf 123158389915688) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959857197) (lf 1035937876733116456) (lf 3959857197) (lf 3959857197)) (node (lf 64328745951333) (lf 1044942877702815812) (lf 64328745951333) (lf 64328745951333)) (node (lf 115457138711704186634747998) (lf 1153029265336959044) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15369412771) (lf 1035944475614822484) (lf 15369412771) (lf 15369412771)) (node (lf 1459221260487139394) (lf 1008911881727377460) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136905372803273) (lf 8707493781512778776584) (lf 136905372803273) (lf 136905372803273)) (lf 3293453))) (node (node (node (lf 106663500726406) (lf 3490139) (lf 106663500726406) (lf 106663500726406)) (node (lf 7449485359) (lf 1135012668878323776) (lf 7449485359) (lf 7449485359)) (node (lf 64327672045637) (lf 135805524607027) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057856689) (lf 8781532961585907662860) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237139) (lf 94567664214060) (lf 1237139) (lf 1237139)) (node (lf 2023609) (lf 9297933718055750565916) (lf 2023609) (lf 2023609)) (node (lf 123709890928845) (lf 1071955127001006092) (lf 123709890928845) (lf 123709890928845)) (node (lf 141303956283577) (lf 8781713113267584204826) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 237595) (lf 1116999921515298860) (lf 237595) (lf 237595)) (node (lf 11658900732827557789724) (lf 7084360466799689891884) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 15906709733) (lf 127555362160710) (lf 15906709733) (lf 15906709733)) (node (lf 9445881518900173848766) (lf 127550328799302) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11342766215) (lf 131956697751652) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 1035937877941076026) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007723) (lf 8191147077034557440008) (lf 1007723) (lf 1007723)) (lf 3408169))) (node (node (node (lf 1188963496369373188) (lf 3457381) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11215908654132681343016) (lf 139653010292862) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135254830145746) (lf 990866690986631176) (lf 135254830145746) (lf 135254830145746)) (node (lf 2007219) (lf 8560280119092047478796) (lf 2007219) (lf 2007219))) (node (node (lf 116558702772370) (lf 878287699444989976) (lf 116558702772370) (lf 116558702772370)) (node (lf 4362543129) (lf 9150449837458353291292) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 1112518860668239898) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599003) (lf 990888681219424304) (lf 16980599003) (lf 16980599003))) (node (node (lf 4228112411) (lf 131954483036212) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 123158725492780) (lf 12819325087) (lf 12819325087)) (node (lf 108203214755541699262988326) (lf 122053777408080) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969537) (lf 1071986461069115462) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10920940896786378440712) (lf 837753103238774808) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1794253) (lf 1026943873228505152) (lf 1794253) (lf 1794253)) (node (lf 139104127639781) (lf 1062924286098456584) (lf 139104127639781) (lf 139104127639781)) (lf 3326257))) (node (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 1080949682676662296) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869851) (lf 792710503654096908) (lf 6241869851) (lf 6241869851)) (node (lf 8121131061) (lf 8117360110635189665818) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 123158389817372) (lf 14429708439) (lf 14429708439)) (node (lf 516155) (lf 900818892124225566) (lf 516155) (lf 516155)) (node (lf 15101313244) (lf 1112516663121346608) (lf 15101313244) (lf 15101313244)) (node (lf 141304224768237) (lf 9445777897618454413360) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1297071879068287000) (lf 1026927930309902400) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 141300197695665) (lf 9150620983040286703660) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404901) (lf 1071977669606621276) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506746634698944) (lf 1153052355081388112) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 128105521225897) (lf 109962438246440) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695823) (lf 139653010751614) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 8781650052977196253192) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 3288702989) (lf 864793392700719162) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 139654084690046) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 8117360102938608271372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113260302041222) (lf 3416479) (lf 113260302041222) (lf 113260302041222)) (node (lf 1466515) (lf 1080981568514342936) (lf 1466515) (lf 1466515)) (node (lf 68725718605853) (lf 999876089398845452) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040503) (lf 990876586591518746) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426501148690) (lf 1116999921246863400) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8389091357) (lf 1008923975550156840) (lf 8389091357) (lf 8389091357)) (node (lf 13134604257418583777378) (lf 1062957272185798724) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 115457101795695841518534718) (lf 8781641078763290329156) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15369412781) (lf 1035945575126450262) (lf 15369412781) (lf 15369412781)) (node (lf 125907840344261) (lf 123158725558324) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063176) (lf 7231817306008113594376) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277083))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 126457260146790) (lf 11879702695) (lf 11879702695)) (node (lf 14295916741) (lf 1112466082901360648) (lf 14295916741) (lf 14295916741)) (node (lf 1085498367919587504) (lf 999876089399001100) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 107214867136570) (lf 14161207443) (lf 14161207443)) (node (lf 1564839) (lf 7084387479601361141788) (lf 1564839) (lf 1564839)) (node (lf 123709890863261) (lf 806241100657721370) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153058410315284664) (lf 8191237171017337569328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241361947) (lf 109964250431534) (lf 6241361947) (lf 6241361947)) (node (lf 4362592303) (lf 900822191598682156) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079493) (lf 129750358917190) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023841345) (lf 999920069864292422) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503581351) (lf 131956831969382) (lf 15503581351) (lf 15503581351)) (node (lf 127556839309448) (lf 131956429242426) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943843) (lf 882780298453483528) (lf 16040943843) (lf 16040943843)) (lf 3195179))) (node (node (node (lf 1188972293469052932) (lf 3457383) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1369129474381414440) (lf 1117019161089736806) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120885333) (lf 999897532694511624) (lf 8120885333) (lf 8120885333)) (node (lf 2023603) (lf 8560289126291302236172) (lf 2023603) (lf 2023603))) (node (node (lf 116560313417880) (lf 878307490654584856) (lf 116560313417880) (lf 116560313417880)) (node (lf 12953526453) (lf 1135017067730141212) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 1112496871911751728) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 1071953475720052784) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399830) (lf 109964250529850) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 1117002670294368300) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365787996386) (lf 129754385449040) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141304224751841) (lf 1044956066809086032) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11342766217) (lf 1134990678645768216) (lf 11342766217) (lf 11342766217)) (node (lf 1925327) (lf 1135030264285593664) (lf 1925327) (lf 1925327)) (node (lf 132507057823917) (lf 999873890375827464) (lf 132507057823917) (lf 132507057823917)) (lf 3473717))) (node (node (node (lf 1206988891270258692) (lf 3482023) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751733905) (lf 900818891721572376) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107586587) (lf 882782497342382092) (lf 6107586587) (lf 6107586587)) (node (lf 7852564565) (lf 8781442897289941483546) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910025) (lf 1144021518205829148) (lf 1677910025) (lf 1677910025)) (node (lf 8254873627) (lf 131954818400286) (lf 8254873627) (lf 8254873627)) (node (lf 1859683) (lf 1153019922709741616) (lf 1859683) (lf 1859683)) (node (lf 141304224719069) (lf 107757508804676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 158333969612824) (lf 1135014321366990912) (lf 158333969612824) (lf 158333969612824)) (node (lf 140750441922736) (lf 9372062976718496792620) (lf 140750441922736) (lf 140750441922736)) (node (lf 136905372803303) (lf 1071978769118249054) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 8707908158857985982556) (lf 3318163) (lf 3318163))) (node (node (lf 3959808045) (lf 837764098355052588) (lf 3959808045) (lf 3959808045)) (node (lf 6375989319) (lf 131956832010342) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 8781713103371979554824) (lf 69826438324271) (lf 69826438324271)) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 11879686285) (lf 1135009370343440442) (lf 11879686285) (lf 11879686285)) (node (lf 14698569875) (lf 1080990369707769956) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 8781442889593360089100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (node (lf 16443187381) (lf 1008893188418813980) (lf 16443187381) (lf 16443187381)) (node (lf 12839492372788973043740) (lf 1044912086343639052) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089207) (lf 1071941381092147226) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776339) (lf 878300894926897196) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389140525) (lf 1117015864165466152) (lf 8389140525) (lf 8389140525)) (node (lf 130307766132963) (lf 5369282611) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358887615) (lf 8781650085962545086532) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125356406571170) (lf 125359359549540) (lf 125356406571170) (lf 125356406571170)) (node (lf 1026937276696404162) (lf 900825491073138746) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9150666052579047833768) (lf 8559982879317617229832) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490079))) (node (node (node (lf 4764917767) (lf 3211615) (lf 4764917767) (lf 4764917767)) (node (lf 16040452263) (lf 139651399680126) (lf 16040452263) (lf 16040452263)) (node (lf 16443416773) (lf 792708309194244104) (lf 16443416773) (lf 16443416773)) (node (lf 974965) (lf 1152998479011299340) (lf 974965) (lf 974965))) (node (node (lf 12147990675) (lf 116561319952468) (lf 12147990675) (lf 12147990675)) (node (lf 2023591) (lf 1080966175619760156) (lf 2023591) (lf 2023591)) (node (lf 8265136760400524181660) (lf 98416626024474) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523849851) (lf 9445615768031868780592) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241361933) (lf 1116999921649516590) (lf 6241361933) (lf 6241361933)) (node (lf 4228243487) (lf 900825490133614636) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041039229124) (lf 140749501890630) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 1729453183866961984) (lf 1153042459476590662) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 26940786663433) (lf 136355549569144) (lf 26940786663433) (lf 26940786663433)) (node (lf 745551) (lf 123158725656640) (lf 745551) (lf 745551)) (node (lf 68726792478821) (lf 8560172030501967134728) (lf 68726792478821) (lf 68726792478821)) (lf 3326251))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030849709) (lf 1135043455203901560) (lf 132503030849709) (lf 132503030849709)) (node (lf 189124053745748) (lf 1062924286836965384) (lf 189124053745748) (lf 189124053745748)) (node (lf 1859795) (lf 8707908114877520871436) (lf 1859795) (lf 1859795))) (node (node (lf 5838725143) (lf 131954482806808) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 1135030261869674524) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194702) (lf 98418102501424) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2072701) (lf 8707854091473201627184) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 131954483085370) (lf 122608365592731) (lf 122608365592731)) (node (lf 532537) (lf 1008923975818592300) (lf 532537) (lf 532537)) (node (lf 1108016365720846502) (lf 135805658841168) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224555201) (lf 1044957166320730192) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 128104447402121) (lf 123155772473372) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173398220994) (lf 1144046259633373248) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104127590605) (lf 1152996279988125704) (lf 139104127590605) (lf 139104127590605)) (lf 3473719))) (node (node (node (lf 112711552966797) (lf 3473779) (lf 112711552966797) (lf 112711552966797)) (node (lf 7084346957107568115856) (lf 9150395792063801491480) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853203) (lf 76970511982604) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 8117450182627737239578) (lf 16712114405) (lf 16712114405))) (node (node (lf 204809) (lf 1035935127282958366) (lf 204809) (lf 204809)) (node (lf 137451705688242) (lf 7084333443002902364200) (lf 137451705688242) (lf 137451705688242)) (node (lf 15772459235) (lf 107760126132292) (lf 15772459235) (lf 15772459235)) (node (lf 1153060609606975724) (lf 1062957271447289924) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 811043) (lf 15034024131) (lf 811043) (lf 811043)) (node (lf 565315) (lf 123158725509166) (lf 565315) (lf 565315)) (node (lf 136904835915945) (lf 5682227753418909384712) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227913) (lf 8781695136252470034526) (lf 3227913) (lf 3227913))) (node (node (lf 1342104577880981538) (lf 131952939237420) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1827023) (lf 1008923978502946900) (lf 1827023) (lf 1827023)) (node (lf 13503584176538449985582) (lf 7231817308207136849932) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 129754184654988) (lf 1026926277821235264) (lf 129754184654988) (lf 129754184654988)) (node (lf 5704933445) (lf 1144050660901109880) (lf 5704933445) (lf 5704933445)) (node (lf 141303419363561) (lf 8117450174931155845132) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96766755176584) (lf 3309953) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515699) (lf 900814493943431196) (lf 1515699) (lf 1515699)) (node (lf 123709890977949) (lf 1062947927746248716) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034805) (lf 8707854079378573721626) (lf 8658034805) (lf 8658034805))) (node (node (lf 981886983818403986) (lf 123158389948460) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11658630516849915559964) (lf 1080990365681238056) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15906676963) (lf 120958292295750) (lf 15906676963) (lf 15906676963)) (node (lf 140203773386943) (lf 9445795923012080205892) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6912548903) (lf 136354475827320) (lf 6912548903) (lf 6912548903)) (node (lf 12027664488512300269574) (lf 1080969476167958586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 893035) (lf 7231916385199915925512) (lf 893035) (lf 893035)) (lf 3277089))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365801) (lf 126458870759526) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054855) (lf 98415418064904) (lf 6376054855) (lf 6376054855)) (node (lf 2023669) (lf 1062926485121794060) (lf 2023669) (lf 2023669))) (node (node (lf 14295474329) (lf 16107724944) (lf 14295474329) (lf 14295474329)) (node (lf 3825639465) (lf 7896071240443822080028) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 135800021450778) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8255135803) (lf 1044931877553094704) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832345229) (lf 109964250480692) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 57731273252903) (lf 120954265763920) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002337) (lf 1153043558988234822) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 57727649128457) (lf 1144050657881211000) (lf 57727649128457) (lf 57727649128457)) (node (lf 876635) (lf 1080980471687053376) (lf 876635) (lf 876635)) (node (lf 1639378441399517228) (lf 74772159971336) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3211569))) (node (node (node (lf 756688309946753158) (lf 3309933) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 106114751783057) (lf 6862891440528599253016) (lf 106114751783057) (lf 106114751783057)) (node (lf 1794139) (lf 1153057303420731400) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 9445795892225754628108) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 878307490923020316) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 1135039057962696732) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918370892693662) (lf 1112510066051481648) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658067565) (lf 8707863098672456384560) (lf 8658067565) (lf 8658067565))) (node (node (lf 2080612377) (lf 109964250579008) (lf 2080612377) (lf 2080612377)) (node (lf 4362543153) (lf 1135030262943416364) (lf 4362543153) (lf 4362543153)) (node (lf 66527500754985) (lf 1112516666074136668) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303419248833) (lf 1062977062656868432) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12416524425) (lf 774711504548495400) (lf 12416524425) (lf 12416524425)) (node (lf 15906611405) (lf 125359359590500) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 8781641045777941495816) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195197))) (node (node (node (lf 112161730035853) (lf 3375481) (lf 112161730035853) (lf 112161730035853)) (node (lf 8855301943827497287824) (lf 1080966175351324696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846151899) (lf 76971183071244) (lf 16846151899) (lf 16846151899)) (node (lf 16980549845) (lf 8781532969282489057306) (lf 16980549845) (lf 16980549845))) (node (node (lf 101165338640520) (lf 878296496611885096) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362559541) (lf 1008911880922071080) (lf 4362559541) (lf 4362559541)) (node (lf 8634112179769926238370) (lf 990899678147739716) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1153060609204256988) (lf 999906875724660804) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12148088995) (lf 136352865214584) (lf 12148088995) (lf 12148088995)) (node (lf 1614019) (lf 1144046258425413678) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 630578719991365640) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178765) (lf 9445804950002544263272) (lf 3178765) (lf 3178765))) (node (node (lf 1342130966965370914) (lf 109963243552820) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 22549241934) (lf 1035951073959657558) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735783) (lf 8191048000041778364428) (lf 140203907735783) (lf 140203907735783)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 368653) (lf 1116991673299042356) (lf 368653) (lf 368653)) (node (lf 6107603027) (lf 131956832206950) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 7231916387398939181068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13892968593) (lf 3187075) (lf 13892968593) (lf 13892968593)) (node (lf 1482931) (lf 131954818351128) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 990890333708189708) (lf 1810525) (lf 1810525)) (node (lf 9298276040562678857908) (lf 1062934181703106586) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404368998033204142098) (lf 1026927928699289640) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959857181) (lf 131954818482216) (lf 3959857181) (lf 3959857181)) (node (lf 59930430971973) (lf 1112516664463523908) (lf 59930430971973) (lf 59930430971973)) (node (lf 115457138711704186634747966) (lf 8191345268403510935620) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12148121769) (lf 131955624009812) (lf 12148121769) (lf 12148121769)) (node (lf 1459212463387459588) (lf 1080969475765305396) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803241) (lf 8781280757807751200776) (lf 136905372803241) (lf 136905372803241)) (lf 3326221))) (node (node (node (lf 872488965) (lf 3178845) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 1144019868133081152) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509879364) (lf 630578718045208584) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419347121) (lf 9445615748240659480588) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269907) (lf 107213927612460) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 6862972507520915324956) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 1071933685114978316) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956185273) (lf 882802288686039088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241361947) (lf 1135014320024813612) (lf 6241361947) (lf 6241361947)) (node (lf 11658900736126092673052) (lf 1008905284120641580) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 134705812644037) (lf 135805256138822) (lf 134705812644037) (lf 134705812644037)) (node (lf 9408965512754617893054) (lf 129749620490310) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503532199) (lf 1117018065000661092) (lf 15503532199) (lf 15503532199)) (node (lf 15570903236) (lf 131954818629690) (lf 15570903236) (lf 15570903236)) (node (lf 16040960235) (lf 8707655911099364409352) (lf 16040960235) (lf 16040960235)) (lf 3457321))) (node (node (node (lf 1188972292462395396) (lf 3539301) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1369121227842879528) (lf 131956697333860) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951382) (lf 990890333439754248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 8707854071681992327180) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519273106) (lf 878294296514854936) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8120705081) (lf 9298023790048298139676) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357382577635406) (lf 1071955127940530202) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 16980598971) (lf 999895880608383024) (lf 16980598971) (lf 16980598971))) (node (node (lf 6375596059) (lf 1116999922052169780) (lf 6375596059) (lf 6375596059)) (node (lf 17114325179) (lf 1026930677746794540) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 135804584968272) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904001) (lf 1153051255569743942) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 89464347826477860678582280) (lf 109961364504600) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925325) (lf 1035951072483262528) (lf 1925325) (lf 1925325)) (node (lf 139104127639725) (lf 1071931485487415304) (lf 139104127639725) (lf 139104127639725)) (lf 3375413))) (node (node (node (lf 147336437276676) (lf 3285391) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751766673) (lf 900814493674995736) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087635) (lf 806241099718197260) (lf 6376087635) (lf 6376087635)) (node (lf 8389566565) (lf 8191147086930162090010) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 131954482839580) (lf 14429642887) (lf 14429642887)) (node (lf 4228341787) (lf 1008911880250982430) (lf 4228341787) (lf 4228341787)) (node (lf 140752589668572) (lf 1062947930162167856) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224768221) (lf 8781713125362212110384) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 158331687895064) (lf 1035935129564659776) (lf 158331687895064) (lf 158331687895064)) (node (lf 106115624272048) (lf 1117024660526923820) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904835916005) (lf 1071977665580089436) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770504547611443392) (lf 8560289170271767347292) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 128104984289417) (lf 123156577779752) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 1035953272043389028) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007367613317292) (lf 8707908112678497615880) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3178821)))) (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 7315267629) (lf 109963646206010) (lf 7315267629) (lf 7315267629)) (node (lf 14698586323) (lf 1135043460572610680) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 8191147079233580695564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113261375783046) (lf 3359103) (lf 113261375783046) (lf 113261375783046)) (node (lf 1482805) (lf 131956428963864) (lf 1482805) (lf 1482805)) (node (lf 1567320846287716436) (lf 999897532962947084) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 974951) (lf 999883785980477466) (lf 974951) (lf 974951))) (node (node (lf 87421711769747) (lf 1135014319756378152) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362510381) (lf 8486466136592473571368) (lf 4362510381) (lf 4362510381)) (node (lf 13134568226422340206660) (lf 1112518863486812228) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 141304358985967) (lf 9445723865418042146884) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 98967590600866) (lf 131955758227542) (lf 98967590600866) (lf 98967590600866)) (node (lf 125908377215173) (lf 131956429193268) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150666052579048063144) (lf 693629114103578632) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293467))) (node (node (node (lf 1543577607) (lf 3293533) (lf 1543577607) (lf 1543577607)) (node (lf 12819243183) (lf 16107765904) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206597) (lf 806229004821676040) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011731837104) (lf 1044912086343794700) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 107215269789760) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 900822190524940316) (lf 1564823) (lf 1564823)) (node (lf 139103322218653) (lf 1112485875318915098) (lf 139103322218653) (lf 139103322218653)) (node (lf 1121531563521933496) (lf 8560172052492199690288) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 237581) (lf 123158389964846) (lf 237581) (lf 237581)) (node (lf 4362592287) (lf 1008908582655574060) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 135805524607046) (lf 16443613413) (lf 16443613413)) (node (lf 70927023808577) (lf 1044956066809086022) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503515783) (lf 1117019164512288870) (lf 15503515783) (lf 15503515783)) (node (lf 15570903176) (lf 1135030263882940474) (lf 15570903176) (lf 15570903176)) (node (lf 16846282987) (lf 882780299124572168) (lf 16846282987) (lf 16846282987)) (lf 3244331))) (node (node (node (lf 84122371432583) (lf 3539303) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524526761) (lf 136355549151352) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167513) (lf 1044933528968298504) (lf 5839167513) (lf 5839167513)) (node (lf 2056419) (lf 8707863078881247084556) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 109964250251288) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1008923974744850460) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 98418102419504) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846250171) (lf 1153018270220681264) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579287) (lf 954870335869190202) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 1135017068803883052) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394278) (lf 135805524607056) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751809) (lf 1062970465587003472) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15637749927) (lf 774704907478728732) (lf 15637749927) (lf 15637749927)) (node (lf 1794243) (lf 1144037463540351040) (lf 1794243) (lf 1794243)) (node (lf 139104396091597) (lf 1044909887320621064) (lf 139104396091597) (lf 139104396091597)) (lf 3359031))) (node (node (node (lf 95118293082253) (lf 3359091) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607913) (lf 7822230218754297856024) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255135771) (lf 882803942651101196) (lf 8255135771) (lf 8255135771)) (node (lf 7852564533) (lf 9445525683944693301274) (lf 7852564533) (lf 7852564533))) (node (node (lf 204823) (lf 878300893987373086) (lf 204823) (lf 204823)) (node (lf 4228341787) (lf 1144037461258649630) (lf 4228341787) (lf 4228341787)) (node (lf 6913040483) (lf 107764152582212) (lf 6913040483) (lf 6913040483)) (node (lf 141304224653533) (lf 990899676335620164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 158333969596440) (lf 1144021520621748288) (lf 158333969596440) (lf 158333969596440)) (node (lf 1153027620231119024) (lf 9372080991117006307372) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789404873) (lf 1112518865902731368) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 8781695135152958406748) (lf 3383707) (lf 3383707))) (node (node (lf 7181033517) (lf 864785696119324716) (lf 7181033517) (lf 7181033517)) (node (lf 7449731143) (lf 1117019164847833190) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 9445795890026731372552) (lf 69826438291503) (lf 69826438291503)) (lf 3293509)))) (node (node (node (node (lf 548899) (lf 3227987) (lf 548899) (lf 548899)) (node (lf 15906250925) (lf 109964048859200) (lf 15906250925) (lf 15906250925)) (node (lf 8043744303020015894674) (lf 1117024664285020260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 9445525676248111906828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 2007221) (lf 900812294920142876) (lf 2007221) (lf 2007221)) (node (lf 1567320846287667228) (lf 1044933529236733964) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2023655) (lf 1153006175592775706) (lf 2023655) (lf 2023655))) (node (node (lf 837756402579759250) (lf 878304193461829676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8389140509) (lf 1135030262674980904) (lf 8389140509) (lf 8389140509)) (node (lf 128108474425541) (lf 12013142086) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358756543) (lf 8707908145663846449220) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125356406571176) (lf 126458871177318) (lf 125356406571176) (lf 125356406571176)) (node (lf 1026937276964839618) (lf 7822284280641524072506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9150666052578913616040) (lf 8707556831907562078216) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178785))) (node (node (node (lf 4765048839) (lf 3244383) (lf 4765048839) (lf 4765048839)) (node (lf 16040583343) (lf 123159664787542) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364932) (lf 882780298319126536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958563) (lf 990868890010124300) (lf 958563) (lf 958563))) (node (node (lf 14295474323) (lf 117660831580246) (lf 14295474323) (lf 14295474323)) (node (lf 2023575) (lf 9297996768450533867548) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344028) (lf 135800021368858) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615707) (lf 96762392526896) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361549) (lf 1135014320159031342) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 1008911881190506540) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 140754065293382) (lf 1892455) (lf 1892455)) (node (lf 1729453183732744256) (lf 1044957166320730182) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 57727649128487) (lf 138554572824700) (lf 57727649128487) (lf 57727649128487)) (node (lf 876623) (lf 1035937878343729216) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 8707745983091911983112) (lf 68726792429613) (lf 68726792429613)) (lf 3359023))) (node (node (node (lf 110511187435657) (lf 3195245) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783081) (lf 1144050654458658936) (lf 106114751783081) (lf 106114751783081)) (node (lf 189121772027928) (lf 1112518859460280328) (lf 189121772027928) (lf 189121772027928)) (node (lf 1859763) (lf 8781695091172493295628) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 1144037461124431900) (lf 12953526425) (lf 12953526425)) (node (lf 8265145767599913156766) (lf 96765009854512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8389615725) (lf 8781641067768174051376) (lf 8389615725) (lf 8389615725))) (node (node (lf 14966579351) (lf 1116999922454822970) (lf 14966579351) (lf 14966579351)) (node (lf 532529) (lf 1080981569856520236) (lf 532529) (lf 532529)) (node (lf 1908841) (lf 140749501890640) (lf 1908841) (lf 1908841)) (node (lf 141303956250849) (lf 1062971565098647632) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 12416589993) (lf 131951865495580) (lf 12416589993) (lf 12416589993)) (node (lf 14832738501) (lf 123159531028564) (lf 14832738501) (lf 14832738501)) (node (lf 139104127590573) (lf 8191345235418162102280) (lf 139104127590573) (lf 139104127590573)) (lf 3506487))) (node (node (node (lf 94568470151309) (lf 3506547) (lf 94568470151309) (lf 94568470151309)) (node (lf 8855301943827497320616) (lf 9371756720948718764056) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 98415686500364) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 8191237158922709663770) (lf 16712114389) (lf 16712114389))) (node (node (lf 466969) (lf 131954482855966) (lf 466969) (lf 466969)) (node (lf 1126004372998078618) (lf 7084360464600666636328) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 135802840023108) (lf 15772475619) (lf 15772475619)) (node (lf 1153060609606975708) (lf 1071964470836248644) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368227) (lf 125357748936804) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1035937877135769646) (lf 581699) (lf 581699)) (node (lf 128108608430249) (lf 6493884492663606050824) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260681) (lf 8781713150650979549278) (lf 3260681) (lf 3260681))) (node (node (lf 1342130966160048162) (lf 109962840899630) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1958095) (lf 1080981572540874836) (lf 1958095) (lf 1958095)) (node (lf 132507192090855) (lf 693631313126834188) (lf 132507192090855) (lf 132507192090855)) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3227993) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1035933477075992640) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 1144052859924365436) (lf 6241820741) (lf 6241820741)) (node (lf 132507192074417) (lf 8191237151226128269324) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 107212853870620) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 1008900885000323100) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 1062926485860220940) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034793) (lf 8781641055673546145818) (lf 8658034793) (lf 8658034793))) (node (node (lf 981886983952621714) (lf 1026927928967725100) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11658900736126495391788) (lf 1117024660258488360) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15369789637) (lf 135804450734150) (lf 15369789637) (lf 15369789637)) (node (lf 9445881521099734106334) (lf 9445804930211334963268) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6912598055) (lf 138553499082876) (lf 6912598055) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 9150449853951027707962) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255299691) (lf 792708305905909768) (lf 8255299691) (lf 8255299691)) (lf 3293473))) (node (node (node (lf 1237127) (lf 3195235) (lf 1237127) (lf 1237127)) (node (lf 35737416622125) (lf 16107962512) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839052823) (lf 135798813409288) (lf 5839052823) (lf 5839052823)) (node (lf 2056437) (lf 1071933684510752780) (lf 2056437) (lf 2056437))) (node (node (lf 14295670937) (lf 136352529252472) (lf 14295670937) (lf 14295670937)) (node (lf 3825639449) (lf 1008911880116764700) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 990890334647713818) (lf 1826911) (lf 1826911)) (node (lf 114248139091603012690067514) (lf 1062946276331012144) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 120956816408716) (lf 954870335466537012) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 135804450734160) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002305) (lf 1062977062656868422) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10920724719606218145800) (lf 1144052856904466556) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486246157188972610) (lf 9298113881832055013440) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13429788191944845590572) (lf 990866690986786824) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244337))) (node (node (node (lf 900803498022609030) (lf 3342701) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132504104607919) (lf 7084252369413516525592) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376104027) (lf 693631311851765772) (lf 6376104027) (lf 6376104027)) (node (lf 8389599349) (lf 7231916395095520575514) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 109964250284060) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 1144046257217454108) (lf 16711622809) (lf 16711622809)) (node (lf 9371950412022486253726) (lf 999897535378866224) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8658067549) (lf 8781650074967428808752) (lf 8658067549) (lf 8658067549))) (node (node (lf 4362330141) (lf 954870336271843392) (lf 4362330141) (lf 4362330141)) (node (lf 8657575993) (lf 1144037462198173740) (lf 8657575993) (lf 8657575993)) (node (lf 66527500738601) (lf 1062970470351863900) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770506747171700960) (lf 1071984262045827152) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15637881001) (lf 810740301567524904) (lf 15637881001) (lf 15637881001)) (node (lf 14832738445) (lf 16107962568) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007368016167084) (lf 9445723832432693313544) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277117))) (node (node (node (lf 10671497351) (lf 3408249) (lf 10671497351) (lf 10671497351)) (node (lf 8855301943827363070096) (lf 1008911879848329240) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967070875) (lf 98415686582284) (lf 14967070875) (lf 14967070875)) (node (lf 16980549813) (lf 84667764621338) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 878307491728326696) (lf 1269787) (lf 1269787)) (node (lf 4362559533) (lf 9298023796645367906344) (lf 4362559533) (lf 4362559533)) (node (lf 1876069) (lf 1112510067393658948) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 1044942872669454404) (lf 2089087) (lf 2089087))) (node (node (lf 15369314467) (lf 138551888470140) (lf 15369314467) (lf 15369314467)) (node (lf 1728707) (lf 7084387492795500675124) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 8117197971152999383048) (lf 136904835899593) (lf 136904835899593)) (lf 3195149)) (node (node (lf 1417261) (lf 954862086713409588) (lf 1417261) (lf 1417261)) (node (lf 22549241934) (lf 131956429471830) (lf 22549241934) (lf 22549241934)) (node (lf 132507192058031) (lf 8559982881516640485388) (lf 132507192058031) (lf 132507192058031)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 892973) (lf 1135006071808557108) (lf 892973) (lf 892973)) (node (lf 6107619411) (lf 136355549806712) (lf 6107619411) (lf 6107619411)) (node (lf 140203773255855) (lf 792710504929165324) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 13892968607) (lf 3219847) (lf 13892968607) (lf 13892968607)) (node (lf 1532083) (lf 1008922874964770840) (lf 1532083) (lf 1532083)) (node (lf 68725718605909) (lf 990868891822161932) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023543) (lf 1071941381092065306) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426501156891) (lf 1035935127954047016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8389091381) (lf 1117002670025932840) (lf 8389091381) (lf 8389091381)) (node (lf 64328477483077) (lf 1062957271447273523) (lf 64328477483077) (lf 64328477483077)) (node (lf 115457138711704186634616894) (lf 8560280149878373056580) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15369347241) (lf 1135023667417153620) (lf 15369347241) (lf 15369347241)) (node (lf 1459221259480481796) (lf 9298023803242437673012) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789159081) (lf 9445363544462503018504) (lf 132506789159081) (lf 132506789159081)) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3195229) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 15034024080) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 806221308240166920) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303419314353) (lf 76971183226892) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1728659) (lf 107214061830190) (lf 1728659) (lf 1728659)) (node (lf 1466535) (lf 9297942725255005323292) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 1112519959240359948) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284712) (lf 882802289357127728) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1946378253) (lf 1144021519279570988) (lf 1946378253) (lf 1946378253)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 129749620408371) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 130849266335814) (lf 2105473) (lf 2105473))) (node (node (lf 11745419427) (lf 1135032463510175844) (lf 11745419427) (lf 11745419427)) (node (lf 13490487432) (lf 1117002671233892410) (lf 13490487432) (lf 13490487432)) (node (lf 15906726115) (lf 8781442887394336833544) (lf 15906726115) (lf 15906726115)) (lf 3522857))) (node (node (node (lf 9740061028098481635332) (lf 3359079) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369129474381430828) (lf 1117018061578109028) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135254360342678) (lf 990866692798906376) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023651) (lf 8781641047976964751372) (lf 2023651) (lf 2023651))) (node (node (lf 116560313385106) (lf 878296495538143256) (lf 116560313385106) (lf 116560313385106)) (node (lf 3825541145) (lf 123158725361692) (lf 3825541145) (lf 3825541145)) (node (lf 12913148743045081579550) (lf 1112519960179884058) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 17114816747) (lf 1044931877553176624) (lf 17114816747) (lf 17114816747))) (node (node (lf 6375596055) (lf 1135014320561684532) (lf 6375596055) (lf 6375596055)) (node (lf 12819226783) (lf 1035937877001551916) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 127555362160720) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358772929) (lf 1153052355081388102) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10920940896786848227336) (lf 123155504037912) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695939) (lf 131956429291584) (lf 1695939) (lf 1695939)) (node (lf 139104396091621) (lf 1152996279988043784) (lf 139104396091621) (lf 139104396091621)) (lf 3391797))) (node (node (node (lf 147337511018500) (lf 3309935) (lf 147337511018500) (lf 147337511018500)) (node (lf 132504104607917) (lf 1080958478769815576) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255168603) (lf 792710508217499660) (lf 8255168603) (lf 8255168603)) (node (lf 8389566549) (lf 8560081968405024210970) (lf 8389566549) (lf 8389566549))) (node (node (lf 7895918115861830975622) (lf 1116999920441557020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483355) (lf 1080969474288910366) (lf 483355) (lf 483355)) (node (lf 17181712606) (lf 1112518862144634928) (lf 17181712606) (lf 17181712606)) (node (lf 139105067180253) (lf 9445795912016963928112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1297071879068287000) (lf 131954483134528) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1153027620231119024) (lf 1135039059036438572) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608659657) (lf 1112519964609069148) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482761497348356702400) (lf 8707863122861712195676) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 128105521160329) (lf 131952670801960) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 131956697792612) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 8781695088973470040072) (lf 1957999) (lf 1957999)) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3260753) (lf 548871) (lf 548871)) (node (lf 59926672416781) (lf 123157785739322) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698602707) (lf 1144050659827368056) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762365821102) (lf 8560081960708442816524) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113261375897744) (lf 3383707) (lf 113261375897744) (lf 113261375897744)) (node (lf 1387172460663054386) (lf 1117015863091724312) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1567303803656110108) (lf 999876091076919308) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 974935) (lf 1044919782925271066) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 1144021519011135528) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362510365) (lf 1080981569588084776) (lf 4362510365) (lf 4362510365)) (node (lf 13134604255219359170628) (lf 1071964475467087940) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304358985951) (lf 8560289157077627813956) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125355869667490) (lf 1135024766928781398) (lf 125355869667490) (lf 125355869667490)) (node (lf 954875284611965122) (lf 1135030263480287284) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8855486620552901755048) (lf 693629114774667272) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3326235))) (node (node (node (lf 2617319431) (lf 3342685) (lf 2617319431) (lf 2617319431)) (node (lf 131404458762415) (lf 136352864796792) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804037) (lf 792708304630841352) (lf 14832804037) (lf 14832804037)) (node (lf 1153054011731804336) (lf 1062926485121712140) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10537345171) (lf 13422952515) (lf 10537345171) (lf 10537345171)) (node (lf 2023615) (lf 1008908581581832220) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 882803943590625306) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315186360) (lf 8707746005082144538672) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6241361933) (lf 1035935128356700206) (lf 6241361933) (lf 6241361933)) (node (lf 8523358271) (lf 1080966176693501996) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 130853897093190) (lf 15906676933) (lf 15906676933)) (node (lf 70926889590849) (lf 1062970465587003462) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8486285992611741450374) (lf 1135033563021803622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839309448) (lf 1144037463137697850) (lf 127556839309448) (lf 127556839309448)) (node (lf 1126030764565946594) (lf 8117450172732132589576) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3260715))) (node (node (node (lf 110510650499207) (lf 3228009) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751783085) (lf 138554572406908) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885273) (lf 1062924286098300936) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 8781650055176219508748) (lf 2056403) (lf 2056403))) (node (node (lf 2080579607) (lf 123158389784600) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 1080981568782778396) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862815) (lf 135801497763888) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 8191345257408394657840) (lf 16846119099) (lf 16846119099))) (node (node (lf 12819095707) (lf 123158390063162) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 1080980470344876076) (lf 1581121) (lf 1581121)) (node (lf 1108013067185963174) (lf 130853897093200) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304224686305) (lf 1071977664975962192) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 97318121824393) (lf 864776900026302492) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925315) (lf 1117024661869101120) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 1062924286098538504) (lf 139104396091565) (lf 139104396091565)) (lf 3408183))) (node (node (node (lf 112710479126669) (lf 3391859) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030800529) (lf 7896017195049270280216) (lf 132503030800529) (lf 132503030800529)) (node (lf 104576584825608357357961242) (lf 882782500765073420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852433461) (lf 882790194058133530) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910025) (lf 878307491057238046) (lf 1677910025) (lf 1677910025)) (node (lf 8254873627) (lf 900814494748737576) (lf 8254873627) (lf 8254873627)) (node (lf 106993846205060452603936802) (lf 135802839941188) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 139104664527069) (lf 999906875724578884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1335331) (lf 116561655914580) (lf 1335331) (lf 1335331)) (node (lf 140750441873584) (lf 8486340039101441851438) (lf 140750441873584) (lf 140750441873584)) (node (lf 132506789404841) (lf 1071986465699643500) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 8781713149551467921500) (lf 3178761) (lf 3178761))) (node (node (lf 7181131821) (lf 109962706681900) (lf 7181131821) (lf 7181131821)) (node (lf 7449862223) (lf 136355549610104) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 9445804897225986129928) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 963875883037933632) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1117024664419237990) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 882782497476739084) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11879456905) (lf 3211649) (lf 11879456905) (lf 11879456905)) (node (lf 466983) (lf 6420241642551826022428) (lf 466983) (lf 466983)) (node (lf 123709890978005) (lf 1112516660705427468) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023639) (lf 8191345245313766752282) (lf 2023639) (lf 2023639))) (node (node (lf 981871590655615122) (lf 878307491996762156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8389042221) (lf 1144037461929738280) (lf 8389042221) (lf 8389042221)) (node (lf 15638241507) (lf 7986610246) (lf 15638241507) (lf 15638241507)) (node (lf 140204578824415) (lf 8781695121958818873412) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1368103) (lf 16107962435) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1008911882130030650) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 8781343808202534502408) (lf 1925227) (lf 1925227)) (lf 3211553))) (node (node (node (lf 1122439) (lf 3277151) (lf 1122439) (lf 1122439)) (node (lf 1071961176731410598) (lf 131955757809750) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 882803942382665736) (lf 1761367) (lf 1761367)) (node (lf 1007715) (lf 999876089399083020) (lf 1007715) (lf 1007715))) (node (node (lf 14295670931) (lf 15033983120) (lf 14295670931) (lf 14295670931)) (node (lf 9076653869361316282518) (lf 900825489059872796) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811278492) (lf 98416626106394) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389615675) (lf 990888681219342384) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345243) (lf 878304193998700596) (lf 14832345243) (lf 14832345243)) (node (lf 8523341855) (lf 1080969475228434476) (lf 8523341855) (lf 8523341855)) (node (lf 57731273482311) (lf 120952453726259) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304359002361) (lf 1062971565098647622) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 31339370061833) (lf 139654084452478) (lf 31339370061833) (lf 31339370061833)) (node (lf 745539) (lf 131954818678848) (lf 745539) (lf 745539)) (node (lf 1639378441399517284) (lf 8781532959386884407304) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440943))) (node (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524493969) (lf 1144052853481914492) (lf 97318524493969) (lf 97318524493969)) (node (lf 189124053745688) (lf 1071955126732570632) (lf 189124053745688) (lf 189124053745688)) (node (lf 1728691) (lf 9445777877827245113356) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 9298185919634883772444) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194654) (lf 135801497845808) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8658067573) (lf 9445723854422925869104) (lf 8658067573) (lf 8658067573))) (node (node (lf 14966841503) (lf 1135014320964337722) (lf 14966841503) (lf 14966841503)) (node (lf 8657575985) (lf 131956429127724) (lf 8657575985) (lf 8657575985)) (node (lf 66527500755045) (lf 140754065293392) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303956250817) (lf 1071978764487606352) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11879653513) (lf 810734804009386014) (lf 11879653513) (lf 11879653513)) (node (lf 15906480325) (lf 131955624050772) (lf 15906480325) (lf 15906480325)) (node (lf 130307497500845) (lf 8560280116893024223240) (lf 130307497500845) (lf 130307497500845)) (lf 3522871))) (node (node (node (lf 112160656195725) (lf 3539315) (lf 112160656195725) (lf 112160656195725)) (node (lf 8855234388183685070992) (lf 7084387477402337886232) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853147) (lf 76973800472588) (lf 14832853147) (lf 14832853147)) (node (lf 16712114357) (lf 8560172040397571784730) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893321) (lf 1116999920575774750) (lf 10268893321) (lf 10268893321)) (node (lf 137451705688218) (lf 7084387486198430908456) (lf 137451705688218) (lf 137451705688218)) (node (lf 15504007331) (lf 990899676335603763) (lf 15504007331) (lf 15504007331)) (node (lf 1153060609606910172) (lf 1153029265336877124) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1859747) (lf 126457260564582) (lf 1859747) (lf 1859747)) (node (lf 680003) (lf 131954818531374) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 7231754255613330292744) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 8781713156148537688168) (lf 3293449) (lf 3293449))) (node (node (lf 1342130966965370924) (lf 837768496401563700) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 22549241934) (lf 131956429455444) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735787) (lf 693631313797922828) (lf 140203907735787) (lf 140203907735787)) (lf 3260743)))) (node (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 131954281414720) (lf 3288719399) (lf 3288719399)) (node (lf 7852499029) (lf 135798813253640) (lf 7852499029) (lf 7852499029)) (node (lf 141303419363505) (lf 8560172032700990390284) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812127763) (lf 107212988088350) (lf 1812127763) (lf 1812127763)) (node (lf 1515687) (lf 8412490002516081475612) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 1112518859728715788) (lf 121510733455517) (lf 121510733455517)) (node (lf 113643749955258445950943288) (lf 8781650062872800903194) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 1035935128222482476) (lf 1286173) (lf 1286173)) (node (lf 11658900736126495391772) (lf 1080959579623637036) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 134706081112293) (lf 122057803939910) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881521099734106302) (lf 120952453726278) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11342766243) (lf 139653010710654) (lf 11342766243) (lf 11342766243)) (node (lf 12027736550504384708614) (lf 9298023806540972556346) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 909419) (lf 792708306576998408) (lf 909419) (lf 909419)) (lf 3326241))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 136354475409528) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641470535) (lf 98415418146824) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 1152998479011381260) (lf 2007267) (lf 2007267))) (node (node (lf 14295670941) (lf 138551552508028) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 8486367050803601473564) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 1112510064575086618) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114833147) (lf 1071953475719970864) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 123158390014004) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 954873083708735532) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 122052099571763) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358969585) (lf 1071984262045827142) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10920940896786848227366) (lf 774702708455473176) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1695949) (lf 1008923977160769600) (lf 1695949) (lf 1695949)) (node (lf 1639378441399468076) (lf 999873890375745544) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3260721))) (node (node (node (lf 900812294115631238) (lf 3162479) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 132503030849681) (lf 900805697581842456) (lf 132503030849681) (lf 132503030849681)) (node (lf 6241869907) (lf 806229005090111500) (lf 6241869907) (lf 6241869907)) (node (lf 8121131109) (lf 792718201510559770) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 954870333855924252) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 7084324430306089467934) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345490653) (lf 1112511165563125808) (lf 141302345490653) (lf 141302345490653)) (node (lf 68727329366109) (lf 9445732861622180626480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362330137) (lf 963877535526600768) (lf 4362330137) (lf 4362330137)) (node (lf 8657575985) (lf 8486529189186280128556) (lf 8657575985) (lf 8657575985)) (node (lf 1621361843598311524) (lf 1112518865097424988) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9482770506747171700928) (lf 1071986461069115472) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15637749897) (lf 837761899331797032) (lf 15637749897) (lf 15637749897)) (node (lf 15906480269) (lf 136354475868280) (lf 15906480269) (lf 15906480269)) (node (lf 8855504637150434525356) (lf 8560289124092278980616) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309885))) (node (node (node (lf 11745239175) (lf 3449251) (lf 11745239175) (lf 11745239175)) (node (lf 434227) (lf 1080969473886257176) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 76973800554508) (lf 14698569883) (lf 14698569883)) (node (lf 16443547861) (lf 990876586591436826) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 109964250382376) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362559517) (lf 123158725460008) (lf 4362559517) (lf 4362559517)) (node (lf 57731139264581) (lf 999906881429028932) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023726687) (lf 1062957271447371844) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12148121763) (lf 139651400097918) (lf 12148121763) (lf 12148121763)) (node (lf 1859779) (lf 1008908583192444980) (lf 1859779) (lf 1859779)) (node (lf 136904835899561) (lf 8190984947447971807240) (lf 136904835899561) (lf 136904835899561)) (lf 3244301)) (node (node (lf 401453) (lf 963869285968166964) (lf 401453) (lf 401453)) (node (lf 22549241934) (lf 1117015867252473942) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735759) (lf 8707556834106585333772) (lf 140203907735759) (lf 140203907735759)) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 7315234829) (lf 1144013271063314484) (lf 7315234829) (lf 7315234829)) (node (lf 102157552558725185994768402) (lf 138554573062268) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9372026984762366017742) (lf 792710505600253964) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95668115996806) (lf 3277179) (lf 95668115996806) (lf 95668115996806)) (node (lf 1466531) (lf 1008923974476415000) (lf 1466531) (lf 1466531)) (node (lf 51133398294557) (lf 1112510063635562508) (lf 51133398294557) (lf 51133398294557)) (node (lf 991351) (lf 1153006175592693786) (lf 991351) (lf 991351))) (node (node (lf 10404369013426366930962) (lf 131954482937896) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8389091373) (lf 1008922876038512680) (lf 8389091373) (lf 8389091373)) (node (lf 64328745918533) (lf 1062957276212330564) (lf 64328745918533) (lf 64328745918533)) (node (lf 115457138711704186097745982) (lf 8707854102468317904964) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15369412777) (lf 123159665205334) (lf 15369412777) (lf 15369412777)) (node (lf 11953940565910645915652) (lf 954873084245606452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835670185) (lf 6493947543058389352456) (lf 136904835670185) (lf 136904835670185)) (lf 3195163))) (node (node (node (lf 4630618117) (lf 3244381) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567662002214) (lf 125357748519012) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804051) (lf 630578722608611336) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837160) (lf 990868890010042380) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403111059) (lf 107214464483380) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 1008905283046899740) (lf 1466519) (lf 1466519)) (node (lf 139103322218701) (lf 1153057303689166860) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445854497302812360888) (lf 8117450194722365145136) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 878307492130979886) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592315) (lf 7084387488397454164012) (lf 4362592315) (lf 4362592315)) (node (lf 15638241477) (lf 129754385449030) (lf 15638241477) (lf 15638241477)) (node (lf 70927023841401) (lf 140746078945350) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503515811) (lf 1144039662764933220) (lf 15503515811) (lf 15503515811)) (node (lf 127556839309448) (lf 8486466146488078221370) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846266603) (lf 9445525674049088651272) (lf 16846266603) (lf 16846266603)) (lf 3162411))) (node (node (node (lf 1188972293469052934) (lf 3408231) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369129474381430824) (lf 131956831551590) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 135254830145686) (lf 1112510063367127048) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023635) (lf 9445723834631716569100) (lf 2023635) (lf 2023635))) (node (node (lf 116560313417874) (lf 878300893584719896) (lf 116560313417874) (lf 116560313417874)) (node (lf 8120639529) (lf 131954818383900) (lf 8120639529) (lf 8120639529)) (node (lf 12913288357382577569822) (lf 882803945067020336) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 17114816731) (lf 1062946276331094064) (lf 17114816731) (lf 17114816731))) (node (node (lf 6375858207) (lf 878307492936286266) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 131954818514988) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526567) (lf 135805256138832) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224751857) (lf 999920069864292432) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11879653543) (lf 131951597060120) (lf 11879653543) (lf 11879653543)) (node (lf 1794255) (lf 1117015865776078912) (lf 1794255) (lf 1794255)) (node (lf 132507057823949) (lf 990866690986868744) (lf 132507057823949) (lf 132507057823949)) (lf 3424565))) (node (node (node (lf 147337511141389) (lf 3342703) (lf 147337511141389) (lf 147337511141389)) (node (lf 132503030833297) (lf 7084360455804573614104) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087579) (lf 1112485874379390988) (lf 6376087579) (lf 6376087579)) (node (lf 8389566517) (lf 8707655920994969059354) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 1135014318951071772) (lf 1253401) (lf 1253401)) (node (lf 1007675) (lf 963880282023968798) (lf 1007675) (lf 1007675)) (node (lf 17181712604) (lf 1112519961656279088) (lf 17181712604) (lf 17181712604)) (node (lf 141304224719085) (lf 9445804919216218685488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 158333969612828) (lf 1116999922857476160) (lf 158333969612828) (lf 158333969612828)) (node (lf 140750441922744) (lf 9298276000423524368428) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108608659625) (lf 1112518865231642718) (lf 128108608659625) (lf 128108608659625)) (node (lf 3252619) (lf 8781650099156684619868) (lf 3252619) (lf 3252619))) (node (node (lf 8560118009301034123400) (lf 1134999474738790440) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449747535) (lf 1117018065336205412) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324327) (lf 9445777875628221857800) (lf 69826438324327) (lf 69826438324327)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3293521) (lf 286739) (lf 286739)) (node (lf 7315234829) (lf 131953878761530) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 1144052858850623612) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 8707655913298387664908) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113261375897734) (lf 3408255) (lf 113261375897734) (lf 113261375897734)) (node (lf 1515701) (lf 6346391615862070296604) (lf 1515701) (lf 1515701)) (node (lf 1567320846287716380) (lf 1112511163147206668) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2040055) (lf 1062934181703188506) (lf 2040055) (lf 2040055))) (node (node (lf 120409073885339) (lf 878297596391964716) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389140533) (lf 131956429094952) (lf 8389140533) (lf 8389140533)) (node (lf 13134604257418583777348) (lf 1112519962998456388) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 141304358887647) (lf 8707863109667572662340) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125356406538402) (lf 1144031966183538774) (lf 125356406538402) (lf 125356406538402)) (node (lf 1026932878649893058) (lf 1144037462735044660) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9150634525732254580904) (lf 8117261021547782684680) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3162463) (lf 4764803079) (lf 4764803079)) (node (lf 16040468655) (lf 138551888052348) (lf 16040468655) (lf 16040468655)) (node (lf 16443482325) (lf 806241099449761800) (lf 16443482325) (lf 16443482325)) (node (lf 1153054011597586608) (lf 1071933684510670860) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12147957907) (lf 13423370384) (lf 12147957907) (lf 12147957907)) (node (lf 1368215) (lf 8412553052910864777244) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 1112496870435356698) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056315) (lf 8781532981377116962864) (lf 2056315) (lf 2056315))) (node (node (lf 761885) (lf 131954482987054) (lf 761885) (lf 761885)) (node (lf 4228341807) (lf 9297996777246626889772) (lf 4228341807) (lf 4228341807)) (node (lf 16443547845) (lf 135805658841158) (lf 16443547845) (lf 16443547845)) (node (lf 1729453183866994752) (lf 1071977664975962182) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 1384489) (lf 1144040762276560998) (lf 1384489) (lf 1384489)) (node (lf 647235) (lf 9371981919621785370682) (lf 647235) (lf 647235)) (node (lf 1941613) (lf 8191237149027105013768) (lf 1941613) (lf 1941613)) (lf 3309867))) (node (node (node (lf 110511187370119) (lf 3309929) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524526737) (lf 139654084034686) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120868889) (lf 1062947927477813256) (lf 8120868889) (lf 8120868889)) (node (lf 2056371) (lf 9445732841830971326476) (lf 2056371) (lf 2056371))) (node (node (lf 5838675991) (lf 1035935126880305176) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 131956428996636) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 96762392371248) (lf 140202699612319) (lf 140202699612319)) (node (lf 9372081034554964132026) (lf 8560280138883256778800) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966579355) (lf 1035935129162006586) (lf 14966579355) (lf 14966579355)) (node (lf 4362592305) (lf 9298113870836938735660) (lf 4362592305) (lf 4362592305)) (node (lf 1108016365787996326) (lf 130849870561360) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 141304224686273) (lf 1153042459476590672) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 128104984289447) (lf 109961632940060) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 1135039060378615872) (lf 1925339) (lf 1925339)) (node (lf 132507057627309) (lf 1071931485487497224) (lf 132507057627309) (lf 132507057627309)) (lf 3424567))) (node (node (node (lf 112711552868493) (lf 3424627) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 1080962876816392216) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967087323) (lf 1112496869495832588) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 882790194729222170) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410057) (lf 963877533244899358) (lf 3825410057) (lf 3825410057)) (node (lf 104466155454618) (lf 8412490009113151242280) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 107764152664132) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345131228) (lf 1044942872669372484) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 117661167542358) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 1080969475362652206) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 1112519965682810988) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 8707908159957497610334) (lf 3211529) (lf 3211529))) (node (node (lf 7181131823) (lf 123156846215212) (lf 7181131823) (lf 7181131823)) (node (lf 16040845519) (lf 138554572865660) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 6493947545257412608012) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 15906218125) (lf 123158188392512) (lf 15906218125) (lf 15906218125)) (node (lf 6241820755) (lf 1135043461646352504) (lf 6241820755) (lf 6241820755)) (node (lf 132507192107185) (lf 882782498147827724) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316510998665) (lf 3277185) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123072213014) (lf 7084324429206577840156) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 1062926485121556492) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 8560280126788628873242) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952629915) (lf 109964250415148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389042205) (lf 1080989266169593896) (lf 8389042205) (lf 8389042205)) (node (lf 130307497681093) (lf 16576544838) (lf 130307497681093) (lf 130307497681093)) (node (lf 140204578824383) (lf 8781713136357328388164) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3154452519) (lf 16107962563) (lf 3154452519) (lf 3154452519)) (node (lf 12027736550504854511682) (lf 8486367067296275890234) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449976939) (lf 9445426594857286320136) (lf 7449976939) (lf 7449976939)) (lf 3244321))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 125359359131748) (lf 1450033) (lf 1450033)) (node (lf 5839151175) (lf 882780301741817864) (lf 5839151175) (lf 5839151175)) (node (lf 111830139851395718072385586) (lf 1044912086343876620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147990681) (lf 125357412974692) (lf 12147990681) (lf 12147990681)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 9298154428528259072156) (lf 84670381948954) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833435) (lf 999895880608301104) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230797) (lf 878307492533633076) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 9150449846254446313516) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 120958292295760) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002353) (lf 1071978764487606342) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 57728186064937) (lf 1135043458626453624) (lf 57728186064937) (lf 57728186064937)) (node (lf 876611) (lf 1008922877649125440) (lf 876611) (lf 876611)) (node (lf 1639370194860933164) (lf 9445615746041636225032) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3260781) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030849705) (lf 6346382606463792283672) (lf 132503030849705) (lf 132503030849705)) (node (lf 189124053729304) (lf 1112519958971924488) (lf 189124053729304) (lf 189124053729304)) (node (lf 9224480056518695862450) (lf 8781713105571002810380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 1117024659453181980) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161129118) (lf 990890336124108848) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492573) (lf 8560289146082511536176) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 999903581552459926) (lf 1144021520219095098) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1056833) (lf 1117015864433901612) (lf 1056833) (lf 1056833)) (node (lf 57731273498665) (lf 999920075568562268) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956119745) (lf 1153043558988234832) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15637815465) (lf 963857191340261406) (lf 15637815465) (lf 15637815465)) (node (lf 13758931085) (lf 123159665246294) (lf 13758931085) (lf 13758931085)) (node (lf 139104127393965) (lf 8707854069482969071624) (lf 139104127393965) (lf 139104127393965)) (lf 3178813))) (node (node (node (lf 112161729937549) (lf 3252619) (lf 112161729937549) (lf 112161729937549)) (node (lf 8855301943827497320592) (lf 900822190256504856) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070931) (lf 135799081844748) (lf 14967070931) (lf 14967070931)) (node (lf 16980549861) (lf 8707745992987516633114) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393353) (lf 1144021518340046878) (lf 12416393353) (lf 12416393353)) (node (lf 137451504287898) (lf 8486340035802906968104) (lf 137451504287898) (lf 137451504287898)) (node (lf 15772442787) (lf 990899682174271556) (lf 15772442787) (lf 15772442787)) (node (lf 1139548161054703836) (lf 990899676335702084) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11611218083) (lf 16107765955) (lf 11611218083) (lf 11611218083)) (node (lf 811075) (lf 131956429144110) (lf 811075) (lf 811075)) (node (lf 132506789388489) (lf 630578719320277000) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326217) (lf 9445795942803289505896) (lf 3326217) (lf 3326217))) (node (node (lf 1342130966965354530) (lf 864790094165835828) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 22549241934) (lf 1117015867118256212) (lf 22549241934) (lf 22549241934)) (node (lf 132507192090799) (lf 8117261023746805940236) (lf 132507192090799) (lf 132507192090799)) (lf 3293511)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 1116998270368809024) (lf 4228259887) (lf 4228259887)) (node (lf 7852433477) (lf 135799081689100) (lf 7852433477) (lf 7852433477)) (node (lf 141303419347177) (lf 8707745985290935238668) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570224147) (lf 107213659177000) (lf 5570224147) (lf 5570224147)) (node (lf 1515671) (lf 1080958479038251036) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 1071933684510515212) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956283625) (lf 8707908122574102265882) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946378253) (lf 131954482970668) (lf 1946378253) (lf 1946378253)) (node (lf 11658900736126495326236) (lf 6862999537914772619308) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 130307766132933) (lf 135804584968262) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099733975230) (lf 122052099571782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745435815) (lf 1035953271707844708) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768159698950) (lf 123158725607482) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876643) (lf 8117360100739585015816) (lf 876643) (lf 876643)) (lf 3375401))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 138553498665084) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631447) (lf 135798813491208) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 8191345237617185357836) (lf 2007251) (lf 2007251))) (node (node (lf 98966516727954) (lf 139651064135806) (lf 98966516727954) (lf 98966516727954)) (node (lf 4362543145) (lf 1080969474154692636) (lf 4362543145) (lf 4362543145)) (node (lf 52232909938719) (lf 1062947928685772826) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599019) (lf 1153018270220599344) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080595991) (lf 1035935128759353396) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 963880282963492908) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 122057803939920) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969569) (lf 1153049056546455622) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10920940892388331929608) (lf 810731505474502680) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1679555) (lf 1080981571198697536) (lf 1679555) (lf 1679555)) (node (lf 139104396091627) (lf 1044909887320539144) (lf 139104396091627) (lf 139104396091627)) (lf 3309873))) (node (node (node (lf 900812294652502150) (lf 3211631) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106114751766697) (lf 1008892088638734360) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255152219) (lf 1112473779751305228) (lf 8255152219) (lf 8255152219)) (node (lf 8121131093) (lf 792718202181648410) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 963877533110681628) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 1008900885134540830) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 1044933531652653104) (lf 140752589668572) (lf 140752589668572)) (node (lf 8389501021) (lf 8707908134668730171440) (lf 8389501021) (lf 8389501021))) (node (node (lf 4362313753) (lf 123158390112320) (lf 4362313753) (lf 4362313753)) (node (lf 141300197744817) (lf 9150611975841031946284) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621361843598311464) (lf 1071977664975962163) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 9482770506747171569856) (lf 1153051255569743952) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 101716705222793) (lf 864783497096069160) (lf 101716705222793) (lf 101716705222793)) (node (lf 1062970472097415308) (lf 138553499123836) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368015970476) (lf 8707863076682223829000) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3350935))) (node (node (node (lf 11745353873) (lf 3473785) (lf 11745353873) (lf 11745353873)) (node (lf 483379) (lf 9298023787849274884120) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 135799081926668) (lf 16846119067) (lf 16846119067)) (node (lf 16443547829) (lf 999883785980395546) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738724379) (lf 963877533915988008) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389140539) (lf 1026930677478359080) (lf 8389140539) (lf 8389140539)) (node (lf 59930162520133) (lf 1112511166905303108) (lf 59930162520133) (lf 59930162520133)) (node (lf 69827243663423) (lf 1071964470836330564) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 15369347235) (lf 123159530987604) (lf 15369347235) (lf 15369347235)) (node (lf 1613893) (lf 9297996781644673400884) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 8559919828922833928200) (lf 128108474212521) (lf 128108474212521)) (lf 3260685)) (node (node (lf 3288702989) (lf 123157383086132) (lf 3288702989) (lf 3288702989)) (node (lf 2752593) (lf 1117024663345496150) (lf 2752593) (lf 2752593)) (node (lf 140203907735727) (lf 8781343810401557757964) (lf 140203907735727) (lf 140203907735727)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p43220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4426097910790ae3edc2474f3d87ce07f486b90e707663cf48768f429e7b0f8423790bf07b60d4c1d990f90e1a1c3c3898f411a5a16e442988850f720914124821b035e06e40478f3d002e006401e803b07a20ad4147818f0a2a16b2882c3b30436440e17281f4a1cf08dc1f0835321ce22143dc82450436440604690ff811e43f601a8098a1cf0ecc42985b921cd43ee6de8dc31b8a43de237870f21ed43e623790f789ba135a87ac03501220222879c12f091d43c61bc83d70a4e0e3a877c0a31fdd435e1d990d721db16e4875c853110a430a860c0232181435e1aa83e121d6435c1f28f350e4a08dc1b490e1142e257c5998f2d00de11bc86650eb846e0f8471690e7110a1ee41228249043606bc0478015002e00d46e0802300ca1e0441b87dd21d2047409881251e5a3fbc74150e986460a2c10c818aa1cf38b43bd90e4a1af1c9411b90e121ae3cb2872c12b00cd43861f28f3521c204740948e8321c7028c23d8114a1c30ec424790df9052218c40683fea1af0da486b8e2d0256437603390db8f0643663ef881107fd435e1aa90d30956435659c806b1441434e1ed83e100ea02446e080f107fe203c40888370fbe1efc3ce824502d6086c090808f1d0600547f750d187663cd4867c20b0b71433626b8bc5219741f431550c98ef6214c1d985b91b8238b4863c02300c94316845880ea18720241ff50c18766427a85fc6950d22136a85ec3c1077a42ee34a869109a142e60aa8347011d42de15286530a9542d630d860aa167076402f50b18516063a857c02300851e264318788a15338548548ef0a15b187430650ab85fe07d2854c20f214f019c3bc90a591061e14851c2e50209428638784d6a0a3214442c8883106e1e143c09050a13f4244032509d8dbe083c098909b8b723e5403350998b72425e840882aa12b0efc849c289050e0082848cf950b71423e36885b8a11b1d942ff875ea11720dc3df5089902220b41fb83b10919421e1e9842d071942160cc8f7ca1073e542db5081906e216226cc3d700f1135626c83c709a941fe1e483cf09a541f62fe85f507a141ee06e8442a00f1a441a190068e3f1a4438f50798d861bc2177c28505de05f483bc0a3004141a61429068900b20141dd50758fca2022839c02720e30194837c3f720db1e0c3ef8810a0d70b3c05f506986820bba833c33d06c91aa634786a89f9b1a3c7e650658efa010c831c8770ee11ab634782d50b021ab2830c68f0d59417e44288529f4f1a3c7d3505d85b63e9a82dc58320ad416619e874306d5222e446888aa0af1a3c16c86a6a0ab0aac1b55053a0820192828c0630006040a3f2c8850fc9413e7ef8384a09b3e5c3bc504b86e2410e013904300c53f362c38fcca0930384823c409088941161b8806520870e0c820c7830fbe1fb281fc00700c540f64178883100d40ee2b69036a0730b2c0f350378346153281ac5110cad400e34782d9200540ce347857d0d4d40c63479002a05f0d1c3054fd385a20cf413583649f3b06f414b8f9d0f3d1e3e14b8fd30f1d40b634886bd0e351586349856120151e8e43487a2a0570b240c750298b9a1bd2813c6770de540962bb862ea01f0a1480750238f4621a443f50218ba6063a80fc5c9031d4076804887aa037058c80cc77b202f22143ca50158cee1714298864b0ddd404e33d86f29fff19ec7ff50119d2e047c720500f866e0bba424c86910914036347867120160a74353486b8d1e19d416786a68ed71dac4358636a01713bc2a6500991121f12803c6c90e3d1f2e3b587cb052d21164468844a00b06a42fd854ea00719bc35350018d7a195a7ffc6bd0de53ff61428f8a9ff70a1434886c90cad3fe6422888d0f3d3fde1038ff58b3216e27f9c6bd0e393fc60b981ac9fdf11d408a46f982320a14178864305691bd637c863b0de93fb614286c305ed3fae347867115193fa614282ee98331a3c60c4fe78cf21bda584c68f16110db634981a709ea152a1b4c36d05360da260cc2d90ce61aaa60bcbcd182e1ca460c4fe581460452427c2d703cd0d7e1b0835f05691da63b4884e9fc7085c1ee80769fc33ef47df8fdf90aa3f7643b87e69fb70b440f38fd985520d927ebc3db027201d27eac2d50d5920663f2888510311ed611382970f6a3f4e43e87ce9fa31a3c7e64fcf87ae01da7e6c2d90d593f2e31d864d08653f2610880769f8f068c2a74a8d85b21aaa542ca8515192c4616d86ac96130b6c3554b0796222c242248b06950b2a1c2248a849f8b19c43524fc38ef622143dc4fc191061e9a7dfc3710a0600941c2476780ca1df43b387e707093ef628185b69f770b241b34fb98efe3ede43188289f6b168c7da801f0a9a14b430383930bb21b1c33c840b0cad3ed60d381a50c151ebe3b487ae9f67168c1e84fb188ee195a7d7c8850f513eb623d83d09f5700bc0214fa98b3a08840f94fa78cde1aa27d2c1e300b93e8e169836a9f43222443647ef91061fba7cfc5990b6d3e7644687ca9f37075402e4f998f4e220c3bc4f9386921af47c94f9791061e127cac859106e1e027c9c691099a1ce438f4f91815a00827c7c3ef0c1d3e3634981a305693e2e1a186c905e53e261f9808e9f0f05ec0104f8587ae0e3a7c1c2d301f13e0634886031eff06a42a84b1b982a155c58d41cf83c2073c15a4f7d89d614fa7bdc1770041) (q (ReplayFast.packedGroup 6 0x11bc63b8e311c5e137487b870f095e054c384502b86a644441f0913293a342941e983c321da027411b83e1076627448a090c91e46389477486d921ca0d4c7938781106e21643df85b71f7a091412484fb20563c82864d0ed013a08dc1f083b3075e0f947148f351dda0d4c86490e50db2009c6de87811e7220dc3b38fe10f7e13ec7998245049240ae30c821b035e183450e808b0e220d8c00b902a93a34294888914713a608dc1a989cd06d21d644e85147895243b411b821913dd451687b8369043227aa8a1c08b02aa054c00b803d227b063c89cc28f0569429687682370132429486491379c4a44d60959134a19343b41f28e290256450a852c3d3078643b404e83e1076644448528f231c4a3ba436c9139226e019c79387810e1e43dc41b807f10b218347de86191e41429611b9111013200d487683e1214a44f2854c21b027a023a852c3e7222243241e990ed013a1b6489b9145027a01fc0a790a506a60f0c87683e1076642a28a2d11121da08dc1f090f706a60da410c8a96a19343b408e90c9226b08dc04c803507c2450c89a8e24a28700d41f083e5226a38a28a0d13f1e4a0fb478f513f87ce0f9479b50c9823a08dc04c803521da0f84864913da26a38b2864c11d046e02648769139226e027436c84a9023a00d41e983c321da0f841d9913d027a01fc0a790a506a642a6864870f2152183473686191f7a3a02864d0c91c6142a61d983c307c20ec438790a90c1a3ef430c90a71c5544f61e090ed046e0f8487b84d7011e0d4c1b4913b8bfe086459a513987ce389403383530f0220dc3df8221048944de11b8099006a0f84717913586a644ce87287810ef620dc44287bf0f2a44c6122821b225f3cf4047512d81ce0302895c70f0c1944a633786f6a24f19e432b51258d860bc2891c37d0cad4486078816aa1f704bc87d47d9910a1f6288fc2d306c5440e1d99102a22b3f04428510f81ee0ad287dcfd71e39438610d834d0489429642c90a5106e37cc3c0806685d308644f8409d813a44541748353025e048408e83b31e46447478e911b0b72028c88f42e9813a438409e8353222a0ecc1748f22a1c30d4c04e90fb222a0f841d98f230b72214c42b90e1110a218c73d87b90fb609141248323063e086c0d7828b05be02340478015002e044c035818aa1f70ecc876910f023a0d4c87d812b025e38b471385b901463fbc88fc47510a6215c09e8119110a218c16f87950fb60c6c14580bf01ce05a288ec1211cf5446e73d90ef1e39446620a8490a22f02446dc511584163c8a889c14f21dd4446888814f21f5444608e90e321f5443e04e8e2521da02741d980670f0220dc42c85b91e45442e42b831f2213218c3ed50ed8416082471650e78b72438642b88630fb64346172831ea1831f7c3c1509b804a0e0a828c12500cd3cf609e81669a530ec408f90509a4b0d740b34adb8e1e11bc1ed813909ba12c4384d0e909a102760fe83e507c20274868835310a6216444288370f721e04122821b0e1236f401a808b012243947144709813a0f94868885710c620a48738f2906a60f9c0fe8853110a1ee4122821b04921e5468e8f371e6a3cf409e823707c243040dc8e291e660f6c318811d024239fc0a680a308ea0464178863b0d961c1c83c83d106d225a2383c6190e161832318c0f102c1027679e813d03fa0ecc0a7909b0e0e027409090ed1d0502761a983b3013a3a0c174d1090b710b8e4318798813b0ecc1d8809d15b616e204ec35307ca0f9c1d88f431a5234940b387950f36221441b87870fb21efc44c810502060c8c12282490e5e0b8c174809d032e06d438490e10c61426e0fe8f3d027a053c1a9909b221e0484885510f87c20ecc7418d8b0b7200d404888530116221410d910d8f720912885c35307c20ecc88585b91b8200d4048808b220b086c88282450f4f1e9c44187b6a2170d4c884509b86a63cf409e81fd213643ee09581211be5426e1d990fb1be6426c74150fb876642942dc8e2d2193019c87d877aa14b0ec456dd0a510a11c1e0fe8f3d027a053c885870f02aa43243838adb024204bc73e4adb86a607f41f083b315b616e479682f521ce1ee4596c88510492b6e1a9885710c61f6c414831f21ce0b9473e47079e7a053c86483e703fa04f4885870f02aa0f941f083b307621c1c2dc8e8306a6048417a87b90f7a221443187870fb21e64507c1030646058404d828b01ce04e405f42f59d060914124821b03723cec30c860d0b560bd41728ab1141e1f1e0358b2c8e0f0f6c38783e108de1374268869502a6053c09e885310ae221443187950f721f6c1a982450492065c0da81b9221a1c940b0831f064603a413f832f0c6221f444882e505ce3a04383861902722b6a318c7cf0f8e0a5c318828ca21b047425890e9884e1112864c03f03fa08dc1f090c9013222143dc910d1c5a0d4c09582450492019c10d81af0f02022c41b80170fba43a2886c03f219222143dc823707c20ecc2dc90c110a2215c6f9888310c60d4c09087a70fb6092488281af0116005c874510b87ce0ecc7a08e850b720d4c090910990a643ee442879502cd43ae094848ea1cf0ec487950e190fa224286bc69508893cf61f381fd21ae0f941f083b30762439c87a8f3d1b8243ec2dc91091b753cf61f28f3d21d6434279ecf3d03fa0ecc87690e11e59) (ReplayFast.packedGroup 6 0x1e0e3c186d1013a2ac4384c3e307d20f6c3e38ef902721c223e3c3e307d21f1c1ed912f06a60fac7aa820b046e0f841d98d29079e11d474591051d0e37247f081391ea21864306871102ae0a7c1b18abe8f8f0f8c1f483db225e0d4c6a18d3f07d63d5410583e121ea37247c58ef921f60f3c23a8e8b220a02343e3861922c23d428c0c4fb0b6d1f1e7458d3f0f8d3e2e1f483e307c243d46e483db225e0fac7aa820b07663e2c7f086191ea144be08e8121096a11d47454f8b87d20f8c1f083531a7e0fac7aa8d29079e11d47459105011a1f1e3068f8b0f8d34a61ed91368f07027469486d104160fac1f483e3046e0f843c1912f1c69452e1bc91508f070f8423784b5095e452c71d8415023a08dc1f083b1075e0d4c87287810f061de441b87df11061efc3f68785048a086c880813d029e3a44081842d00060e0c77f4d2987a61b4410583e907c608dc1f08d291c6a3be401383530256440c0324d2987a6082c1f583e3046e0f841d983b1075e34a471d8e1721ee45ac09e814f0c3237d471b81210a063ef44288855110621dc3c287e70206000c1c24d2987a60f041f583e3046e0f848c0870f21ee45ac268813d029e186421a820b07c60ecc1d883af230639bc77d83530256439469487810f061de42db88370fbe220c3df87f90f0a0924081855700120e728c1c20b07660ec401380650f021de441b888310b21e147de8e8d0256428a8b5c70f22d54606105823707c20ec41a9812b21ca1e043bc883711061efc3c282450436440409e814f21463a428bfc0270a061d9a8bec415091945ee0dc80f1009145e60a1917781e2058a8bac3b108360ffc8b9c48d22e32cb4404516f829e438a8b6c853110a20228b5c7610eb60b541b181550466135c1e7860ca1c31d84870860ca2d3086c12250dd825a43728a5d0f702a6452a8b3c02722cb436c032516387a643ea8b0c1b90ee30d4c07882490f7621dc3b8804980920004023515f8262457620d904aa2b73e0c169915585560d8a8a9c77110ee1eea827cfbd0a06413a8a8c42d072543ee1bc90fb095d45162158425228d44761bc8392a23703547c151178efe0b8c0b550fb885610948a650498d2a4122852c7610eb60b541b14e7f94ce0c1453a49d3833e08d2318c7e50f290bd614282f0813b0274368863105ea3c8c852820b0dbe1b647938e7f22820f6c36883b306a6446c09e911d029604dc23a84b513a6024488b80f102d21e543cd8799110a20dc43187a90f7e1dcc12481b91e42186487d830903ee00140058040a1f729847c18abe93a743ec4e987591399447609e83b1223a451473d51358f0a220c3c9511ba26a03ec09b911aa26b3c7c1d8911d1cf6050c8a24e7f9e4e1374558c3db08de44da17ac09d07ca39fc17a8ab0a1b30b6c15a4ab19e521b7c79a42f5813a39fc89a83e703fa18c41f08ab1027a05540a790d91e5a3d047a18e8306a604bc387910520563a1c3cd8dc1106e1efc17a50d98dbe455473e4e87806a02440454ab1813a39fc31883e121ea3a1c7968dc106a604bc8a847c785ca1f1c5584e878dbe36ec1a991531cfa11ec8a8811d1fc939fe31883e51d0e0d4c73f813d21b205a40788dbd22b302447eb5157806a024402e5155824240ac86cd0d90f3939fe1f291551cfe04dc877515587ca0f8487a8dbd22a70d4c090915181e20ffc0b5881121a71f7c3ce4e8787ce18c404e86d10762434c09e814f02a63a1c36c8e83024245168158795110a1e1c8514e8788de0f6c11b83e1228a452c1b48d311a663a1c1a98121229f04e425b88d9085e109c8a6d14707a1452e23784dd0e1e12bc26890478d2a411a8a4cfe90d9d451e2d585a90cad434e31881fd013a1b448a386d906aa452409b90d2a2930274368863107ce07f48a386d91e82349c11b872506d20d5423783db07c23a0c882808d011e00641e885ab05ee434c172806b164d451e237823707c2451c87b836906a6452408e81211fca3a1a8a4c3db07c2452409b811511b22afc00a83d10bee023a8a4cd3107c23a1c882808d011e00641e885ab05ee0b94593806b1551451e1f3914588de0f6c7a284dd226f04e425a51358db21b6c79650a59e461b7c78e4631813a18c485290ed046e0f84897c353222304ac87291038f021dec41b88850f7e1e54122821b2202432609e902aa14b38b436f8e26a0570d4c0b349d1a2060b943d6878902091c2621684b88c6343b41f087090c623894872812b06a61e043bd8837110a1efc3ca8245043644dc8154631a1da0f841f28e2906a6439409587810ef620dc44287bf0f2a091410d89d10116023401a813d0c6236f279ec2c906c527461f291351c511c264e890ed013a1b4411b83e108de1c247918e250db2439409583531e4e1e043c187790ef6137441b87df1106221425787bf0fda1e143ca824504363cf4815c08b011a00d409e86311b713cf620a83e107620ebc04c8035011e04f40a78e7b020610b400183831dd11c26876823707c20f9c88887091c5a3d041a990e50ef622143ca902b01323cf48a2502b86a643b471690e50f0220dc3df824504361dec442879522220f8401a912e8e13274404e86d9205644441f390ed013a1b441f0870906a643943c0877b106e22143df8795048a086c79e808ca057027436c83e713a243b4368823707c2026401a902b0e13))) (q (ReplayFast.packedGroup 6 0xcd61f090f507c61b7c6e386d91e9e1b4419a47e786a6082c1d98f4d1d221b7c873470186a6082c1f183b307621c043ccc5b910ae218c3ed8829063e123c384478385ca3a4a384c2e51d111c061f183e121ea0d4c10583b30dbe371c078877102d606bc3ca879b110a20dc42987bf0b6e091427d821b011a023c222c06b072b005c0c6433584160f8c11b83e122d618648b08f4885e3005c0c540c3808e02741f483e30766030c7a38e35213a3d4a061c09d07c60d4c11b83e121f602741f180470e120d4c1d983b104160bc409e814f02760cd436f85b910a2214c42b88591106221443188370f0a1e543ed88290f02446406143359c661e0c74442f1813a0f8c1f58047072a082c384835307d208dc1f09101046608643cc82f106d21bd459c86d90dbe3d3a178c7250e1e0bc454b8759153d0bc609d80fb08f6028c85f84db02360a14178864d0d5e1114065829f06c62b7459d83350d121c040a488930f2320e43c84799846e0f8c1f5839507c208641058709153604ec23d90a1141d1c26095812f1c650e561d98f4d213a38ea023c709156e139404e87090fce0f8c1a98395008e047409091131d1d011e1f183db008e45646e64047805e03c40b5879910c61dcc0238041037200947ac8efd06f222562168527072517ce2268ab8872b082c04e87090fce2adc11b836906a60f8c1d98395024217cc09e814f1d263f5c36c80910b72363442980f1110a1e540b445f382420474105835308de02741f183e1076642fc2f986d90b72214c42b888510c61ee444a87db0e5e1bec26d8ad705060a2c122831b04360b7c047834b007a00ec89c45f3a1de3a4a1cac09d0e121f9c55b823706d20d4c23783db07d60f8c1f08ab11a52132c09c88d9157e2ae41e883950be62af2694c35308de08dc1b483db217e04e446c8abf07a2432c2fb85ab09b6023c01d84450c7e102437884b695b7003c0fb4ad7848a086c0478015007643a40634ab7813a1c243f383e907c60ecc26e8f5304160d4c55b811d02423a2c23a8fd70146024408c8fef1b920b7c09e802f01e205a43ca8799110a218c3d4877300822b3600281f6956f0f8c1f484dd06a6350c1f58f55046e2b6c5668d2908e2126424a8441157e2adc55c875308922b02566c4dd0eb21d5c19d8363053e0b4c0ab8447026e2b34530844d15ad34a626e8d431a7e0f8409c8d290e9a2afa694c3db229d2b6e1a9820b07d20f8c1ed83e1076643d46e4802f01e205ac3ca879b0f32221441b886310a61efc3b985b7048a010427d821b004a023c77c801922a11f9e1f1823707c20d4c3f38e39041244423f3c3e307d61f9c26e835308de08dc1f083b3041634a409e814f15b61b642dc885310b2221441b87950f0243948158f8b824237d2694c369220234a408e812b024243bc6fa4d299562086459a8915152e17dc254c4a907a12ac67b0862b0db22afc2558bce8fcf0fa41f1823707c238d47a9820d02560d4c8818f8a8e130274384910507b608dc1b483e907c60f841d987e71eae3d4c36c8355041616e4428885310ae220c44288630f0a1ee43ed8ab1027a34a408e8121225e3a2c23a80a30962046433c90789a530fa41f583e31eaa0f841d8831f06460a2c69484751d16040c04d8139018e126c5614d2985be350c69f83db05ca3a2c09b8ac311b2046425883d1015619e48a34ab1848a086c0478015156204740908fef1d152ac618f832305162ac23f3d105046e0da43f3835303fa0f8c1f58f5d08de0f6c1f083b1213604f40a78e8f024234a436882e5219b0c7c0828f970fad426e26b90cd0bfe18044b283d08fcf11bc88283db046e0da41f183e107660ebc1058353226e16e44298855110a21dc3dc87e72276053c8c2811d024212c47eb8415085a0244737909b1b1946161a983db046e0f848c1862b02722b0c46c84b107a219e42d586f0a307428c50e513b846e45a4866c08f00324332851d0a3166944de1ed86d1226d441688283e907c60ecc71a8f571ea6083436c90911f1544161f1823707c211bc1a98a0f21f738e410490e50f0220dc3df82450436440409e814f0f063a3a507c35307c60ecc1058a0f027a053c56d86d90b72215c42c8863106e1f6c3c090e51bea429e09090d095b738f43c18e92941f082c1a9823707d60f8c1f083b32202135c10d8a0f0db216e442988852219283e1b4913b1ec11f1e1bc83a1210d1c2604e83eb07d20f8c1f087091a963d4c7ae90f7027a053c0a98e8f0f062b6c71c478382420ec410490a68e1302743c187c70766082c2dc885710c61f6c42988850f721e541f483e3141e34fc38486e321f604740908e8b08ea028c08c8fef06820bc287dc35307c20c7c191828b156204f4122816104363a1c0788dc895630d4c1228249043606bc046808f002a005c0c5806b1fde0b947454a0f8766082c2dc885710c61f6c42988850f2a2144441878507d60f8c1f0846f1562283c38790f709a2054c34a8ada941f0d4c1f083b121f604f40a78e910242283a87dd0f90e6e1cec5e250a380d62afa3e3c3b304161e0c2dc8859106e1e0404e87c71f170fa41f190e51c691f1e04e820b07661e0c2dc8859106e1e043e3885111061e141f183e1076243dc09e814f21ca37d409090a281870ec48728df50242040c191816101360a2c07380c28f8f0fac1f190e51c75) (q (ReplayFast.packedGroup 6 0x14fa1c1c37107050e1e1b8838687030dc41c0438586e20e1234ec6870d391c1634487048e071a24381439f86e60e7a1cbc373072d0e761b9839c87370dcc1cd48698aaa2fb2146c27d05190e661b9839890c70a14892485d9026446241cc3f12199204e1f1913e8fc30fbc87b47a58fc21e923efc87d10251f3e43e87ce8f631f7c3d8478d8fbe1e32276c88509d91ff644287fc88db20e4236484190d22102061c889018520fe444883e8f6722343d94837906e22623eec8370fb91aee43186ba909b218c44b481d90c62072203c877080d20ee43b884c903721dc40d47f390ee1fca3e9c8830fa520be441885c9043220c41746bb910e1aea31bc8750c6d207e4398636902721bc31b480390e218da276c83b09d911b6410846c9003207c23644079026101a1ddc80107751ffe3ff83ba8ffb1ff41dd47fb90060eea3e9c7fb07750a5e3e982968fa31f4414b47cf8f9e0a5a3e6c7cd052d4176347905c8d5b1d5435650378d2640da81dc693207540ce207907a9fe71a447f9500d85b240ca802c6932009158e2b1900ca0171a4c8054fd38e863f4a588c68f16213f163478fc49fab1a3c7ea4a8d8d1e2a327e3c6931f8d1c6e348871a85ef0a1417b47238d221c8a38ec6910e39104e1bd84128d571a3c35546a78d1e1a9a352c68f0d490e361bc838c8e431a44390454d8d2615327bfc6931efd154634985508a931a4c2a4454b8d26152a2a7c6930a9d13e61be84f887230de41c844418d2a1102221c6950885111e34a844687270de41c950b787e644ea7f5c649216d15f62be8fea9f0b0de47c2483590c620d28dbc28f017d46d63f2876ea367075c0c6439387a610ac2978392a25f11cc89751b189f606328d7c1d500b146b61de83c7096146ae1148ff0a35308a415a4865906e21928d3c3d3071f0de41d5838e912b0f4c1bc8895210f0de484351a587e6468e117860a8ef722143bd91a0807300dc01c51a1840e0192843c3ab210d467e299858c807300e415a519d8b2e17c28cdd0af00820b147ce519989f616f28cbc20700cd46567fc81bca3273f7c2db5191889601028c7c027230d46360119186a3170de484347778fbe1dda8c4c69b17b9461e8378062a30b19dc3785183876245ae36f848ea2c300bc8575151805e29827d0c2970c6e3e843e649d1876227428a7c1db0569450610c8192a27700f4118808aa26f052c15a512f88e2195a894c00f020d1d9e0138766a23345041f483eb1ea9425e84b85ba939704ec4e5511383ca0ad27c5c12b1f1544463d7878a8fab0a5c3f087d4a20f1d8489487628f0f22143c351058036031280bc16b104b405c4125103874a1632866c47b029e433287dc1b9009143a63b790e7910a1dea871c37b07a143561bc838ea1a3008c19a4a79805e29e2558cab100c520a641488630fd1433608a90cb802a0222851d0a31c7e04a46fc50a3824a04c474a50a18d8e1c7a84dc6df0b7134a601181b900ca2b767e1824895b70a6c11a4ad79f86091255ec03500b12ae638882330c192ade89284b485e70a141a082f295631dec442876f14c129e60118a6181e20102507c12b024204bc6fb470187660ec436f87009127192c2d5854d0c2121b614282f28fcf086448a47db853a08d23e0c1b904911efe1a982448f531f7c3e0479d856a1e6e0ec80f700b11e1630c86a30eb91c0688385b8866b06e47d540c390da18da04ec16d0319011e04e83e907c60ecc1d8804701860cd47a38f530dbe04bc10583530b72215c43187db10520c8c18f84910516105417287091d150ebe1d890cc866b02741f18335008e030c1d7814f1d1e04f41a98f4b025e0b941d88700875f0f8c0fe83531e9604bc11b83e121ea37343c2847b075e0da437a8f5f0db61dc686a8ac2875f00bc1a983e307d63d741f083af0e1e136c21a80f102d61dc43cd879d037220dc3ef8f590f7e1fe430c8245073a086c2998f8e8f0b0f8c74782e506a604bc1d983b10f520c7c3ed87d710c6220c3d6878510a51ea61f18e8f05ca0d4c09786db1ebe0f8c1f58f5d0e1e3a3c1f090f51b9a35243f3808d011e00ec3d481b91eb2186430690a30b563e0c17b80f114f11ea61d983b104921ee444287870f52214e56d81068fcf0ecc10d82450f723ebc0fa43358186011c19a809c8e1304cc05180c6866b0cd41f1814f0e121f16090812f1d111c2619a814f027a0d4c10583e307660ec43f385b910a6215c44288630f2a1ee43ed8829063e1c243e2849090b30b946c647c586a60c8c336831f07c60f84122824902c2086c74387c521a236323e2c2b9065e065c13e80e9051a1f1444487cd052e0b9465b47e786a60ec436f8e890e121c06082878511061e4c0b3433587c60cd408e8121025e438c744433586a6082c1f583e307661c0423d87e7066a16e44298857110a218c3dc87db063e0b7c08d801522d23e2219ac3e307d60f8487a870108f61f9c1a9820b07660ebc36c86df066a3d3c6e3870f005e136c0788771086a05ac0d781b90f2a1e747a488850fbe186442987f9230616dc1ce875709f614cc2c547e786a6082c1f083b31e9a1b7c2dc885310ae221443187b90fb6091418f821b05be023c3ccc01502351c061a9820b07c60ecc1d8879907c60fac3f3870107c243d41a9820b046e1b6436f8f4f1b8e03c43b881b91e9218648c1915b14c1) (ReplayFast.packedGroup 6 0x3eae2ab8faaa16703dc859535989ba12d29abc09100e9413e1b8904ea6ab025c8e45353831203228dfc025237d4d4608e9340a69f168c306534d878e02047f2534b807e22529a4c1d903923dec9a3c0a10569452e8a587faa68b00245305343a3fa041a9a0c09323913e161d58f84a67f0bd436583d0a67b4964262533b88364c2a969c43925a54ce621c84c4a66f1a6c5e352dd84024b7299ac0252667106c414d2eb10520e0a92ac3eb24a94cc68d4932f82a60222996c01501894a962188429017a4994952532b87ae0e3488e852707554ca623c847725e14c9e23092eaa39b4c2c00191cc8fff1fcc3ff524f804a493a992cfb725d54c8e20d8827a5d6208c4138f971fba040c0018382a6432cb4975531f8e124c760c484d8a63716643fe524b8742492a98cc00322a14c5e87a83451d0d4c561f8815521e94c4e2cc820103e54c462cc81f2a4f7046493d8114a61f07740c7530ba6160e0a986c3db026e01d2985c82923f14c2615e869ca60f0abc11a5305896a12c433c86bf0cad4c0e0498fc8a6031b241a1871ca5ff0d3413c52fd8682046297dc3f1029e43d297cc09725ef085403b52f5903a1fd2979c47f08fa4bc2958c14f08f6022404683d1002a08ac958811a8f1f1e3c0a452f18a2e14a432b4ab781262ada977cfb707754bb6293818ea5d7106c24652e5806a02548d481cd25c94ba60a5814d039a4b9e15a92e581ee2af2971c0e1088d4b86073805e90330e0c40c8452a227074488951cd88c24a7c7cb91cca5bf03dc8db52dd8b323ef296dc46725b30fb43e952c1806a025496091aea5af028c0108173056a05341158086a5ab047c233814325a7131441888330f0e1fcc0818009073146a604491a901154b462098656a59f07fc7d452cd825a410a965c23104660ad2964c42724c946be01a8095235d4b1e04792c582a64b0e0aa82b4a583022404580f701ea46a61a291a89f3700d404a8f9aa57f103c86b52bd882a47e295dc0e725554ae609a92b781460462957d2af22a14ad632682f4a3b3454401783e908724762959c3d102324ac636582f4a55f1dbc87390cca55b49dc06352ab827a058a954c43f08254a9e293907aa54b064c2c285dca547039c0b152a183020082896c09b22594a7e0a1846702054a7601d803d056949e61ea9278a5370f0423f847d253345fc88e511987d6446289bc14d226d4a5e051927d1fc94a560cc919510e14a4e0ef84daa523139c51f435b86b61c12821c37320854a3e00b818ea51b166410381f71f333e64033528b89b6134c944c70f09cd43a68749150a50f03d415a52858c421772941c37d24694a062cb85b68ddb0f64376842f096d49fe2d18faca4fb12dc08c927b8682218a93cc52d23fd49de16680f8a4eb499c0315273840e21d2176c51f1f090bae17582ed1f4149c61ee821700f149be3758fa6a49319d4924526d887249a2821c41b208549ae05f8681018149a61f58537072d499e8208384a4cb169c931c5a50cad49863f98826a4bf10e41cc525da25e195c2d383d0a4870fcc30985a30a42490a92dc51f20f549663fe8830a4af0de41ea83d0a4ab16743fe5253a4764342928d00b0c15493e1c18041082a44b2926c1af008546d620d91b4a4970f5428f90d4a4330f5490c5249859e1aa2923c0a50825491600d818ca45b48b48b052438a2a48d2920c47308ea21b2857d0c721d242ba91fc1ff00c948f623e8656a4771dbc873922ea47313ac0cc853f0cd248de423883f0a1148d61ec85d921c71bb4372912f21c6195a919c33f10c548c691690d0a24f102c893522f83fe431a8ffc5a3042647fa916d0e9218d48ae8318040a45314b483d522787e643d2912c62104e9488e09e91d0a443076402c521f80160e6a90ec3d924371bac2ec52198a5a435290bc2151f9d449e3609126a42b422c12152138da21762908c77900d1483e225839ca41b14b488e520b8a660e6a391c3430d921c8a81ac51d2069482628488411005481e39a86f2a40b0ef41e485dca40706bc05e8192a403168c8ffc6170bb947f63c483baa3f7168c30985dca36b06e402191b5070547e622d848ca3ef430403151f58fde1f8a8f9c7ef073547c631091ef8a4217728f6c4c523d720d43fa51e987aa14a42f086792239479e33c86f2a3cb0f54310851f0bb9478e2f084ad223947860ee8058a3bf1c3c26851dd81b6037c0104fad87de3eb28edc6d70b7147663b691d78fde0e628eac3bd00e9474e0028382a3a3086c04351c7a38e07ca8e7c7d3239b208c24651cb807201628e4c21100e5471e3d88804a38b0f5c03a451582ea14528e1c0c3108d470601391bf88360e0a8dec173004146ee2308104a37310a432b519b8b7246361dc848ea2ff146c2978656a29721942f751259f2e11848928102a27f1f3c448513b9f2e1184083912580221f4a88cc53707351fde2f788650fed43de16f81f6a19b008c03150858aee09ea83dc3d322953ed601383829efb073c13c4b1d8b321f4a55cc20d218d2ade117808c8a2b14542a184f89133088458e489789ae077e364834305e907360e681df0569224e00581f2911b0f4c86a48898046466a443c3c71f6922161428ab69107190c449487d87c6463243bc3e307f121d61b8917e90e70fcc55c47078b561c1a438c68b210921be3458f7c8a831a2c2a0453f8d16)))) (q (q (ReplayFast.packedGroup 6 0x98401a8095295e4fb611793eca96f080c70f54ab9dfa03c41ff880921ce52ac04994b59c3e52ce01194b184060192a55c55304c252bc4e1861d162252ac78c54af8aa6189c3a9855313c228b42ad8559144e13bc51454ad87d651f23fbc3eb0fee51f2277c4ef0a9152ae34d8a2ca917039c0245379a6f2010a130c26104ae09b40d78efd03aa36cca458e1f1de221dc9bc9160a91701dc03983bd07b6022c0468f07005204f477888771012202c3c390630086000c099948b1ced52a60ff8e1e876f07f475643b5876a00441db94a505ca1e2ca53c7af03ed52961728129020d528e097902aa94307240b9818aa93f028407a80c4a93b049c081549b9f72019aa31c59d28c5526629585190cad157e34b886b0abe15740d784fb0325525e1f88088a92b0f9c1f28f10a7770f049dd5493857a0a32a48c6df0b2e4242a47c1990a8313ac2a050b587e608bc85a4fab804a2024403880b0fca1fbc8318fab070950862958519225d505ea0b9420a3f714841ee821723f51fee2cc820505ca0eec3fd87890f5e041c00793f6a91b0d4c12451ed805e10e48f68398a91711840918102a91304bc22d916aa90f3e5c7e0810503e24e1609e9384a90b08042cc83fb22da16daa41c025070552061d090d4a8ff4efc43745bf87b20f3c2df84b6a8fb00bc1cd547b841a0192a3cc35d02d551de28b8529225e12baa3ac02328e704b4957532382460ec499154718a42176aa37c48f23ef47dc416546d8156104aa21c0f1288526f607889bca8d74134031537588de13749ba540b825a502c033546987ae0e32a33d06d10ed51960a7811aa8c71bf42f6546185ca2c9a9dcd3b90a1d517e0ff9166a8bb0fac1cc545ba20a0642a2cc06b0431515e073816a8f931f24146545585ea0462a29c14d05e9514686d93eea89f0cec0ab829f06cd51362758fa0a897047c9f7544985a60d9aa23c0d921ad5116155829b01f1510e0249441a0c6202c1ff5397a72e0102a1fd309203a0a32a1ec39b26e60fe2a1dc13d1f1150e61318368a86f0314a1ac01b031d4cb69968058a8670f4c88e543186a605aaa07c4cd06921c82597c0570b0a0eaa592c21327ad2c86a078e04963f2c7c59c8b2505f22cba58fcb1f164e0c145904b1f85fe0c3c58f542f84163a8aa16c0d701a60082a15d417070950a60128040a84f009c032542585060a2406354238f122032a10c5030709507e30a93d6a4eb009c93a541d81ba0082a0dc5430c1550665eb8a81089a2f721fec3e507f9505e83a83f8a82b0f3c1e086150bb14c263309308a08b009c8225361879e0f1c5fec6930d22181a5fbc7e50f712fc6122804715d3422c9b040fd97462b1c07e8ae8950b2a145f88bfd08962fda5f8c44f089a2fc29a3c0c901820a0c9a354138072017aa08cb0317ca156c5f6540f8872382aa06c59707ce1f4a856c70f21594df69be83faa8173ee42465321a6422022a04c3e5280f4e04a02c45b07ca1ff2a01c46102464baa25cc00127e512ce25983c10971500608f820d00cd037e06f80d500b50bce36182f2a7ff009c9cf53fd9f6e124a958c14f256200640445091a12201a29fdc3e908724b529fcc3dd00e94fde2cc81f6a7eb00bc1cc53f388364fc61fb907507054fbe0138062a3ab475474353ed87e6022a9f5c7a310054fa68b883faa5f30f7497c53e787e63a1a9f2c1990aae07029f1c18b031a15d443553e18e421c6c14d863b0d51178e2c38a8c8bb7176c1e185e28a9717ec0d4854aa7bf11ec08b53dd8042424c0d282b48d831afc36083d0a7b70b6c07c53d986661c0a7f9c55510dd306600b819097cf08840fa4be386f20f4c1e8457d8afa30641c8476786e21d9a39bc737068e17fc7f94b05a0fa1c72179c10d05e52bfe5f18b051602155457f4be397ce156c2ac8be297cf2fac2ab8be6a07b0f941fa903d09854f5e2d185dea7ab1af438f53d388b6123a9e8c46f07de0f429e7d1190002018a9e6c3e707f13e3e3878f8ea79700bc9e4d119278f4dcc43b53c5842201e28c3c12d230d4f0e36884aea783165436885dea0ff0f2483f84d106921c729dfc16f033607ca941c5a325060f423e4c7a30f914bf697e8fe4a77b06f49dc8508a7770f3c2ee53b9907e1e829dbc3cf09614ed601d835ea76713748ef53b1885249929d7c13900f14eb621891b8a72b188410a851f27294eae0998fe4a753149c0eb911d0422064c05e8078a74f0bd408d53a5a72e29829d1d06f2743008c9cfc12d00c54e768319150a7370f8c9ccd151272f4de41fb539580f2447425685e2a3bf0fbc8ef53938a3e188488e84310852084c93150f79f5e439c2cc82070ffa019422c800521ee04629c8c127159b118424640ff9f5e439c2cc82070ffa019c03280ff15994e3e1dd8fb709154e36347858aa7171884931c5e30bba1afc9315389a3f2116c97752b187e24ac29c3c52722394e1610d808ca70704f43f0538190120fda9bfc5a70b4a10ac2128656a6fb1f4c403537b900e0fd29bcc77710214dde2cc802f07c621dc40488071016417c3f790630b6e3eae7d5839aa6eb1bac25751a78a5a469a9b9c7f310154dc62d18617045e0fcc85b92510bb94dbe8368062a6db45c4249536b87e2134a9b4c59926cf16dc8b68876a6cb491c8a35363a1024d8640783f8a6bf008c9aec87720da01929adc4610ff9) (q (ReplayFast.packedGroup 6 0x54c2a72c095011544ee094913aa923083ca4852d587d24b521d6c1fd07594136093904ca3db0fa48f6546387da518a98fd31f2aa952960128a60a7531184a5243b580260ed29cac20f20a147c61ee939489db0f5c9d44407842647c21bbc37709d90dd61ba840689ef13dcaa2432d865a5392a47c557291d524e3309492a3ab02448ea4ab787e62ada438c55710e1464e8c98384a1730fc485c53af87b64ebaaabc74920b955561eb911c8a2b16a428a50338d2a40ca806c6712019554e1e485de850309fc1408a558b3a07da529ca5314461cb452a55518f02529e2ce94a6aa9f09fc140820303ed4a1627d9284aa9b0d74122554b83fe4112aa4c38520ea4f32aa3c4850b69551636585acaa7f0824a9f55438cfe14c2817d02f0c0d55062938390a1df04d487743218dbe0c82a9fc27f04fa04ac1a98318aa7b00bca14553b87c651f2a9cc43907d21312a9bc2db0d5154d61fb906d27713e961d08fa4aa67009c91f5531804e4fcaa94c02707fe2024873905f0fca0194a948384aa5f50349bd5191a3220e62a96d31b101154ae20d91f8a36b00948da55298b663fdaa93c0af0041125e24b83d0aa4b00a4530552380162982a90c20d10e9448e1bd9122a5570474955527d87b604e4051847524fa4eaaa8fc02527e55476014924eaa37085c2f0551981264fb2a8bc3b107ed5456099916eaa2713eca42551187ae3f22a87c44d146927164e2844d1465453633986a4892b0de42128495229954361f383f90ef71dec404550b86e6116c1f487d2aa13182c30483490b56541e266871eaa0b0f5488e5503805e1812a80c7ef0c0953fe24683e527d148361ea920ca9fb20240058faf262553ee051811aa9f3102422054f788b64b62a7ac035012a4fb2307c4fb20f5182630783c90c1153ce1ee8078a6870b942ce9342a4bf028c089460587d2497a300c6010c0a0f42a78c65d0ab653be163869ca9db160c7e854eb8956139aa74c1d50319539e1a38720a9cb1ca43588704a9c70cfc30654e1a4923f440c7549d8ce22c22894cfc11f2e07d40f883b922514136230949d209a019a592c61716490b3e33a82cea9bf0cec1b342cf859e1aaaa6ed16d0b71536e445879ea9b30deca2348b5916a0082a6bc7351f4d419e16a874120cd53561a2805b00ba037c07b819f056952fe37d843509a13f0e1248fc300cd34263398b08875b118417294a522222f9a16bc2d70569098677e94bf04c20eb46d98d0922b2387aa69d46700cd530640488769a133bf468494c0a9a30fec8628244a98352fc967c3fb1012291687390e484c33c1c77e8d09148a0eb46d983f71012201c40890e71042434c1308e772772387c96792fb1de23c3c99cc45b26714ee60968066a59f291409e83ad244e36ca130c3ad1b660984756812300ce387ca51813d244d342613083b69a0b090c15f8244949304dc03c4a459dfa3c5c13086290c563bc49678e1f075a36cc01a80912916039c2a983e704c23ab46848d0503ba53042bb85810ad653441ff880710161fbc40d8a490a7a14ec9dc8455147a291421d87590a16287c41e834f06b21f2a9dcc7250cbe11241cc803127721d64a6a82c729a5535634e887910fe1f2c3d1834f0382277a9dcc9e3146e0b1c9dc81c0949329242248396a9a70b0c4ef54d1875a36cc01a80912916039c1ff880b1022206c869845308723c3c97d83f11cee022409e8163023a048c03a83db1e0d522e02d858500b14b3ea458faf21ce098475694d1000a4b3aa68c261247e3ab21d6c3ad1c3e3bf41308ead299f008c86d923ea993008ca5ac0652957439ca45c8092799521ea4580be875b09847568353075a0474a5a8ab59022434c89047c188c20b94a52800f290d0eb61308ead29920f6c03c81fb1dfa0d4c1ff880f1022422c86994ab0f82086c1108f131e2e0fcc30c8369156a15ac89083f302420eb473b8475029e053405181192566401ca66c3cd0c212ad655a895902420eb473b84752997053405192b2a99309847568f07296a531e40890d329870d4c0979120875b04841d64be78b3a2f9aa5ac3ff1df94de6017937910ed52ae1308ead26a307ec3df4f1985ca07da130cefd297e0fe41308e1f0126530c78c94ab26a2201c1d381390266186c7838e7722763c5a78cd4c326a2098470f94ab296a09944e68357074e189478c54c3a6a2098470f8efd298604cc09c8e771e0e11841ff8809100e2cb424786db1e32187478b83e722770b942ce913aa987098470f8097296a01d412883bd1d0d45c68b8848ea6a309849a88e1ea96b024c03943ada1de39da130cefd296a3bf41308d071a160eb4a61880921ce52cc6d992c1157a0fc407a8f0f1de2111ca62c4391465530e43b8ef0875b3bf4a558d071a160ffc40490e7298636cc866811d023e0eb473b862510721392a61d2c107e2139431283a2a98300d402e54aba956024ca558efd1c3e52d6a5a94bd297f0f8c77854bd87f252ee40494b9a1ce52caa5ac0951b6506ee3e887a3037552ae51294ab1f3636caa55cefd07fe202487394b529563c4c3128f1929720d5c50954b99dfa0ffc40490e7296a201c3f7880f10ca52ac789861b1e2e0f9c312825b13e63bc4017839b0bd628c4a5c833d07e21c82a5ac095012652d46d954b99e2e28c4a07808d043616742f854afa80a3c3aa55d4ab1b66) (ReplayFast.packedGroup 6 0xd5c1028b3483f30f8c1fb88070fde0dc440487fd0fca3ebc1cb83990016000401981f92ae60e1443786b9083e106427f91c2832b0dd470283e307ee201c3f78b7506e258847088597032a44041f88e0b0c0a563c0008def27e643bc704419587c60fdc40487e52c4238442cb881121a6201c3f7880f10ca417c0ee8c6518c200d41b8813d2c5e58740ca8ff10a660e6c1cb85ef0bda0004018843708720cccab98385281a107c22584ff0d6e1f7c061816911220d6c3e6562f83ba0a3c2cb962eac3b318c89b961cac43166401a83f301160774aea8f89100e20241b89621051e417c0ee962f843208148c08192ac43318caed961d9bde563c9628e0a86eb2dd4b0e83e30aa600fc1b883f91012203c40387ef2c42086cb08409f8a7a14ec2cb82431a0a091494085b927ca0d3c1ae85070d621e7c44587cb0ed61c1421d8419013e118c1ba55ff80fe1e743cd95feac2321948458faf20be1664989962b0ffa002c19696110be158b61a98bf0ac5716641008f9f2626090c682800b02de07041cd879f108a51fab14c4fb1f3d589e21c84c4ac4b1f2c3cf81c0ac4700041cd5621ac4658741f183f91012417c5ba81dd06e23e7c27d962122020fc4b0f88090b321ff422c82011f5e201c00d816d1f524fdc72682df2b1e046c6ff562187c60fe4404905f1f3e13ecb0f813d07c60fe4404905f040216642dc881121a63ebcb1051b781aa0ad2088c28503ba00d4aed80f72bb6044408691b6ac4700d45ba81dd1f1204f4b0e83e307f2204486988091f5e417c2cc82011f3e16e427d8219031a58860b693f7061240aab0ecb752c3a086c0ee83ff1012417c7d78f9f262613ec0b6961f84320632b0ecb7518ea31c42a9803f2c3a38bc9e6880f10cf422c1f388670659587601a83f31f12022c1ff8b7503ba00d4404881120be434c7cf84fb228204f4639828f2bb657bc6f94b7596ea3834b0c8e04ac37564440351f387c621dca0b8807000247cab0cc59910ee202482f95fcac2f1fbc88c40e581ea02840724b7596ea086c1ff9615901e422cb05c2010f7d4b865f2853709de2fa25bad60b06fe0e8c1ff803504022dd47c4813d25c12dd63148e5304422dd2b09c1432bdd584625e8398a5c32044869880f21160d4ca468169035e4b82b07c405238651fa88ac5030b32080488a80052325583689b90eeac17140c1ff96099012581e82f8f9eac0b165c8c94827883611840918826ac071184ae6560189c228eaaffd55d02ad445696e9115262557f61028fbcabf7572c6fe55f9867e08d2ae5c1fd2b951e7601a815300fe1e72afbc14f21de452c1ef82f50b563eb23cdc03500fe1e6c89b55f5851e4502af9c4e117b5571e2ce95c6abe3006c0c555ef824240aaaf6c2df02da4fdaaf5c20b2135432e1f8814f2196046aa6dc6d90b713e7e1008f9e865b165c432908b2102080411092810b7217c42f78243048a341419694db27c9579e23095e6904b05ac4128492abd308842f8510b84161b6488585b8abcf048c24655e5808e57327f7c01507b604dc7f7807b00e9576e89b85452bb5578e05183bf078200849d595e182e644da524c3db1491577e11981551f115776a8588232911576e89b807f1fe1523e230952ea29f503440351258396453a7fcc3f7224a201a053c0a70235219e100822110ce52141218d05291e3fe49f255d987b604dcaebc475096d57562a28ff0aba7371c87c8dd0aba3363410095cf8442572a888c1fd02420b945f391112b0113160a1846709894266a4486df2131573609087faab970d4c09082e5048a44a43db54fb814604cc06053eb826e11d408b533d88b64cf28a5c47b29f5219e11082010b2e0dc41f6914b0bde118c232885f10ce417c7d787a90b6e3ea468282430a0e13fc0b793eb03814c1698283d0ab9344547d455c7844217ba085c15702160082ae2c035012243d4a6a8e86ab870d7412455c185ca4fdaadfc12b02cd532e23a94caa57311d495c55bd86ae059aaddcf1d22a2371aadcc035212509de115808d067609daadbc283050e0642adac1d32b670a3c0c955b1805249341ca55af85ca3a42a72c03529c956b60308a0eab5753ec09d55a99f7201a2997c03b265d569e0a787998f323e22ad2c3c1079e177aad1c03d235116fe1ec85db0b7e1782820c06920820e0aaa8c027024a0b94aa88068ab430f9c1f28f66ab3f0f9c1f18dc2ab3b0f8c1f28dbcab3700d41d1805ca4bb0f6492e5599825a47e2aa9c3bd2aa5565e1f593f4ab2b0f8c7d5c02f1f55564e31183f1045e168c895527b814649eaac8c3e52b1f119c3e9425784da095c04552d988b6167496c558d8efa418c3bc87ef07d245842ab947cab171884a385589805e4462ac3c3e707c63cbaac2c46108b63a2aac1c3f1006a0254998558188ce050c0825517aa2e123aabfc289050a0462abec0db01aa02faabdc41b208955e61f8814f0112093c047523d88fe48f2abbc0272a67499ca995575829e43baab9c38320eb41d41ff557187ca4fcaab7c3c1079e17828bad3ff025a439c404917507ed532e8778135299555b6361867b1fda43bc379556b82e60632ab4c01f0315559e1f8808eaacb0ef41e485e0aac71a5407082b4aac30ef41e48406a71b1a4c9c6555f8592537aaaec0f51579463e095918eaab7542c4035559870a41d41fe554587ce))) (q (ReplayFast.packedGroup 6 0x63ab1fc37f203a291e048803523c127962a984fb0aca15ec2bb838113ca291c5258199058e197c34e95fba0460702ab1c35d02d1543e07b80b7015e01d41df93dca9270a0c143818ea03b02441d1901ca5df0f8c1f28eb6a3af0a2414180c4a227119cae648b7806a024402c83db00ee061403a813721ea205c06d88b71ef5337e01a837f2c6a190432786532126337c66b85310dee140c36f89a4a03b46c451583f30c51271e10d9114902f4c5c0ab90f48f7f4074a4941e58836206422980012a02205a0e8c0832bf6444c0e88ebb1db20f8c0ee8091006a016407384391fae3b4420d84531032205c00091d683a3020cafd87bf035e024401a83ff101e204484590d303a2039c02b91b1077a01d403b811d03f6058c911824283a307440f281af012200d402d948b138e161c52592ef077a01dc0fd948ca5df00d404888b921264c5c87a95632a1d1efe0419113006a024402c80e72bf60ffc40788112116434c97783bd00ea01dc08e81fb02c604f4043821b0f7d4bbe01a809100b2039c8ab855321ea04f4b1d84e1147605a44f185770ad616041ae8a37147228f4275865d29e221fc42085088f37024401a879b0266425403a5113abf6024401a837107e24bec98a932f1d0e4d4475d8ce31cce0f8c88980591fae03dc76882b5083611840918231091a3b8c2ce92eea6a357ec1f891b101224cbc98a803526a2444c2c288b9212558f61f383e31e8158ee1ed8075023a058a9a8c0350122016407383f11d0e086c87a813d008e0fe440788112116434c0b1811d26a201ca862c3f9218a090ab1bc37f0746455ab1ac09107e24c549978b74abf757ec314809106fe58861d18a2a82f305e40c18021077e01daafdc3f306fe0e8c8d8c091006a5714457909289530a0c14386410ca614c40c7440f81ea028406040cbaa7210e423294d48107020c7078e2d0196395c9e695fb081e5884254821b03ba154c7078e57279a201c3f7880f10ca20243f28faf07c60dc41f89635046a05cc2ce92550be2116437d84db086a0e6400580011f520e140fd91b0ac6b0fc410d87e5192e326c1b883470b3a4954ae385f108b214ec35b84db086a0e640008385070619a42019208ac6700041cc5621a79a20448698035027a01fc8f080e706a605a2207d5fb0106383c0658e57279a38b4207910107e212a6725880710421fbc1f184a8881f07749e6880710421fbc407886510121f941f18035081e3fc429995c6881f0f8c2078e4b07c6326421c8605098a00046fe8383226e028c20a828f01ee0312afdc0831c1e032c72b93cd101e219471683e306b739441a7c5372b8d032e0418e2d07c632641ad821b046208cc06581dd07ee201c3f788212bfe0d3c72584a98872181426280011bfa4fcc8778e42869f00d464c81dd1c1e0f8c1fb88090fca201c3f785530bca325c64d834f0b3e1684a6a843501ca12a415a54d5872e0e640008033070a0e0c43786690832470a254ce0f06fe0a3cae59634869f3ebcafd40cb81060d6c1198231043617947078e2d07c6325c64d8c99006a394443b880f100e422c3f7882129aa58841dc85a12c66392cb1b84a9035e2dd412380cb01ca0d3c1ae8435072e130c29c913f0e0512a664c84a8ac7307f4a46563786b206dc1235633806a38b411882331c1e21dc40387ef101e422c10d83e3193258cc0d78b75048e03941ae84351cb20e643f0800127e6390ab19cc99006a12a61bf9633095158d66fe95f7043255a2b19c03501ea58c61d1805eac4321dc40388091f5e0f8c1b896211c965014ac78e4321de37f2b10ce0f043657eeafd914b05be07f40fa54d5993200d41bf807f074653521adc3f30106383c71683e3006a3e24045813d06b658841dc840f1c9658be1fe8807104254e2b10c13d07c60dc42078e4b07fa201c410958f1bfa54e422d8e430223044495c440f827a053c6fe83f71022434caf7435b806a3e2409e80831c5a21dc403882106b60ee420795391c95103e01a8f891932054c0aa840f16eb07640e482b4881f38b443b83e31932103c254435b810638b443b8807006a3e241f18c9906e20d6c0ec81c9226e37f4ac792c51c950d6e0418e2d10ee00d47c483e3100e3264716803506e2103c5ba8e4b2a16563c7218dfd06b658325bacc99006a054c0aa84a986b60ad2207c8070fde20243f281731fe214cc1cd800106eb0e1427d961e86b70dfc1d190b286670d3c12341f9843a087c3e640838b32020a0cac17309525282041c19504362dd41ba8e0507c600d41b881f91c220fe4404880f100e21942f886fb0666020c157829d055249541ad84591c160fc426d90d706f6103c9ee40839c0a0f8c70883f91012086c40788650be2202c40d880706e2020a254c18f03f64602041c0350df6384470283e3046a4954155833f067211641ad8e0b229637bca478e0901060fc426d90f901ce022421a8e130c561154029872b1769020e01a91e10106136c26b90d7208e0dec3268651081e16b425480c086b753dcac78e0921de37ba199ce0507c60fe440890d31012417c01a813d00fe478407380d502c658bc199814f024237ba199c3451642111c0ab88b301464f720fcc19516ea07741ba8c630aa60fcc11882332bfe38141f183f710120dc43fe84590bca086c6328c6103f210d459084db0bfe1c3c709821906d2) (q (ReplayFast.packedGroup 6 0x307c3428035007e179496e8f9f2c56021427f821b191e3e2409e80ca810b179463b83e307f2202440890d3100e1fbc407908b1f5e417c60f868f0d0a1a4c01a803f06e2166410092dd1f3e58ac3e985b9192a13ec28384ff0436087c10e86b303ba162c7c48619027a053c6538c5f2ac611a407580f31f41020e041809f1c0e3b1c06f8ec90b2e0dc40858ec307da05e475987db08720f1c042883b2756397a0bcc3ed0b2e024401a8371010e3acc09e8439267a3f5c760410b81be0fc401a809119a258d402c92fb1cbe3a1c99793151fae3b042308123032a4c9442b40dfa7ce489c09e821b07e6024401a80df1d861f2406a814b1cbe042c8f08ec11d8a140c45b410b88ce0dc4091820513a2573206fc3f3262e024485b922727ce33443ce409f8106037c04f824102f20dc40858091180600d48f081c31fae086c0e8885d102e0ef41e283c7010a01d403b93ab023a3e440fd816d0f36165c0f98fc110a216e436f8f4722223a220e8c091006a47840e18fd725f64c5411a81a506c607941a988ab1f21042e0488e87048200d48f0808707e247541e2810b21260f8408e817906e20d4c4e381d1067605343cd822116dd271e0488e87077a01dc0fd8241006a478404381dd22ae0fc48ea83c50216424c1f0811d02f20dc4315858103a20cec1a4814d1fae3e44270816d0ebe1b443cd85972b9216e23cdce911eaa0e7623387fa848309040bc862901220dfc3cd87db077a0f1c04280772b364eac1ce47db98064c5c3ed88168f37024401a91d51d0e021c1e2810b138d0e763cd81850739042e15782a902e6042a4e3c0911d0e0ef401a83c5212601dc04386292c6e07640c29137073a1e6e7ad8f5122223a321cec503148509061f88e8701224c540bc837f046a067cacd41e586c60d4c3e289cc82f30e740bc8091006a1f2407a91e082f30e740488fd727ce086c0f283f3262e42dc91380350f361f24aff80db035e05e4a4f957d082a04741058353138e140c1c08bf70481271e7a88f49239a3a321cec37101223f5c97d93e707e64c5c85b92270f3a32d469b84612bc9079688a8d448223583409a92de813f020c06f81111c7638941f581e503ba165c63c8c7d007e08041108adb09f6587c0b68fa90f563f047d788510f6e217cae3809f0be107967128e3b06fe38dc1d186290a064b82088c08318f6037c1b88e25073a07740f28e3507d210e4088821b046608c4aff8599040220ec6fa90ef1c66106c22d950b238e1f8c8e941119c6a00d47c4813d07e6022c2cc933d1c6620ec0888df49077119c92c84c483cb020c06f839d18f607940ee803500be42cc07a82dda5963e24aea92c283cb037c0418201073a07741bf82dd046607940a795f7229643bc719821910c61b7c49141e58466086c06f808304022c3c10c835303263cf40f2455d9f6e4c9a16ec0df01060e740ee83f318f600d47c4808b2baa054c0aa8053056a0a3cafa85650af615dc16e86090e1e0da21cece2506fe38dc1d1839d1c6a166410092dd209e21440009500873b00d44e38f8918f6054c0aa8b7500be03dc15a8ff10a66140c2cc820125ba413c428885500021fbc7ee883b073a0e04224855c83cb37d410c8fe928c1037e0418e391e46024401a837f148e039c8118f5d07d6473c7a9843901be07947a551cf9eba02441b892fb1d1e3f5c7a5841b08c2048c2ce91cea04702446a4902283a3035488740dfa61a444474740838106037c0e851b188c25032811c3f327ce489c85b93172b8a015caff501d889a262a66fc4330189205e0488035262e205c11a8133054a578c03a4c0385564c1a587c4fb15b716647cf919310a200147e09312948f016c8f083a293cb0cec1b147c981220fcc9f39227216e1e6c40b40df948e279466f91b1012200d480e80df05560abc06a964281bf4bbc80e81dd012200d406f821b07ea202482f8faf032a4c5c1de83c500ea01dc7c881fb2045065604880352a1e08d42cc819483870a7456d40df888e4bbc80e80df03ba154c0738091006a00fc8ea8e87010e04741de83c5078e0f2409e8077212607ec2cc8fd7026602dc05680b91f2213841fa8157082605fc0b98175101220441a083490aa2417c86985b70b72059428386d10d9e195c3418581161e2e2c60182bf03321f240e1501d81220fcc9f39227216e4c5c06a901ca36327945238cdf07e23a1c10d8091265e4c5401a81dd25564d44a878235054a52848d881fb09f616640ca919310a200147e09310a6a30fc474390f501224c5401a837f216e3f5c3ce8cd70caa1904849841b0866260a955c1dd22ae15dca4991b187e23a1c87a8091265e4c5401a96410f39408e0b6931099bf0dfc1d18cdf01bf455c048803501be0ef41e2807500ee02b47bd40dfa2ae0724048931721ea3a1c06f901d8f36055a66fd15701223f5c66f4a47812200d41bf805b148e0e8a51cc3fd0872201c41084c493cb024401a837f203a4d44b1f83ff2c8a204486980e70122279498b83bd00ea0474a1849e59022434c0738091006a27941de83c500ea4aac04380f7015a4f724f2c0e7012243d474391b10436015c09e8553007e202440788110fca422c86992ab2ac658ec03989e509c258040fd8a3713c615ac2c08d050a0e28e451e93e520461a72b22c2ab055e03549139643846a021ab20d50f034a) (ReplayFast.packedGroup 6 0x434c40387ef101e422c3f28faf2c5608740e082c529aa05ac0b484bf024211b23e4c3db027212da222c3f307b612dc0b3813d011a11147c440df81be37a439ed3cd0e5f203c36ad08b0d770d4c1bac221063707f412240df9b8221dc06f88771022434c407908b07e63f5c6eb835303fa528c9c2824483df053c9d540fd823a4ada06fc8070fde203c41b908b10121f946e083e307e617946288c4d06fe037c2ca859f0b4203f40008399073614cc18d838108020d4c0fe9639048a066410d81ef0c16184437d81df06ea378c29f8619108e37ac06186d50e5d0dd62a98559074e18bc39e8ba48637203c84588090fb217941ba835303fa58e4122819903de0654331866b063503f640387ef101e422c40487e507c60e141c1866901fa00c401986bb072e0dd40ca46bb90121f941c283830cd2203c8458c51189a10040618803108214241a981fd2c7209140db81f881fb20243f28385070619a440387ef101e422c1f18c51189a0e641cd8401100621041ba850881bf20247d78dc107c617941b887fd08b203f406f821b00fe1aec00281f303f64eac9d78d9308c2375a35dc80907c6201c3f78faf0d760e6c00586ff83fa07ca07ec80906e237041f187fd08b2201c3f783f306fe0064014807b073210d49d58d932b2211846ef8dd709b60f6c09c83a503be41f407e46bb9012203c84587e51f5e0e141c1866903fa58e49df86b78aae065206fc80906e20f8c3fe84591f5e3e2406f800503fa07dc16f82e51b2617c609992b686eb155cb1c40df90120dc41f187fd100e1fbc407908b0fca3ebc2f28c4f18a231341c283830cd2100c1a981fd2c7209140d7821f01be08746f181950736002c01881f705ca364caed82b72c49065627592370a7d037e40387ef10123ebc27e81b70aae0e6c005803103ee07e435c80c2810b020c0428c2902f231da042c083032a35cc0128c6518c2037c04283e107e20fcca0b8e051c1638441fe95590b2e55cc40788071016203428384ff26f221943f7906328fa4fd4a9e819906ea100406780ef0be206f43cf87cb0ed60cbc36984650d75021604181951ae600946328c6101be02641b880851c220f9c2cb83f9282e2024407880710161f9443287ef20c6520c1c2841509f613fc35b8029007a50a40218e0501ce06bca3e8375286e17c4147821b2c3a440235bc3e707f2203c4328c6518c2022c10d85ef0be238141bac02507ce0fe440487e5070a520c334880b20c6201c3f7937927ea54f429e8401019e03bc0de879f0f961bfc3b540858106026485b81951ae6009463180df0b321adc00b803b1c0a0f8c1ba941722023834119912507f2009404288088d6f42dc0448e0506eb179401283e3282e0f8c012837126f221dc40488070fca1fbcb0e838528fa0adc94a4241a9e20746424887e832b065406f837503a2009412083e7279a2024407880b0fca422c432906329060e1433484ff0d69090610d8ca3193e16641008adb048238ba0e8c0df06ea0654041809903a221dc9e68e2e83a30094404880b0fca418c1c284fb0d6e005c01481d08d6f009440487e5070a13fca4186691016418c40788652116022c1f086b70d6b165c3f294831f5e417c1b8820104420a0498981f52b8e1ff42dc8d05048a4efc00586b5064e1a2c2019429018603a43e646b782f238ba1bac19501be020c1ba409f813e219a1bacd83279a201c3f7880f10120f9c04f8d76848313fc283802506e221dc1f193791012201c82f87e50ffa1fbc2dc948308061acca3e81e58186211c43841958106037c0f2821b032a0ffc01288091016418c7d79523262506562f28d77032a0f8ca7e83f883cb020c04c83f301be022c00b80290bca065401285990402464c27d944103a3010c0e1c1af2c3d06561b88c27184635dc1f183f90b32080440488070fa6417c7d787ef25ba3e7c2dc83990736141c27f86b32c1d037e0418d81004a0dc406f8e5707ce4f34404880f100e1f944328383070a19a472b8e0f192e326c2ce82212b8e1f4c2f884eb08061adc3b5883d0a1214dc7164179804a4e6a06fc0831b02026406f410b86c60b4c4de40df87e6383c06f823304320d4c0fe89f113d60d8c1b482d10c3227640dc8e5081bf009404580171c5a21dc9bc8809035e02163f283748107020c0428c7f02f2024466a8d4b0c8e18e401a837f07e64f9c10d91151a8e07748f08fd71a7610cc20d80df0c322ff49c683cd078601d403b817f1f21037e69d8cd51a96190c31c82ad054235541b586ef06ba1b5c5dd40858106021406f8ce50216339c2cb82b1055a08d404882ad056600d47438087077a0fc403b8cdd02ae07ec84c930d19b1042e67282050b324f9c10d9227199a0f8c048810b029e4c3466e909919b1042e1028cab02420b94894937a81bf037c085817985620ab41598235012200d48ea8e87010e0fc4099815682174f9c10d80472c2a0fe206fc09106e234ac1f180df1ade4f344038d6f18421a443478685055a0a84349869506c60d4c50a8a1d143e288c5098a1b0c5215dc2c2862b0bce14ec50c89df0e4a1f4c32e94f1080a1adc3b5887881bf4f9c10d81fd2c59032e37b875c810b020c01f8c9d18ce31dc1f183f91012203c40387ef010a329404fd05f06e2088496e9610810b31dc1f183f910121f9440388210fde203c8458faf20be))))) (q (q (q (ReplayFast.packedGroup 6 0x27c71d82dd07d6389216ec085010635e4012809905ba1fb43bb91511c490b766bc802506fe0e0c71291d922a238d43b683f1265e0b7221ec33d0e41027e04f8085008e381a04fc0851c0e020c6bc80251c72026450c8085013e020c6bc80251c720dc47df83850a0e13fc56d876f0eda1fbc7128e350bca381c63c8c7d1c724fd4a3e843d1f5e1664100931b28fe11948e14adb810a020c6bc8adb237e38ca56dc085010635e40128383082a0e1427d809f01320dc456d802f1c492b6e71a90b718fe31ec71c80410086039c0d79437051e58348898df4813f020c04c80851c0e35e40128e39013e28663f587ed0f5e1ddc53083f3001600a4045821b2625027e1f9808301324cbc0428d79004a31fc63d8e3906fe3efc1c18e3701e2027c3b682dd8fde35e40788e25074a4fd44e1844903df03e416d8a2c813f00941c284fb07e64cbc0208049005206bcafa82dc810b020c042809f03de28641f383e31d79286604f8a1903de307c56d837107f22024403880b18822cb43f2906329061054622859718a6028c0998709249e50941478029005e503422c93ab0232053417a86432bc601e40fd8eb521323ada629c59718a646c4a448e6298a73b34ac78e60988b3b4ca448eda9883286404f81ef15b6307c1b88809100e1f94a4184151882165c82f86b508b25032620c8090fca520c20a880706e23b6c93e8e690b32563a60fcc1f15b600941fc880910163ebc3f29063237e298400595151cc230c610295c0983f2b6c1fb846f10121f94a41841520be05e475e85970d692b6e1b88da507ce165c56d8da107fa20244038faf0fca563c6c38c1f29ee367a60fd3af24fa4ae40fd841505be0e0c0028a5495b70f9c60f8d9f2702165c237905f1f5e1f9435a93af027210540fd916f0706361c0028ada983f0f9c1b883f5100e46c4a8a8d8694bb0094a0b41ef813e28640f78a5d183d30b6a8087e2983f4bbc2f283f7185a4bbc012941706e220244038c1f0fca3adca418599082a563c93e8e5c985b4bbc1fa92ef004a505c1b88809183e3adc75a8c2188b64c6a60fc02510121f941c2880b20c6201c3f7802f28fa54f40218c1d90e20664077919497ef166410294da8f8304a43e04a5d83de286404f837f074a29745fb83b107c63ad499a811d024645bc72e4bf7804a05e49f98eb494bb2fdc1f180f1027245bc72e812105ca29745558c03a88a3fa25fbc17901e208141fb8809101604e47d7906322de50a472e800b2b8107be04f81ef14312eee0978ac4974b4ff43f441ef9b360f8c1fb8d9b07c630b461883f30bca0dfc1b88809100e1f9498d87ef074a07bc6d08605087211940008397282e0e1427594d483df11645d28d9f08c207ba5d2c3db027245bc6c382e50242236c55583d1161f1b2c17b41ef83de361a50cc09f1b46009450c8ee307ce4fcc1fb8ed11012202c7d787e520c6520c5308415001649f49d78e6703f62b6e1728a54948f050c23384c69433027c6d185e51d760f8c50c83f6948705f40104a238242286e1729580943300bc1f180251012201c40595950fca1fbc8319483070a51f491c8042942b028c0ab49d98fca46fa433c3e327e5091e2378246900700948a846b5a75e1f240fd908e848f1374258409f813e219c12388030d692746105948c8d6b0ffc01285990402464c27f85071012203c405908b10ca418c4e883e70d69274601285990402464c40487e52906141c27f880f2116202c831905f116e03c48df8a61083201246af8d63005606d4b0586d3138f030c0fc480390060ffa4dec17509f1200e433809f10121f94a41841506e2011c82f8599116e1ff43688802916f16648674867813e091c43388b7279a0ff41fb8f6d1ee60ec499a811d024645bc75048b79012203c3f2908b0d7646fc7b64867813e0ffc40487e52906105440890d3101e422c35d80f106a649f40b581211d410c6e11095ca858b07ec9d74247813e0ffc1a9880f21160094162821b063507ae0f5824686671f340fc8332902f0b940908aa88d0b06c40ca42e7824205aa162c81121a6202c83180f114c205a410ec0292875027e04f8c5318760f8c1fc8809165a417c10e87db188d087661d83e307f2201c3f7880f211620247d7905f183a1a141b888170bca0b14105960b000a000410e859925ba3e7c9fb839907361f4c437850709fe0b9c420c40523851116237935881bf0b7c18f409f81be11141ff959f102e201c3f7880f013e202240fc20b0dbe0cb62cb85b8813f0dc42cc87fd013e5014230832d1bc254546ca409fa0be4b746ec8c451882027a40bd59f10121f947d78201102e10541c180051f524fdc16f82e52572365240bc5991012417c10085b90da20dc43fe880388b21f22222c3ff01be011c162800508891f6e10586df0f9704bc8cd446d87721f9459683810b62122a222c8091f5e417c1b8859904024b7498993f70b721ff410d82df08b2111417286df0be2363a222c2011012417c2cc85b90da20b7c7cf84fb1022434c407908b07e60d4cb1c82e506121b640d7844508da30ac6cb8d91085e109c38385150cad11b686493ea858b20243f2838509fe0e0c3348415282e203c845905f0bca0dc42cc82010ffa16e422c84030da21acc24287c9188a3104b1c8637103e1e946dd835310120dc42cc87fd20be08042dc86b31022) (q (ReplayFast.packedGroup 6 0x5752a3dc12528c151ae01380650efa418c3c087af04364c4400594a4a8c30b949fb800f0201517e3a4924886471b641ab8322a883285c3958a3c819718e432186910195413e2cb904e84f7075c312827aa877119c09287faa853565443b53fd8db20cb26b1cd6310ca4efe40793cc9987330c66282b4a73b21ac0c753858c9a1bba9bdc6910c114d6622d848aa29f453c9e65351a1de3a42992c3b909154c1eabd8f4ca5df2024970d05f06594b7636c8ff6a5871a3c3488762a56f002c94652ab87c654c294fd23d02354a5e20a93f0a52b218c0ef8760a4f755ec6e352598262524291cc5250cf6064a91bc22d0e221822908c2e5024a44a490851d3823e050c69251cf8dae123a8e6c027095e12d420a811d20814646344868b0bd9444e09a8475252d21d60179190838704d4aeb40838386080c04141c3838621d48898ec6a0db41b486648758106081c43a5101a5de41ca43ac08322ce020c10388750386020c01380650efa418c8a88eb290eb070c6ce8cd519a2020c0138061040e0194822876710ea1e0420d84fb1d8a1ebc76081dd2c3e08640b6817303264fdc14782e5220146560b69550a2170054a8e41c3a216020c0e1919503fe373401390c70efa418c8a88f22a38f04ac81551958106070c106806101320dfc1d2821913d9070e04181c3041a1d9c04181c3041a41140418027038651ec3c087af2116140c27d820d232a442c030841b238e0774b0f816d1f524fdc7a682df257256ba8e3cf5b0442582a0e1c083004e54cc041910b232a3d740ff84fb004e0184032878121161ebc1108fa9048605b40e151c3a1de39ea8cad1950106009ca3d877f05c61e04845803506a6582c10d8f89233704f4adf51958106009c0ff80650efa3f741c284fb0106009c88581ff00ca1dfc17187812116352c6a4803500c246541a982450432086cb0f81931f1205cc147813d226e57bc7475195835e5232449c21b1125455e1729128a26b11ecad3512d87ca41ca88ad0db28f5444e8b38082a217517c0414fbd8b2e3ef2880d60d1cbd28560508a14a1d70cdc43150cf827a021a847c3e92b1d408e08f946b1fbd405e1be81750041166e2cd84650fa53f7e08f929e9db7086c6b1c3e71ac539a616482b49b4b03fc4044da187ca3dca6cbc2e517cd180e2ff86030b15358e2cb85ee9abf0a3c0644ce78c9a435c26d4cd3a3620f9c9bd4ccfaa5a0ff2655c3fd26e618123ebd55b07f91eb629b89a888db1b7c875441f88360dc41fe880908da501216ec7e11b09058640583fc813f0ce41b24085867208d2041c083010a027c0b082dd083e3b0c01291d91d65107e0b082dd083e3b04a8a8c411cbd107e0b08ec7199e334c16e802507b611bca8a81391cbe0484172841f14c21dbc3f28383082a12c43eb84dd06ae3b2a20fc2e502424ebc0fd802500160024015802d27ee1eac3d68fdd0f120e0c1c28101020e105420f841909fe050423587d718cb030c1a887cc8ee70e147ef85ba884f05b48584161884e0b74655816119ce0d4c01280f123b2326c78e416199ce0d4c012813902c21dbc3b987870fca0b8c1c1841524fa31948ec8e7a82c303c46738353004a01040b0802f1cf643bc93e813d082a05a4318838299cf0d4c0788ce71e8e106c0978d058dbe2092673c0f106a60094672876f0ee61f941718383082a49f41738e8a99cb454478f4c7d828631f20b0c12102c132ae6558f5299bb04f48774cab804a47647914ca38242286c89a961298cb050c0908c65253d326ea44812f202d05860a1804102c200243ca8787253d3196896816090ab19f42194427884e0b74632951510aa3a248df87eb0fd242047db87da90ab54540128855082a0e0c3f6877722a239ea42ac46f2a2a1f2436888b710aa4e7473d4c7d82420582632c2dd18ca009463e87e90fda3edc3bb94032b7531f60128353024246fcadd8c790ee5319616e8353024231943f48c7985c64482632c0fb05ba00941c1841505ca1f5a629c59707d61f4a622c59707d61ff2213c2dd084e5454747442786fe109c7a58c4182462b6e2309334884f03ec6a58d4907b64ebc09c81fb06a6048417287d7084e10bc56d95cf1eb92b6e8a393d1074a236a3ebc13908de0f6c25887c909ba3fb41b48aa885bb0dc46e68d9d05ba373c3eb8dc907da2b6c6e3845b0836311256dcd9d05ba373c3eb837f07b63f5c09c95d1269a2b6a60fc75906d11f5e16e8dcf2a2a574216ec37f06e20fcc16e800500061f5c6e48c1f1b8e116c20d8c41188b166436f938e983f372410083db15b63634172961327ee3ebc3ca4adb9b9243bca65814b088e36e41d2843912dd1f5ea8a8d8d0fae371c2308c1f104628667cb93a88faf08042cc8adb0fae3f0478c42dd85ba0ec450c8dc918830fa46dc4a1994321fac3f487dd1f6e307c56d8dc6983f4bac0918c1e85bb31046e483f306e21664100904f1b960b743f187d32b1e116422d8d8d1b8e4c3409b83db21de4ae493d807f029a0bd425a870709c90b761b88383082a106c16e8dc698830dc42cc8a190fd61f8c3ee87d315b6371c2308c1e95b72b6c60fd5151b192b6e1a983db0402166409082e522160c7c09c8dd10da2111250cc5990706105420d8dc72a2a0f6c2378139143236341a981210962442c26e8dd0943349f442c42dda4fa444c6c6409f810a) (ReplayFast.packedGroup 6 0x3dc07a80352aba0254a7a91a92b064f741f083bd1f9238bc72684c51bfd05967cd837f074646bc07b80f501ce00d40ea8f9b04960dc404a841f1fae4d547e4811d026602dc1de9095210a43d48d4834d027a1be40b28d3b1972118499187fa82cb0f9c1fa881121a6059237ccd4b198235740b283e722761e4a20fd1af01ee03d401a81d5049655741b8809529ea56bca878695055a0ac43488c9d18fe0f9c1fa8809100e4c6c22c841f07e244f426892ad2362321c26e8ca7040a1e6a20fc37118fe0fd4404931b08b20ac41568c8f2b52107c0518c8721de04d437c55af993231ec8e1949307ce07ec27d83f52b3745b4940550fa35e03dcaae92c12b060f849ee950f1c4a38d42628df4aa1f0dc4aae824b2a1e46bc07381d52b360dc4aae80350496543c8d780f503aa02546fc820502421e6c17283f51c9e201c312912916ba086c0ab8086ab37165c1b883fd1012201c40587e50fde563c40d8df3087218141cb8455000214cc34b838509f6162c102879b0c4a3802a87ce2d1c9620ec6fe53dda5820f148d780f701ea00d496bc09525ad20ce11593dc898b10e40a184c508ce048441888330f0e1fcca878102aafb0814a305085842242140c9532f87e24cba956cc5f18ba0ad2125c37f255a092c0fd809503c61884acd8274849755f4a72809506fe56bc93983a3049556bea72837f03c65652ad4c37118ee3294647883b18bd4cf62ce8439267920ee2ce84391075569e16a8a8496bf0f9c1f28e4c96bb00d404a822b010e0cec13c4aef96ba2bbc2ac8b5eaae71294062449f893e1782aaec2032ae54b9eaae92e6aae7569cab9822b04523e6c2cd837f012a0e8c0f1955d157a03dcad48d491a960ad2ad4d5a70b3653d4b1e9072ab4f55ccacdc37f2b3516fe01390e70fca018c1c28383023a16faacdc1d52b2b084c8e191af045608a404a92732aba03dc2908621271a0ad2ab9cf9b06fe55ccaca81fb012a00d40438f9b06fe09d413891af07460b4c31294deab2b56548d780e7012a00d404583f1077a0f842cd802720e63c8c7a9843925aa206474784152af6444c7a55595806a0254045957d87920ef47cd837f080e0e8aab9c1e307451be60a586f8aab73d646b58f6f226e0ff474f8809023e1e1cac0555181ea016a125c24b13d954ce55d8ad10e522b4a581cbed17d2156458155318aa62bfc1b6c36d031904060808105001e0ee40fb552d86ae0c7a927c0fb275204ec04d8009249d54a610d82df03e1548e0e981c7056954760968dd68b7f13ec20a85beaa1f002430252098b42482250dce7b1e3e3e2c50d54f187620ecc42954d5881e031c14482b4a60f009c09895a925bb1b6c9e9522387b24ae4877834105ea218c2d385d8a3a30f3c25b519f89f6467a8e6c6db092532de08f8ab0961b41d41c2487b8c8e10ca2cdc3210b360dfc956479ba7fa45b49e6459b8642078c01382072a5253d404a8035235e03dc09580690f021df43bf90810f5e3f747db838509f6524c2cd930727fa488c3cd938d2582560c1e2887b014600840b68173262244dc8e8487b9d125224745479b8c4a49647a7459b8642078c01382072a5200d409580690efa3f741c284fb29260e0c20a84ff0a0e206c3bc87810f5e42048d780f701ce0254aae94f506e253548e6938d2582560c1f083bd088e444c3cd828127fa314c2019223196e3a2c21c859b08aa030c586887b29e1488e01380690ef23e5c3c087af2422488ca3051cd864254a40138207025601a43be8fdd070610540f1838509f6524ca6a878121021de4a7a8625239a4b747b051cd864246bc07b83710b2e4ff462985b91aaa116436892c12b060ef427291cca9ab46bc07b83711a2e4b04ac183e1077a3c7c889943b1cf551ee92486a90ce2063a632d46105ca11ac09f8c65063151ae19e860ca5cb560c1f8829f05364b928c9c4fb23254ab60ea9273812a566a8e1c283050e062a89ec3f1029e022225fc03b067612fa89cc4fb2c09442e08c80ab0cad39a60e78274897f4e3425f4ce59f4e1aa433984b68ecf524c00b803b22791c4e08e916e897f063c1a5c2831cd10c861909529069649cc6e5434ba4e654a41908207004e01943be906322a23c82190c4bf2a520d2c6dc82070b320c846e4802706e204ac0348779211e542c6c690ef1b8d0d2e09e84bf2a52081c1908dc9004e04ac03487810ef21df43bf87af1f2e3f747db947b070652246c684151b8e028c191c13502964ab40604321840e54a425f8c3d187e009c1f881d719ca470c046808f007a00ec885876700ca0a2c27d8781072a1f74131812b064644e46e887130696574c16f8320a38712fca948207004e04f40a78d8d023e01a43c0877922ef1ebc7cb9460a217005c013818f09f6414c1c24ce5aa5212fc103910b0436166401380650f021ebc0fa82df22963392885c21b004e053c672d2111b1912fea94820729aa12fc01380652a1e51ac3be90630efe3edc7ee87791f2e45447928f1f1f12442c08e94891436470a25fc2072a52543ca6a8371004e01943bc85970bca21743e9877f05c61df48318ce525b653dc3f791c32b2e12fc8bb51c3a3863c72672c02719c95356103950f004e01943be906307e25354103946aaa1f04f401380652a031dfc1719177825645daa7ed01900c5450e1f89142a9ab54940475491807a))) (q (ReplayFast.packedGroup 6 0x3f407b8011012a53d408495111c5e081c1ff880906ee439c8288e84821303dc00893dc81fb03dc00894f51e4903de00881d5235e0254a7a80f701fa544408484231cad042607e8035267a03dc00881d5235e53d41bb92e508463dcc9fd8ea081fb03dc00881d502ca53d4686878b1e2d03de0088035012a53d407b83e301fa4cf4a88810906ee4b946ff8a391c99042607e8035267a4b9410380fd01ee0f8c1b9801129ea0ddc1fc90711012201c00080ff0fde181474e40fd81ee0f8c1b9801102ca0254a7a8d0d01fa12a471040fd802253d40b29381040e439c07f806708aa39e207bc03501ee4cf4972801129ea0254a888e3b1eaa10e496a83771d2103de008816529ea3bfa008c01103aa46bc04a80fd2a22108c0848d2b18ee345c10383e7279a52d44048005000e439c7d7931b01fe2954033845901ee32ca084d1af03aa03f40088423012a544401a8fa50212352c6b58c9d0406191a084c3eb002203f404a9511006a3e9408481cd298a3254647853707ea0fc440794e510ca3b6a0e6c095006a004407e8fa52a2204249e6880921ce417c0e682070c8d073610393b92502183c6ac4109855a0acc34986951a8e31fc29b82070212086c045808707e2350c0ab8bf9212a1382084c59707d617bc42f88611f5e1fcc90f931081fb00440ea8165012a03f4685821324e6565491240fd802205942ce8ced07d60dcc01a809519e603f46378fc907b633ec1fa8809100e50148d88cff227a32ba07ec3eb06e6081c9e694b5101200148738faf01fe311452a8067195e116407bc2df01f9004604a81cd2a2203dc0ea91af002204242118e2c8213004404a81cd2a2200d499e84e907ce03dc0ea91af01ea0ddc972822b0df2021c0ab8beb0676084c1384011812a0734a888035267a13a407b8597064a4f3440488070f0e0ddc9728df31c52050cac8846700220b94084432589d216bc04a81cd2a2200d499e8fa507ce03dc0ea91af29ea0dcc07a837725ca08ac125808702ae0aa41928b5d06820d2419d854f0c4e1c9437c85370f3637e46468c892b9a0b942358b6d174e2bdc5cb8baf0e0a088c21d82bf227d1be601a933d25ca0ddc04a95111f4a4ba472441cd82ca075407b87fb012a1be496081cd1c291fee8e1821118d51be607b8035012a4b0411583bd078a021c7e49085237a3592274c0f7012a13a4a888e25012a00d42748fa501ee4cf4a888e3706ee4b9437c8e3489d303dc0b2809519de385c254d2c1039b0ef47e440f781ee00d499e8095039a07548d793cd1012439c97280f506ee08ac0438157067609c40fd90e481ef03dc0e681d5095249cc0b28ceb1de2558496044a9a79a0f2640490e703c7081c87240f7879200d40f1933d012a3e940e681d5235e4b9407a80f706ee08ac043815705520cec13881fb0426191caad82e51d3d0f260f18035267a02540e681d5235e4f3440490e720be4b9407a83770456021c0ab833b04e207ec03392810c1e56b20f1c1d51f3602540f194932b7212a42bb88b883c7078c27481d502ca4b049729273077a0f242038f0e8f174b04ab0927289d307348d780e703aa059401a809507fa204486992c124e608ac1de83c9010e101c09e826125fe05a20f1c37303c607341f38165279a202487392e5040e03fc0338e7308ab047405190f683c7073410383fd100e1fbc302800103c50d460008604839b07548d781cd06a211542118f2288ab0d440e68035267a11549728f1e88ab0d440e6820700c212ec1f683771cf6286ca1d82e50f16004ca534351839a059477441cd839a115401a933d03aa46bc1a892e508463d4a1a8c1cd08aa13a429b8035267a02547d283eb06e607548d794f50b5e4b9407a83771a8234f41258e8b023e08ac043815705520c945ae834106920cec2a786270e4a1fec172846b16da2e9c5cb8baf0e0a088c21d8351227d08ae0ea8095045513a601a933d012a3e949728f5088ab073422a44a9a386084c254445582ca33bc9728ef888474834109852d0176064a1bbd1af01ee03d401a933d06f24b5a0e6c203087246bc07390cf24da1fd440e84550d0e114c32f87f11f5e14dc25d81cd0496025401a8fa506e607540b294f50b3a0a0492a845b08c6119421188150ed613a40b883770a92156c58550cf839a00d404a8fa508724b547468035267a02547d28379235e4b0405180f501ee425441990cf235107360b2843925aa39bc67781d5006a02540e6808b010e0f140a692e7237b028c8de41cd82ca33bc0e654c598ee025401a8fa50f3632529eec16529ea3bca9aac13323894cf61bc9092876b11841da95cca64744ec40346f99bea050c37c52e9812a00d47d284c51bf508ae114822b25cd47ae27094c4a3530fac1b9933d1e9142561de842d222542160b28df11c2e00d404a81cd0116021c1f8813d1c36119cb174d65812a4ba25fcc43917f1078e1f59070839b00d404a822904564b9c0f181cd074655425f5c79b1c952d3e34d8bea8df3119c37c479b82c249b220fc59d0f021de43d787ef083d1be621c953923d649a220fc41f03e505863f981608c8f0f9c83880012791107e005911887c310e45fd424b81b2111a0b2c035012a53d41bf955d0496059420f83e10c72190c3238ca51ade3f5c10886f70866359420d86df040a2d3a20fcca1212a3f221f0c165235e) (q (ReplayFast.packedGroup 6 0x11547eb804507d60dcc18e87ab27960594782428181d2024ca88855301d20114140831c8f573c1c3d583f70b3a5454a5788088503024c7eb845507d64d0409987ab279a201c3f7953b0a76165c1f593cd101e21948c8880902ca3ebc82f83731ce2081492a846905011eae73b8f0708bb4c8c1fb431d81d2024c22a8fd7008a0fac1b98ef71dfa580c9a081331cdd03a61f580e914360c74008845d07aa1eac3f9c52d071d1eae1ea851f223a10a421886210aa6084c0eb84070fe61e269c6926488bb0c7407480450f1207d49e68809100e2cb482f87ef2a765624345853b1ca232447208597025e1b7c24785b50926117422f866916151e2607480450f121eaa3f5c0a302751eae1f593cd100e1fbcacb84351022434c4048553005e0dcc2ce80f10c0a10dc3d58e431c9604bc89d83f10ffa058c6fe8459027a1faa3d5c7ef2a7614ec3458faf20be0dcc6228205050316741408b5c8f134a9c18ec0e9008a0fac18e8a1b0f550c7602280e90f120fac50d83eb063a38641fb8809100e1fbcacb843507d60dcc96c92552276386c22c8df107e2053c3f5d29322950c7631082132b16075c29086d10dd6064c9118e23051637c41ab83ff05ca048418e88088f131e2451c87aba79638723c4ca391c3e4f3440387ef2b2e20241f5837326361014a9d853b20be165c6348c6d0aa608145ae41f58022421a074c045002203a40fa44e9878e12da074c23701d213a227bc3d5071d13a61098c7f18f6385c296920d07aa10a4218938b071d0eee01190e9234107d6022823703ea03a41f583731c7238cc10296030dbe04bc6fa80951c6a0fc40a7847b2296077c26d843525c21fc4acb41f5846e03a400888951c2d03a62ce802f07d6008c10190c70f021de43be87af0fde418caa7958928fa0104345853d01d2222411282e103e901160bc804482cb08146464045808a024c2ce802507d60dcc7f193411f92084408e8133077e0eec2748165040a1b7cb018773012a32d465c8e8d09f63a2c0eb932f0f5513a62ce802507d60dcc6a48d4b1d1e0b94230913b0fd649543f18f530fe20e14997958909f63d640eb87aa8777024c7e483bf268204cc1088fe31fae00941f583731a7634dc7a58e8902ca0814ae68f4908ce075c7a3932f22721eaa022c179005e011409584e8808b01142ce83eb06e638cc09787f909ee1fec71a88331bea118489d83bb0eda1f8c3c4924e90670fc40a7847b2296077c26d843527ea27643f847fb86e6116c04a92550da21fc4ac595891c6d13de719812f0b3a00941bf83eb06e6179471c83df02ca081436f96031c6e02543b98df503ae38d427d814f08f60fc40c6914b003e13dc1e847f99c6604bc2ce802506fe0fac1b985e5002207ec1098e3907be059436f8e37012a1dcc0eb8e3509f60fc4b018df5256255e423d8267003200f41d283d10b1a13cc2a8404582f201123f9d1c303ae324a3d5c3f12b6a06341ca924502e620cc96344e9a7de1df483194a4808b1fec3d580250fe63e2c274837f002238e41d280f1008a075c310958b0a42164cada926e808b009401785e51c6e56243f887f90fca1ddc1c2804509f606bc0c982cf2a611fce1bf8011026a1fcc0958203074a2a623fdc7ab06fe00442cd82050fe637d417280f1074a298c6018b288fe70094aba87fa8f5705e43d547eb88ce47f4ac047ab8f5607ec10980250ffe38e23d5c1fb004a00bc1f583730022166c0b281791c6e1eac0eb8267049e1fcc6fa8f8b2b9a119c22c8e3507e230b4047803b0fd63ff467382f68fd705e41b983eb2b9a119c71a82e502ca38dc53b87eb21024ff471e84dd175130b6172813d02aa054c7f48a770fd645dc3f14a77804a0dfc1c284fb01e20e942c993db14ed1fce05190ef257204d4aba807b068238d46169113018e0efc17747ab82ca166c2ce8025005e0fac1b9801118fe31ec71b81d7198a37d47c595cd08ce38d41f887ab043602348c991428f570b942cd81651c6e1674012837f07d607d489487ab10a21f8c3f993fd070a51f471e84fb0a662fe2662cc7b18fe028c87781352aea052c71a8c2d2226031c1de828f2b465832616c415185a0e0a657c4fb1f09323636f92ef07e908a60eb822898a7053c94990ca97f318948814beb8b2e0dcc3bc8beb29ee0fc46e44beb8b2e14dc1f583730f021de443287ef18a653dc2f7911908c2372410d80291b1a2ebe0a7808e84f7004443042298c4a09ec13a822906bd2e9e1f89330972f11ec0a7936a902b188c40a4b6d87a60e4ca1984fb0a3616d489793c296bb4a042dc86b30cc62c2e3b5883d0a192bde368849294730fac50dc023273121861d5921882c30584a8148158dd6176a12ac08f04aa02223ffd0e9218d1fee8ec8e348f374f34404880f100e21943f79269086a0fac1b9859d24aa4b642f6845908c235f437d8d7107e2053c26d478b85be046a37cc0931fad13a687493ee895311ec0a78114863b1f6418e446b812611561ee92f68847053c8a5437788c2048c8e7432586e6116c115c7ff2a05073636c952c82cb3efc8fa958882130b1c0de40fd8dbe124a07bc4f10b59025696c882327a5004607b801129ea05946878d51012a54446528d2f07c60dcc0ea91af08460fdc6b78809040e439c07f806708aa331207bc01103aa46bca7a80f701fa04242118f4081fb) (ReplayFast.packedGroup 6 0xa9c14184150fbe335c3828ca902ae050c475804d15c11f7e400811d02461f7c654480199b6116c246882d2182024401a8c63267a4ffc66347dfaafe0f2cadc4705894a08a21c5c6d303761374382838b0f3700d499e438b85320a1c1538283185e03e40788a6919960f8c1fb880b20c601248eb81af0716063a382ccd70c820a6432a82a70506331c219841b170e24ec0268c2f01f203c4535404d809a424a369c1bb0c82195414186d319ae1dec3828cc70866106c4fd47058e0a4cf23bdc299054e0a0c61780f901e226fa382c64105321954153828321ae27f44fc804f074226fc355844d14051b4e14284dd2572336c15182a7050632a40ab814313a906ee0dd840385460a641b141bb8376285c0dd82850506283417c89fe861b03e405f422988ea55fa0ddc2a305320d8c142828304522e045ca895f06060c0455d81bb166508a6143828505060a241148b7d129a0c341858aad165601ac04c8035004108a614182f905fa0bec5918aa7127a06ee03595b90131050628e925c808b003c00881bb008a12ec1148d770282100c713816587ce0592201c3e70b2e41ecaba84fb1be60fe4404881120be434c2da928101e222220a0cd7718e231d41f385971c2a0dc401283f9282e20244078e2b03ae417c3c38faf0fca21941c2838309f6141c27f931b040a100c2dc8c8d27fa1b4c71880c30fbe2fe444788010a660484a3085ed02821c12114c59700221dec114879b213a36ea3cdc3e707f245b43cd477b802229541f393a30b363bacaba8a391cd901160dd800f00221dec6bb8e2907fa202459680451c2a2234a448e26911b0ff44059063100e202482f83e70b2e10b483d83d309f616d436881c3111a37ca022c0111aee0ff440487e5165a201c2cb837129064b6c20a8df329120114713477b8b2e00443bd8dbd07fa2024873905f14c61e6c6dd812d207e5012531c0110ef629562cd8da88ef70f9c00893a30046295444a877b1e5129562cd80230ef63bb251cc3f9023e41b2446c467111a563a3bdc77b07f927660918ff8911b1fec0038a6091130484188816a9067081452a47fb801a5032114c0232a1906ee00780111b72389401182290376421c92c8f1c8453003c2a98e25002236e40118d111a2a08dc09580630efa1dfc83182e301e208a207ec12f01f908a60248041005a00ac114464781e2114a234c00d14c10c8e00694048643149c446422982d6058c15f832b1f3907d682f9180837738941908ee881d310b4022c0a3064643ba007c0e901265444074809308aa3f5c02283eb06e600440dd81f5001e0fac0b28dad1baa081423441f5812611547eb83eb06e600440fa800f9bae04bc00781fb00e604cc22e8d92801f024c22a80110b3a3f5c6eb82231b261184172880526861ec40078a5483eb0fac1b981f4844704cc9a041f582ca024c7eb8011188e310c1029341042204cc6c795cd08ce374c99782291bb60fd48b693fc837703a404984551fae01141f583730022371c6e693412c0604cc6c640e981d2011400881bb044607d432390870ff64f34404880721ce1fbc88c800100c62184a8e47fb90c2378a323d3cd1012439c82f879b040e191c9dc8dd48f3741ec27d820f250107d60088d7f0a6e07d43cd8d7a84470fac11187f987ee2024873831d84064392111c3eb254e0dcc0088c29184a35ec1118d8107aa147c310911d082a10a4218859d025e49942ec86d1012a4e3c6be827b88b20fc492b422380220fac95381651af506ee0748045002235e40dd8dcb03ea371c111827b1b99088e008820717d64ee20ddc011008a35e407481bb1b8e004461e8c3f0406088c6e683d52725088e09683eb06e61b7cb0180951b1a3724051847b029e0fc408d82df03be4b8426d87f1086a4adc1cc41bba54e03a60dd80e9008a0044111831d106636c46d693cd025a202440390e70fde4f3a18ec0111afe35ec29b879a844700440dd83a7008a17946bc831d1b5506ee074804503760fac00882231aea36b4096825d87ee2024873820300cd088e1f5918f002235ec11181651b01088e00881d70bca188410985212b1656d40c6923902ea05cc2a8858b17f21aa20ddc0111af2371c8af8daa81d3004411183a701d201142f282370ff21fec0fd8281106630dc6198db10a6e21dc5f48a29100e09b4137825d0fde2c045d98b732232065c15f8329006206ea419c3eb231d1fee1f590730c8e36c23fcc011074e17946ba8d7f0a6e1fe40fd828117d21fec3118d85279a203c3b4855f169d1fee0088d7f1aea47cc6c047f99afe14dc2f284691b02084c1408b4488d3413c7de80012c2e2142111c0110bca0114074846904451eae837806688d30f6431081d70426101c1b6c5210b4a06340b985512205088e11180111b02080c0088db307d641ca112d08300cd088e10280110f5635d46138c2303ae0fac1b9836d1ae2048417295cd07f211a4404880720be1e1c7d787d922524a049fb8223044a13ec28384ff02da42c463247ab825652ac033436d87d6004495c957505be35f41fe8809100e417c7d787ef25024ff49fb84fb1b0a002c9058bf881d301142f280111af236ac07483a7063b372c2cd85371b9a084c140820316890a067e384ef06d903a600881d70b36373431082130a42488c0c68203232a3632022c0e90126544414080e90126)))) (q (q (ReplayFast.packedGroup 6 0x27667f180c913af08dc04149d5819224f41e2801913aa07ec10b89d70192022c10d962c93af0f2c11b82a305320d8c035957f010632b4090835311b1275614382890042032411b82a505320a0c0c8818b03ce15e42bf89769393032411b808319d6341c4dfc3e32909252e0dc9378927b23ac064823705460a641b1864f0c820d4c49e894b127524f63cd80c911d608dc151829906c64cf41538283051201ec49e820b137e01ac18649c194f6056455d49bf8c9e19041428283163e252e2fa86f6927b0d4c3278641050a0a0c0fe893d00d62c7c59386f705ca08a465f493d850a0a240898817197d24ee142828311df27dc5048305144123ae10b87088beb10b42fa488f8ca61904143828304225444382888d8a620642382c2110e09200610391648fbf008c8384709850e0a0c29681908e0b075c8e1455d850e0a0c976438b83aa470a0ddc3f726e6540a07fc0932a2103260dd80ff0716032400882850aba31246128c3908460f8c615811f05320a9c07c83f723ae202420a842d165a2b34621455d80220a941518299054e0a1414182890aba0f8c2638c8b08464ab407c91d7017e1054216811d19060fdc23091728abb0de48498029050a31cc68e8023084632dc65844c787c6286a064c38b01fe06ec008828501924ae42638c3518d632b408f90cd21ce202443b8cea898f0a1406492b90022131c4008c24898f15740bc84c7196115760088c3907c6463a064c011054a0a8c14c82a7050a03246418c8b184a31ac2118c412559032600882850aba30d467e8cf7084604b49d08cad0efe11847db848d082a0a64153828301f204ec064455d80220a143828c491886108c09693ff185615743bf4705a2be0a146ab84231976131e08f90db21990e2e07f81bb00220a14049838b156e04f426387050c92312468e817919f91c1622a8fd70e0a1c2465f8d5b1a4e04841728877284646ea384c2050e120b94658817919591c26142821113d11c166158c39189e310c1b983e32c05131e0dd809308aa00449aa84c7185630e4627837307c63f5cb018c42898f06ec22a864f0c823f5c37b8705050a0a0c07889bf13820c144e4438b81260a141c586491ad2003c68e438b871604f404984c7001e32c42ce83e71fae276468c438b8716131e69683e3012611541518299054a0a9c6618fd71ac211843ef438b81260f9c0078cb11fae3464230888e81ff06ec15182a709760e2c0ab80ff098e024c55b8fd71ac2003c68c44c787ca004444688eb184a1c2408f846702860f94008822f07e630e41b988ef1276183437d84c71062439c3c387fd00ce07b4ac0493b86e616542d1908f189e1de48cb48ef8c2e0fec6d28c4e91d7119c0a188eb23da31ca475c0232046047c0048ab0911b00446158c5d00464e6465840ff85460a9c25d815707ca004422d888f11de0f9415182a70976055c22d888f00220dcc49d8143111a309407f88312a7103fe8738b2d01fe23ac627488d86e6116c1f283fd2746202440387fd0fde1664446493b98ba4e8c61548ef87ca30e49d18c72911f024c55b84550fbe32c469383b5840a0ed23efc2a505460a641538373001e35b4ae68cc28e13004462a800f18710e2e0dd87df07160ff44048b2d21ce0044384888f189e23ac2358c2491d74ffcacc8c35118f1054906488f965a5222384c1bb0fbe0e2c1fe88070fde202459683e527461c24a44888d012604cc9aa93f91a0d22366398c99001e54ec6508533111308bc1f985a30c2e182a384c7df07160f949d183fd10121f941419483082a1c24400c17918e51f7e14292b8871706ec1c58c83012604cc03a83c12afd0e2e0088c4307ca52f2181c3f71012439ca584229826e08a20ddcccb060606ec1c58c2f09c2195415384431996336c1518285257232a40ab814308722b9c4eb88ef00990e2e1818cdb050a0e2c66b92b91952050c23391ec8beb04e4a12438b8606336c1f2838b05060ff49d1880918c62cb43c3812f27a647e418284152b021c24654430387160c0c66b85f5185e332c1f193a307ee318c4048811165a434ca8a8ca9025e1184246848f082a0c3ca2b91d68ef70f749ab464988f6432a2fac30319ae0a8c14c85f506c61922369c79b198d19268eb838b050a192499e9093198e106c4a582f912b519261c582850096013c50982f9141517d618186410caa1e6c219430383760a8c14c8283051213741b58ce9060617d40739573017d17d61c581bb050a4ae46548357024217d43248139094a318c0b5879521ce4fbc9ca8cc7241a338a324cac3060a2aa22fac2a505460a6432482830956128ca6a4303853206ec26e8ce905460dac1c582a7185e03e4078828505060d5c73f8a7514fe0c0c2558a5a871706ec327864105460a64153828307160dac67486d3185e1aa4272877b01f2139c0788a71013211bc1ed88c714ce1cac1f883d114e629bc2fa871c8da72004151829907160dac14186d3009a014c1bc8937118e332c663815f07c60fdc40490e727de024463146d3871633a4151829906d606ec14189f70506229c327864105460a6435484e509ce280c237872d0e5628145038a01094e2c121c5c6d3185e0e2c3828cdb0caa0a9c141844301e229b421c8cca8e0b0a6415380f88da71b4c38287df100356e414189388fbf014c8eb47058716336c36981bb0546) (q (ReplayFast.packedGroup 6 0x10b42378bea918f309c2db821714123ac42db84d907fe16dc0998e6b08c204746138a091d62202459688c70919309e77285b714123ac41eb837903763b741f88c271daa04e4216907b08de12dc69ec6c12309309e2db81bb1dba5454735812308c20ffc4048b2d22d5282675f85b703763b74a8a8e6b14123b545bdc46102464c8443b4a098b6e3f5c0488da7004a4e6c75f45b79c2616dc5048ed48b6f3afc7658e130b6e3ac40dd8edd2aea39aca33944a967f04748254a098b6e3ac46138a08912f11ec44b914a9413384c09685b727de3ac22dbce130b6e3b5459f8ebf1d960f8c50483f71b4e20241d090e7277248645bd4d2d8b460fbc92b4b3f9dc216dc76a8e13025a2cfc77283d51d963afc1f183f71012201c8738b2d0fde018c033800103f64464773852d241a168c2f08af7882a2bda693c60d0c0e06a42a64b3f8b5e3b540968ebf1d960f8c1fb880921ce2dec03345b79c2648a477281bb1dba41ec27d812b167e019c3c0908125023b9c52a85950b6d34760919178801b00349d241bb83763afa68acce3101106ee0dd880907fa3b2a0ddcd151c260fa468e80911d9606ec6d34d1d9a2a384c3c38d1d0266288c7354d1da7f2020c8e28eb09a2b34547654d198046476268ac43907d20fdc404880721ce1fbc1cc8001296128fe37a8a3e98ab566c9e64c2f805e315260dc2331f112dee1038ee489ab04cc93844d389a6135423c8c328473065c11c81bc96a30a0c16582b495bf0c541838b7a89832d4456f84c116b52dfe17d831106162dfa60bcc2f182e306c5e84d11853a0abc07c4cff87ae4d5a617c6fb185d30b63958c2c99fb071c8d54cf783965242674c373211d339e099931e99c70dcc92a488f81464bf215dcfe3111d039633682ba806f00dc0724cdb8426562a66bc0dd257d332e0268d48910f16bc5f8488587aa221a250d241110912562508494998f0f6494142eb84fe0baa2afc5530abd331636283d0998740649f74cbf81223f3a0f6c70b0c0d041e031806708c2000c3fe81ed020d32ee1e084d28bdf165c1f685ee996f0fbc8564cb1843629c2656c14f14e132a60ef860c95cf2b9c1ff4ca187f610548b94c99874243c2648c4c7191b02447f14c8b87ba14b48fd838e8a2306e4a2141418a220502641c217275d1026204926498db024c0414c699f5200148a84c6580464452631d3ed007608bc30d82771cd131769f690b7276931561f19396989f085c2ee4c498c0e40bc8504c4585560bd259fc20f04123b9259ecb3d1692112459f4c43a49202fa620c41b2a9530de29b859707d617ba619c5ff068e1c72617cc17185e306e3958c1a985f1c9c5e74c1b8e5a306a616c727179130ae12982d1013d30a6216927c984f1df47ee91c0984b11d409a84b0984702449864c0388b653fa5fcc4fb2aa92faeaaa84d90ba612da5d9c80920be2e863078f9e970f0fbc308860b0e1e18ba5b9d5ab27bd2d769bf8be2969f44f40a78649007a57e40464b27829e135a450c8a10fa52c2e1bc83a3115d2c168a28a5496030fdc573c80921ce1ec2570c3f7159b2024596905f0fb52ac62738369142d2a9e2738a2494ff436c9d04a77804601a2539c3d926e929c601a956689eb069c27a854c94df46342dd4a6d85aa19c43ab86a885770aec1464a6b8aea3f120f2c68b09d6079243dc0a325be21ec32a8fcb007229ac05d80f5056a2dd40b9818f004219f48914a6b81463f2c93584330816515243dc63910f5195632a86410865035e06a80d7011128863938a20948351045204a6983d2282a533c7350c0d298e23791df20921f8252ac37907a64f4251cc08b068a022250dd28f00bd28361ec86eb283d28261f193a290a719cc35447b183fe4ee23c6c78d0f62214a503c04d19dd280e9e3953a9403075c2ae49d9806a0a9415195b9046a0f1404547f7974207a43fb40c98506279406449d5854a0a644ea89d90a42079a4ffd3cd101241c47d789fd800a3ea24fdd35f19d527de1f7912a93cb084c0eb8521032527661438283042e06424eac2870506085c0c549c98b460f649e84709850e0a0c290930e898f0044041430d941a27fc1828a3e81930a9414c87090192084c0f34113941627e417c8a1281930a1c141852d031d0136026830d019208dc0418d070f36313c08984c71a4d0c360648237009a020c186879b19d6519c18680c9046e0134041879b2b720f2c089820d00ce500408e957f19590c360648113041a0a64153828305120ffc40490e700ce047418641138226013464c80c9046e020c63582010b3231cc43b9367101213ec82f907b2bd6320a49ec3f31f1243f4046493b87aa147c2ec404d819208dc02682a305320d8c49e80c906a6044c11b804d05460a641b180991276173450e493d81920d4c1438285050656e44558937127a251a026c0c90226272411b82a305320d8c1a989eb122a02640268b30939307f40644829876220a249ec30512d225642e98055031d044e08980c9046e0a641428283006a024484983c51152229c87a89e505f222aa114c3531229044e49e80c9046e0a9414c828705062754849822900f6044c0c8818b09f6079c29089c8822708dc151829906c60a14144821700d6020c0898cad06a6205a114c0c9046e0a8c14c8363127a193c32082851fc627641a98a0912761bdc11482e51959) (ReplayFast.packedGroup 6 0x18540268d531a8a31ec62589fb009a31ec1ae8d28989701343cd8cef004e30d4057c35d015d30d61438283035e407c0c54be5846e17d4665808317ca1e6c5034be58ca619045f28c3509f614c41bc90930052312c63d936918e5312e6258c39137e30f2625c1b9215d30d614c82a5046e079ca494be59896324c6a290c721ce202443b8d208da700443694a11898e1e6c67746d3898e1b4a4fdc04d187917d6026861b0c26186450889fb19960a0c1448d53010633bc2cc8d130bea34dc36b91db10a2215ca858fb71a7e2f94245848f082a04740634be5850a0a2422c846128ca32d24fdcccb010627ec0268cd118f6354c61e8023218e166484f87810dae42045d08d3693f730d463589fb19dd284630981dd0aba131c5034a05940a0be45084b1b8402081c7014387804e414c1c34add8d9e448a564c62d0a4218aa559c3c307192abe19c825b06d52a9619e871e9547048c6fe4aa18eb218ba54ec4c701312a6619d8339010d2a56349938d162e3562504c3cb0041236e0e4956a9133404444c812d1bf52266091901090d30efc1e685e0815f48fc0ff8adc80973ef4166804b05520d8a039c8db0041013e1e294cc80973ef4025804f016e01cc057874f159d021e01a8086830314842c540af9f7a0da2027c75106d1012e5048f9b210a01cc0c0927702fa02dc15680bb015e012c02789ce8303226405b807321063ef4504818109f62a5454c8869183e176c54e8a9f0b66080c7074a9d956607a45504a9983fa01cc05b8fbd1536307c54f4181816e01cc5048a9d030202ec5048073016e42141568f9b059a03e4057804f15312a565518aa5060e2a5244cc0b711312ab6163819703812266166908323aa03e2434caad20a22b42274c5530a9a2bfa260c475095d01ce842833b1412047492f8072896721a45f2407380e63ef41b487510eb204748418f9b017612cc26083c309d201e2260c0bb1f7a3e6c841807306d21d643a884b30eae04748428899098206245578f9d07b6511403a8b1b00a2164ca0881211d3d2abe1ee85d889834ebc26083dd0bbd226605d8fbd1f36420c03983690eb21d4425985af09d24ebc260c0bb023a3b9c26044e981763ef47cd908300e60da43ac87510966421427482cd031202ec5048fbd1f3601cc1b487590ea21d5c84282ad02fa060c5648fb3015d13a605d811d07b612dca2283cb00ea012c81144b3823a283c7fc84b30c1a226490e818907b2177a259c3bd09d101ce08e90850676420c7cd8fbd141202ec1b4925f00e6283c2598d69235a1bac3a7860d113308645578205024240fc44c812b1bdd40fe0958dfe9f3b04bc0908e989dcf4c74aaa40af852602bc1419527202e0f2c1e694d91f3901ce08e80bb00e612cc50490850676497c7de8ee707ba0f5c260c08309813b9e08e84b300f20624aaa84c124e2020a260c12f024239c2039c11d017601cc7eb93af209e05f4a93804b1f0501ce08e92711f7a0da43a7867b1412421419d925f015e420c7cd80bb05061bdc32686bf00e6060c26040739f36420c842833b1412047492f8fbd06d21d2c3a780730cf649c437b86bf0c9a02bc05d8283207e13067738079077a423c3068083088621743e29095098204bc0fe8ea6a12b3aa47878ae11e0540fe7de83690e9e1d2c50490850676047492f818916362b22039c11d059a01d403983bf0312060c0be903f159350442c98ac8a11f0ef41e084d6a10b0b347de8362a1073ef4166833906c541ce1019210a0db096c0455051860e2a6a827c3bf079612c2557c12b155d41261bc83a4a07f3ecca93502382fa549a7fcc3c323a13f1e29085929d2f1b6c36c8f06959304bc0908e9695332b24555830715313b9e26c8ee7141d3ef6166801101f13b9e773929b02313ece02780f89f4b12dc2734f9d88261b3c32b4f9b8d220cf41a54c13a02e15325f4c3390d2606a41a5486990d22fa258dc0531f052b5658d89b0955f04846fe4a9d95aa2abc1838a9c9637156c4834b17962e2c6c6094a09866e02dc50482cd06c6004488d48b3889222ca773c12b025e321a504c33714123f947f44a09878e0f2c5044ee5866e0bd20d0c20b295106760d0819c9dc354ac93086049dbb0b3c7e8914d26593b6e1b8931a9dab17fc11a4ecb8b560f4269ec12d10512fae2189298858b41ec27d82c518a91f261f8846f06f20f6c09c907b085a2fac25887c909ba34f2504c3c114113afe37584e49d63563493a4ea1a05e4f5274ec02524ce431a742c6a51f8a19bc2ec4e7fa74204b488b42d79f5e4c6c110801326250176048807680b70fcc01a90b700b6017451c80d705ad06760ce80209cd74b8c8198441081a046a734c6c50e3520a620d882927e52cfe1ec846f0dd629cc25a8415167d384e1b892d89b4f1b6c0dd4da585ca00149fb4d6f87e63eca6b6d36d07ed35a61e193b68ef71dec0414d658f0e3ebca3044c587d213126b0c46702860fa49694d5b86f20ea26abc2e51ce935262189554971b2e3417c8bc89a83132c9714a6f965a417c5374c278b320c961f483249823194431e8432963303542668156962f304458b8555163130462ad8559182128267f482f5014611fc95948c78f1a216a0ddc1bb1d9517c63c6882c82a311ec9d585f102a24cfa2dbc4290862498a0ddc5b703763b745048eb107ae309c4638ed50272))) (q (ReplayFast.packedGroup 6 0x22f409c86f4a04b08dc8b991650c5e18ac2f2823706a60da44ac90250b0a15ac2c0896111f6258c4b38241848221c28b9c23706d20d4c455927100d645b60fe8914a2cb08dc1b4835312c9457e21c898aa29706bc0738058a28b0de41d288aea2870de41d1513f9e7e54847a1513d92de5364465513991b2251c18489689d970fc423c8ecaa0ab0a7c82a512ba5ea114a649c5210a5a387471b84fb192635fc01283851fba202c89c4c938a4238dc89c80350a4214b470e8011192a14642958c9309f644ac720912f1012201c3f287ef070a0e04000913d1c56148472984150a5a14ac302945d0746392422490b314e61aac5648beca27b00d41ec8e371ade38ac1d183e321660e64355844912f144e643b8e2aa257387471b841b20ea0e0288dc12f25b90a26012955881570a240559498a233408c8058606a22b1a4c3478b02a20711dca4c50fd9c4636dc43e8ef4a1ef08240dd50cf8552153481750cb83fe3a722a7c54d0a9e13cc38c83ef0c1942c61098530a15f12b48f350ad8e9e0b24557509f8d861bda498c9330e5a24c2593c47b07e22c9a84dc0d901aa136a4edc2d30672276c15a80d909b542561d0854ca1270cec19c808ca05312ac3a6902884bf0b4412f8364a10b0b4412f8362a107110401b5053a53a023a828c7432871413e164836483531a4c0d482b4a07f15dc1d150238c0e06a4306501f87aa14b42ee5011976a2fbc17f8ba29f870f541c64b678b46184c30346338c3e1b842ec450f86a604ac7e1450b8a1618cc2874b3b96ce2cea7fcc5a307b20fcc5fe9123225e35ba0a0c1411add1bb63768ff89fd73014603872d17893ef67e2914d28653ed630993d6870f10541c34fb3884a44bc9824c0f882a115a2dfc1fb0b7d30366068c0f0e5a2f2a5b5c61727ad2da68978425228e2f8a2e0c5c10ba20f425b3cb6716721c9c59b4b678e561ca45b34b3b96d62cec3968b68828311c41e381409a5b4ca46964c1588de137453184ae89df14dc2778c149f370b24168818e9dcf0094a154525874e25da0f6c3cd06fa0dec1e285250aca07b432b4e9f8dc21b9c8914d4d8a6e258a2dac3b90b693516154829b03cd34a60cd85eb10dd34860cb823d0379344e59687fd2782123a245c45909153346a91827898fb439c9dc46ed879e1bb49644b3f89ba2cfa635d50324c247e2631c21700b930d61f98be4974b1b7c8df841b17492fe62cc820521352f96252849d095a458a57dc3f318c52bd61f3951e93fb08549d74495885612522dbc52d0b6e483225fc1ff13fa48fa253c6df28dd09de1178cf707e6186c0eb93ed011a09e400b84be84eb022c01d827504ee548a24bc4a7092d2bce39a93d495e30b543534ab985aa1d5c4294a01867a42824f3c36729be0cdc08b49db868a46da4ecc6732a6d2236086906890eb038ca0e48479cd240b42ef483583fa2f9a402d27107b614b4906937f095a546a3fbc41517f11dee09d80c08bcf10e41dc83b30ef620d426185e707fa4dcc1cb477b901a0ff21c3c4fb070d1c1625284328c9f128c219456d8ada01346658c4b0c9e11ac63d464f825601343278c3d0406009414280690f021de43be87af1f2e1fbc8318fdd237e3ed469b92b9196a0b94a78804d0c9e30f401288751a25194e2ce83eb100915b62d7877b0716312c329864104221c142b6477b809a312c2cd8c7a8c9f0044625438b989600441c58c4b009a193a38ec285051211eca32464f940235121c5c2990aa60194153804d01f230f407883ab15050aee0268c7b01260aea064c2a50532079c8e14065809a019406481fd19a1032603281fb050e0a0c06481d7031503261c586171fd603222b6c287050622321c5c04d199601944ed820718f5032603281fb07160a1430b80c9009a30f46a68d451a26167429b83a70fed01962b68065001e17d60268d128af3024c7e7456d8bea02be0268d4c80cb17d4032856d0af202ba2b6c56d1fd515e615282990b0a079c02a89d8815f01346898cd10bea3534032864f05460a640578a11006a424c2bc85830c3e1c746a9836b06ba25ac48a89670da7173439389688af3344c6a2853712e902be66881af054a0a640f38c3d0af256dc3698cef0106009430f82171aa602bc63d46d3805e43c490c8c7b1996008c8328ab88abb08844f9450d89d6100e423883f0a19019662584030bea01342ae8c3d00ca1b4c1518299142200d430f836b2126354c1ae84e712bd1b4e61a86288abb06e46a2855d292633bc290808280cb1e6c67786d300ca31ea369c1390ef501966778285257232d4013904500ca10543c0877f23ae422c17180e706a657bc1228c7d027a086c5388d3e8807312c1a986d313ce100c57d874d15f1279e151829906c60a141418af3060a2bd2369c5f5054a0a8c14c804d1a9a33446a9823504420d944f345f58da62f942fa861713a917d62fa8cca93cf0d5457845f58da617d44edc2bb042209b48e145f58bea276c0268d4493b72f944fd86d317ca17d46358c4b0c5e0a6415281e7050a0a0c0dc89db13ba0be418289df0e9e279a635cc4b05320a940f382870506524c0c584fb00d627ec0dc8c6b2c0e1dba635c2830512521a5f2c6d3009a02447f18a108da72f9463586d3009a2f946358ccb187a31ec66880230b32187484f86d91aa531ae30b8c4b809a33425f2c5f517ca) (q (ReplayFast.packedGroup 6 0x356c45285531eee1eb478d88ba923724842aa891a9ef30f341e28fd305a22abc3084f77a9da356e452855306f2356c2ab83a312e5356e2a98379074623f2452c553049a229431648a980a60312452c52b0b9214cc45282571bb61714020837d06f622a40278ffb1ab63534498855903d2254a6add569049a0b2482c4d5583fe3852454c8a50b9255a412b85c5049a01042ff88a90592027a454cd4d0ab226dc6ad89b8914b1714020900d114a3ddc2a98f1b1fa62312452c52b1aaa40342e285c90a660df41bd8f79009e3fec45188a503d222a27bcc0410bfe22fc45e872711753dde2a980411bd63c6e1bc8ded80aa0e9a6f5c97912f61c9c4be4d558aa63436126862c99d70de467685371a1d24c6498892684d707f4128c3791d5e14dc751424d9e36093412885c504d6093412885c50b92010412b8ceb22ee34346aa89150e5a248a6aac37d06f637ac4aa896906161cac4a28d55137537ae1be837b062a0c443938937128e25ac6aac67f1ff5343668689209a9b35544854d0d936e0c444b34ceb80320f14137906c84af007c9f14251849a3c6c1be8ded0a9209446758379074625d2128c01f04ae094448bc267031909461bc84551c3a0de4101801104a20e9c48b425780320f1412b4ceb879a0efc67582130bc133ae78d824d0b9a0de400f94e9031a0e9c80187ad92e615544bc424d9e3637b43d683cd077e093410985dc8f5b0df42a4804106f20a641518ceb1a0234341b383571a9909361e683bf00823c6c6f6824d0bbe1eb41bd94991bd63dda3d6c37d0a920de46768d030f5a343a7bbcf1b008209347bb801f10d640340c54f7780823c6c126891f079a0efc2ef86c3136226d44a8872b12ca07a4497833904a63eecab4424d86fa0de485885d30ce209343bb4f45936226a47a1c559120d39561e683bf20621a9c33885d89bdb3c6c30b8379074625da6f5c3cd077e0df41e290e30d7a409a698cd311359376e490891d0ab223e26adc72912cd355647d872d121134c64d5872d12c509ae020837903aa403413583a7118b25644bc872d12f5200e4da89b10e5625923f6c26311711dde4d989b10e5a2592126c019078a0934131808a894326d439589b0877726d439489b2845315ec4bb404186f240940208e23094204ac87e8f008083128411480410eee34c2020c7ed077612840209025100618840dd809903fe228a401c3bb079a01041df91ee8fdb0eec1148041204a0f341df8e5923de128481282291cb20eec020801f0c42026445785850aee06321ddc4a1204a0eec6c28e551a6250a471e43bb877623123bbcf5f02f237aa1ddc777077625da3bbc3bb045234c43bb8f770c2e003c7bc4777894208a4698837d0eee185c2a489750a6e3d84a148dec8eef3d7ca148dea877712846ad42298eee34c4250837904520eec6db42298eee166c1144777845201048128379003e388c3bb84fb0a0646cc72a477786f2409471184a11b0a00941c287ed0eee0de48128e231a6212844018d84845306ec10082289a6340941bc8e311dea376c6988f43227e166c0dd4d31a04a38c446283791dea409471880271a6634c41e683bf06fa0f146aa90e31e624e7c86d8f269bb7409471883791dea009c02083cd077e376c0dd8f45284e1df47ee859b070a4a147a14f45a04a38c47a282071e853d166ed81bb1e370f341df84069bb7409471882371189128625090251c6200444624d55a04a38c41bc8ef5004e01041e683bf0bc22dac27d8f452a923c9a6a9c4352525331e3c38faf2af931661728100918b43dc114c1bb008208a2250c4a1002206ea250cc590942010400e81ff122e228c8228053082a2314062844f2492248262cc37909423c041f183f71012439c00890f721c908a61b4822895932c447e8805e894340942508e0106f2388c00884c718b2331c0dd8041079a0efc1bc836906a6048446c895909560e8c2ef88691f6a2b22663c1bb06d20d4c4af44a1998e0efc95c957521de04d41a084e50941331e81283791c463166723841b00820de41bd84c709ce25fc21986790cfa21a2020c041198e07ec0958c5903760d4c09580670efe0b8c3c0908b00320f148984c5983f6019c3bc87ef079a0de41e2801104a2316477a8db7001e54ec78d853323453166033877d1fba009c1c2859b18b1094600c83c504a2099c0454c5989f6019c87388090efe3edc1e683bf18b24aaca8b92131e8531660268d5502f231646a94d55879a0df41e28d331e8648d47984d53879a0df41e28deb246a376a663d02500820de47118e31198e00440bc8d84998f409400e81bb06d20d4c45589590132014c464895f09ca139caba8e0102422364252895b018a113c9248966808307ec8128e3d06f23c04013812b00d21df48318fdd008206ec1a98781211645a40fd90251c7a0de47808027025601a43be90631fba01040dd83530efe0b8c00c83c52336023a020c3791e02409471e80271aa6355479383cd07960efc00c83c5003a00440078dd11ec200bc1c183850b3601049f6822f082a13ec7af80e704ce03142ec8cc71ffe4d3a8b2c23f12ee15fc4835025a04a06ec235902522ca06ea8bbd17705f60bfc4915177922a0c1c4b45173a2e624541808936a2e70bec17c8910914f02dc4535165877e00641e280930112022c03b8075049a223445588a905fe) (ReplayFast.packedGroup 6 0xefc14a81890bb221ac2b485fa8f5b013c2d781db052a06244b0850b107a21141e682cb077e17640e5824d05e6258c43885e50c5a17ee0ed8295031225840e5804f0b5e142c4b188430f4a06bc1bc924912ce163c16393e5007e0e92179c37d0bf63dfa165c1db11850a560e581af003e40840e581af00820f341df801f031e0b2c2e48e850eed07161728e6e837f093448081cb035e007c00c83c5031e06fc7cd87ad209d06fe126837912020efc48c83cd2a36380c0278ea51d46076c0e585af12d2258428588430f4a0bcc0ef8947061221f40e28295037d0bce0208901123221a40ed81cb035e007c179818e923324040ed81cb121a230c48c42f3a4920bca48cc1af122b007c0c6490d849a0da23d6c09f0f5924061bc824d009e1484755422992b224342bd877683b7013c126804106f20d340ed89011d5624544868228922b0de412689011d46076c1e683bf10d207ec752951b1c064d7c0e581af003e063c48081db009e0afc2d781c50f42492441f890f0a162692487c0410e5a0bfc47f81df12a524362bb8575118924061ae8040913f266c394899c845308a43bb42fb9856266a135c01d0189076e027824d00820de40ed83551d55076e126804106f209ac44f82830cf6240489186bd0d86076c17d89530e56255a0edc1db124217344d841db8e56076c492490186aa332244fc1cb035e0b2a250c449130d0b2e00f8521031d072e44f81cb04d719bc34783cd077e0df41bc837b078a00747d3924920ba0a648718cde83970b2c44f81cb04d60f341df837d06f20dec25089010e6e3e041a385dd0b164f549198183121a265c264898b0892193c4c1490d92a60be44a14901808209ac16584a112022434484858512f12436395890d0b0a25f2480c3cd077e17740ed89b089430b2c44f80410b8a128444f826b06f20dec34886bd140e40d2165c2cb04d623ec4b2858512b1230e2e689648c9f19e4327489f859609ac020889f118523fe4dc8729136d230e165826b00823534483858111f9072e165826b008200641e281cb11f6230c7a189071202184ca07808e9187072c48380410596072c461801f0b9a4f8a461c8fb00320f146a689090e56240448686d39f26023a179c96712d61b4c4b241db8e5a1cac4dd85cd1369072e135824d0396148446183cd077e007c10b80792a360644179956c839709ac0ed81cb03ba1484165824d0082007c00c83c5113e230c10b89d503224ebc8098643011e4b142718919125607a44a648c383ba00641e280990115227e29083cd077e17642c2858311890b2e16582d11a190b2e00f82cb120e17342e2818c86cb01641d242cb84d60934020890b120e184c16589090e4e2434480833d0e42132447f905905a6113446142cb849a0b546ad836484d70b2c135804f049a0de4755804106aa241c16889648597013c12683791d56010444f82cb0b9a3ddc1aa89148597227c48788690596095e806825685970104027824d06f23aac13589a71a9a0b2c1ae8937062a2452487c89f009e09341bc8eab0082243c4d3c35512d1243e135889f121e0b6402089a712be30ae3968998934f010444f826b0b92243c16c82cb009e09341bc8eab06fa0de41bd83550db6259c49b8f050e4e0c5c182896b11b2251c25286831ff5243e027824d06f23aac020835511f5227e135804105aa0b44484890f12161c9c48689a720a2227a4d3c26b05a20b24ab4490f8b9a3ddc47c426b84d6013c12683791d5601044d383551aae17347bb88f9122a24747bc8c2b1fa63c5448785eb12493dde0278379049a07f47554d578082013c12683791d560d546ab89649cab11244ae4d57809e0de412683cb003a0d9419d83370236355c4a849a78082269c72a87771a1b356c126836a934f09ac4d38d0d1ef2269c1bc804f049a3aac020835d11563c6c4ac4b3b83fe2cea6adc019078a0ce43d649a7809e09341bc8eab008200641e2835d11f60dac55787ad8676023a135c533009e09341bc8eab0082409c1aa8ffe809f154c13587ad1ab63ddc2e685c5009e0df400f89ab206e0632027c7ad1eee17142e6806504d6154c12683cd077e0df400f83c5134e156c02786910d7a438c8098190935f17e42a4404f8b8a173402089af0e563ffc8139031009e18b2818c01f215a0642813c37d0a9a3f6614e8fd8935f0df44d7903712193ffe1be8963206e23ea4d3c5c500820df44cf85490a9a17e414e82a9134e0d9439589609eef154c1be826b0f5a356c7bb8fff0a9217e4020902586f20e8c6f54fff86f226ac2ad899f207e25d27bbcd5b0f5a09ac2a9824d00823ddc4d58d31135a241439382d120b226ba7bbc37d0a920df481b85f91212242c393890c9ab7154c1be8d5b0a9a0a748304f4392161ca44864d5b8aa61eb400f8d5b0b9a1714801818c9ab7154c1358041135a356c4d787291faa258a6adc26b0aa60dec4c98b11229a233c4c0844b1312246e26484408f5b154c135837d1352153414e8e550f5922967a189b084d709ac2a983cd077e3a1413587ad93621a6c020426b8aa6010400f8065114a356c7bb88690322400c33d826b12361eb42aa872b134e3ed634886bd2245246e4b3855512c109ae4528f771ab6154c4349003123614cc1268f7904d53dde6ad88a50a66154c12680410b9a1eb42aa89a50e5a18b47bc89608f5b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251a068c0d105e6259c34380410eee012c4b5837d06f61b247fd9301186617942fc89311a620cc40cd87d110923fcc22489610cfa256a0edc2f306f60df4025896b04ae3fec924895f03b644e212dc5af0105095e179924912be076c1e583bf0d023e920edc2f3009625ac05e895b12ce237472a404b85e6010437d82570fda012c393896700821c9c1b4826f1175012e02082570df6076c1798969136e096c20089850096142622788d480970f2c1e2804b21361392200c25705e625a402086fb0fda100413788bc88031bec02082570fda0194179896904b61a0482782b9879a0f2c156833715b9096e12b80410df61fb412d82b90b0a37aa15cc04104ae1bec812425b84ae010437d90251216095c4db89450cc20af4179896900821bec3f683790aa60ae44d28deb0ad626b41d284eb007e4f943cf87a1108a20fc69488710a1224cc2f285af04b618aa15cc25700821bec3f685771bd5095e17d8257132e21a44c19249080225143368fd514da154c15c897a8803095c4cb88691306199417d8fd514da154c4bb82b98ade01044d986890d6225044d089a904fa13ac15c94d9131610043b5883d0db2142215cc41504d5095e12b88c905f61ab415c43bb92e221a44b642b985f60b547ea85530ad2160c4ba88fd249224e415c819912e20eec3d281bd046e307a1ddc84b1a522abc49442fb85e62594369895885e7010417986fb0e5223fc1dd86d312f50bce1a6804105e626ec39b8777136e227c4d282fb0aa615542fd8d3085f70bcc4dd80410e6e0d344db82c3113e2694462877706f20bec2ff88a31262212c3d283a30b0a34846a642fb85e626ec020873705f626dc46e898d26022554226844911aa261405d82f91289228e3bb85e50bfe17e44988d31033621ba44fc041069a1cdc462873700820d343bb8379207d1cde179873712f615ec8a1473785e61cdc4d94869803a276442988c320d51cde17987370b0225ea39bc2f310d625ec7e68575803e063a193c58122990bce020890f0e6e0bcc44f8997186618ec82d857485e71cdc469890f114621a446c86d305e625f446e8c330c761abc364953720b623f44b68973119625bc4a48975057e066433280cf0d1a100413f832728992366924830f128121a602086712a6e095c1dd898311a22374434473791a6243c02088d911c2228c474873707761b4c4be4737879a0f1446e85b3281e1cdc357890111ea158c12b860a92030f148a186d30ade542247ac5e512ee23f44b6897312de25242fc8665080209fc0f2897491d33f344be87370c76416c4bb48e1932e53b42bac8e911c2264412bc57504ad23a64cb858112e1238627d801f2739228e1bc837b0ce6230c45184328aeb17242ba48c386f20dec25288c291b300641e2808e91a7010439688e111b2057c46948d9823a010447082fb11fe240439688d902b623d2470c11d003a23844ec9249018d238608e801d188523661a48b188e6f0d24a834229889625ba027c737009e08a408e801d018e276405f4737a492013a132c8d912bd013e13288e900821cdc4b4804f06f223843bb48e984520474020873705f623fc4808ffd0452010439b89190e5a23a248cc2fd12a924061e5801d023216cc08a48ff91fe1cb439589ba8e6f1cdc48c804f120208a41328041003a04741e581190da20de448d894712ca098408e83bf06f2249403c8211038a04847368e5b07c64d8c45b492586f204ac0908df092370a0c33d8fb50e560bf44ab4919845204741328041003a031c33c89190946257c46c89970d221af40329122923308a408e801d018e243633c837906f610ca39bc229023a00744cc87370946031c114826512ce013c47489018cf641e2474c2fd12a5239e1be83792a8508a60208357045115d61be83790ce215d429848d9933a1cac4cc48c992e61b4e1bc85810745161e22788c884530994027804106f21b4c4b488e104ca08a4020877711b249242c348d9803e5382369c8d90da60994473422991b21b4c132822911cf12ac4af422984ca013c020837d06f2239c3bb86710451239e132804f008225a41bc88e18db20982114c2290a612366132804f11b2238437a896891c3010402783791d2d161e020801f045225642c3818e91bb0dec48d48d986ae0102461c67308651cde02786f48da71b4c27388e08da7099446c804100320f1445188c311ca1cac47088e911c61cdc36948c391c2099446c88a32aae230425188dd07960efc1bd8ce5053e435c22588de914701041e583bf003a239c25b872d11ca276462148698896262a3f6c9b1136a1c9c4d94525963652a4756426586d2099429287ed123e228c497886905920d9c19b81e912a1228e132836904b222e23f6c36904ca1fb243ec01f05aa51ea434c1d72ad1210e19c946a84cb099442187ad84de0da2132c04f06d20de4132826f0f59210e1df807704ca0da22d9c4cd200d14961bc85b306d20efc292826500ee013c3d6c2cb114517ee1be89ae8b6722e4292d439009e1494137862e8a4b013c1b48379123e0b2c04b852485970814a5b4295923e26842d989b2849b2b544d041db93322674393899a809f243402741cb8a4217620dfc8d1089e260a027c1db037e45b40ed8295042e072c027824d0b5e06244b0850b10861e943d6892711560b2c4b38aad007e0262165c3cd0596) (q (ReplayFast.packedGroup 6 0x266a3a2c3cb077e199e05e84b5117d012e0df804106f62ae403988eb0cce22fc3a289b711aa11344c688dd088213740254745837e2ae43a289b1037e01cc1bd8667117e019426e84410e8a23ac42546678e8a250402080d10e8a1d54333826310f9199e02081bf157201cc1bc83a30e8a1d5403287250cce154c18b83150fda0af4a1f47ed81a201041e683bf11ca24840d6806b0bb22a723aac9b30e8b0344284c26f183d06fe3aa81bf00821fb4284874500c91fb647580728eab1d540df45098a1226da3aac33d05aa1d041b347458e8a1fb20cfc19f0c1519d606883cd077e09bc13185de8573007479e80c4837f0ae4020804b0eae01cc4758759037e26c2284c50913090ae603980d111ce0ae43f644ab853e455215cc04100961d5416a80d1003e00748eb80c50cea228c3a382b906c609a4131818c89430df4424903704990a8e250899884cb15ec039409780aa09a40f3404181a20de400e80731196025c15184ab008209944cb8581064e0e9c43588a88957025c25589968e8f0df41bc857b0a611b0e14286c311ed1a1e22d83e5199d12ae039837909560e922c3c89b0ab6155c4d5456d8cee161a255c073012e0344029874709550a8e2b6823706d2234c34382a30cf63a7a343c9d70adb15b4343836911a63a7c041468780e60de447a467b853215b411b83628957232c3e040c19182239422688de812f01cc00e88eb0c9e030406888ff28be025c03584ab0276200c3a681830cf60a0c1e58189049a1a1c74f909f2b56053c27048e99c76003c71246878d0e4e346a38d2325563252401c8ff00e6517c04b864f11d6232c068801d008203048149439100522f645e80d0812f007404b807311d6193c06048bd8b0a3c6a2c3c37d06f223a204bc8ff00e623ac05e94eb0ea21d242c394eb0e921d3447f811d00e60de404b84c70749025e141807301a20f341df83791d3e177427d92750a42061c1d388bd19260d4c04b8ce091ff23b4255807311d6007448680c48b0f256c2c3896691fb03441bc83a3074a01542c548f78d1e19bc89148f580220e92185d173128e0c2c49a48ed80e60074466c8eb017d232e0398379119623341538299208e23aca6b865509461dda475c0d111cf0de447048cb80e603441bc88cb11c3014c1d248cb8d221af41dd826a9173450c03946338a4218ca458c8e72ad122be3ac87d090ab0b9448942a3855a0a8c74f470585460ae2369c12f18050eee1be837b11c10c4e1bc837b10a908a633b8fb480e725c40398976835b0de41bd867d0e0901ce0d680730c9e25ea039c01f00320074032875912b20c3c49c80bd062601ca0d6c1ad12f225b4224844f227906b61bd8753077601944bd95571f4e232c14f90d70451034645c86d301a222c445740d181a206b2458c8b906f20e8c00c83a52916536445848e98b8a15dc298457386fa15ca470c2830cf6195a185c30b1225236635e866f240d22ee919895091670b9472f48b1917622cc45844a18fda25fca6c84a091af19742aa869c91a70a84156836281a30344327c37906f6193a466c6791f6922f61be837b1e8a093434988ab0cee4002455c37d113a1522369c6d3115d17ae4da85eb1351229e15882a51d3d226e4d18559133d15ae1bc856b07451b261bc861f074503460d680d111721d6445588bd0d9200648a2805906260c3c453889a91933b1475985371d9109461bc82511d5523164848555120522fe1bc837b0d0210ca45aceb51cc2131476648a3879a0efc2ec81890bbd04260cc8108913f020c701489d879a00641e2801d110b408c609860690fb247c18a894090d31a3c348875c90970cc44c54849936226a42aa89a0907f020c77e46c98d9222e22b9c1a30ae61532402c29f055e079a3f6c97f119a113c4cc4767930e1d9c4bf47d18eaa1d0c3e0c79d0eef23343bb89868f3b0f2c1bd83c50882135e86b80e109ad199e333865b12851dde22689988ecf112c46646c98d922c2a39bc5eb27b11b262c288ae85e70bcc03289688097019402589ba8d630f3c83f42b9867a0ae2319c5a70c651ab60fe8d968ca70dcc329468991d62012343c68f152919b61ee951a8ccb0c4456f466187d2589a2fdc0270709160e01e8cfc8ad308c467b44cb8ada281a032c6d100c910069b0888486cb05543ce42fb9f2e1f0213ec03d0ecd095e26e8a6281971a3c06541db825e56f2068c8bd00cb034403289970b0609bc0d6c01f0032007445a406585f603440ed82d3155e09f45978019003e0de41d1856b035a0e9402984e506f6511c032804b117e1a4419e84cd006e0ad20edc04b01a2076c17d85690b05076e00c81db027a0f1406882fb04fa0d9412b808e86cb3f4c1bc801906c9076e13e82fb01a20de400c81db1fa60da41b2c26f06c9076e0ed804b11ee053c27241db85f6076c068804b080226e446b88f7067615a482a8157099611344c7458386d203422b4c26f117d100613e82fb01a20de400c8fd306d209bc02c83a7113a186ca0742fb84fa0de41d282fb11a209f402988b885f70bec02589b511ba4072198c44d11a10bee0ed89b084fb25dc06887ad115d095e82c829d067a3b520edc0d100960b540ed86d312fa416413788ae83b703444bb8fcd10f9034617d82f312be1394179896712be076c49b82bd04fa012c4b584c9099a257447680d1060a) (ReplayFast.packedGroup 6 0xd4c21a8439063240ac0608ef905be04f426e95aa837f07040c4807301a20de447e83a50d26014c0df806b039626c446888e3089a05644c58d4111e506fe020804f01a20de40df8e15039607b41f28eed09ba0044a2c8eeb025a238a0f6c3c907ed06fe1f1807301a2014c02583f7100e1fbc0df839683970a0c1e583bf05460b0c33341c183f6012c039804106f23bc477e83e3074a042470f81c10736000483841c186f201049e38ef082130244068409780820de42508f12809701041bc85330212012c04b826103823c4c0f68229012e0424020837904c2247a04bc1cb009608a40398041009e1c941e683bf06f2025c1288921124608e42ef81870cb615dc47c83a703320b1ca77803f2bf5094604b81cb0082013c1bc82650c2a188c30f85c91e2a094477d8041079a0de49e6880921ce3ebc33684bf1c39099602588a30397012c14185330082013c1bc8265012e3a7c681861f0a42072c11c426580960424114853300820de413081c11e26247c0f6c1890397060c2c5404b821208a402080d106f223b40e581ed009601ac0998e771fda21520f6c1cb11fe14cc020804f01a20f341bc83c50dd61b9c14c82411d3e3ed45fe8d0f258607b433d424186f209020f6c25911a5072e476811d0452010402780d106f20994035804b012e072c30f8efb1dde534c70e41cb81a223b4132806b0096025c0398041009e0f341df837d06f200742ec81cb1a02340c0f68053018a19f40d690b122461d6c75581df0e161c3478a8f0d222239d495c853083db0de41d4807283970efc1e681ca809723b408e8109045214cc039804101a20de400e82611a0e342c0e08e1f1e260af42c581ed1b66014c062867d035a0c4c891804b0eed07b6299810906f201040e08f1304c208a4476811d057a162c7788d0b1a0e01cc027802303da3c5c1f590711df90af61bc80411de201cc06881af00aa36cc017802320ca29da132c2290082013c3928921122209940e087bf2611099603983cd077e177c45e9568838301041bc810904c208a42b688a5030a247a04bc56d045214cc0398097117a17246ed40978ada025c0c288a483370f341df86790cfa1762084c07306f2066c81f8533033626c4114891f03120614452890703322504020804f0e4a4c2443f87a310f2222c42282bd09f604240e08237007e0edc36885bd10b61ea4219896504ca0be445d44338a6601040278725069a1cec12289b50bd61cdc31a853e876f250406889b3062e238c0358098850b4124039419b850a0de403983a50082013c0cd8619086603442b68379076e161c2bf880921ce078c0488e02876f01cc0688053086608a41db85af01a202441a987e6876f0104457804e833710cc03988bd0ada16bc114853300820de475583b71df618a42f2819b2c5910ce03988bd01a2007c48b42858a660a12198c0731e360342161c041009e0de41bd8679066210ca120c6550545074602083cd06f20f145fe8d0e833715b40cd87051211066e020804f0e4a066c4b0824111f5066e0cd8041009e1c9411e82c31206235c0e8886e8b0f010402783791df61894752457f80820de49e683f907c63bca1dbc041009e1d0c068826f069a16bc1e68379078a3bbc3148efb1d5618441f1821b29a10a1647e8072845308a42b681fb047214cc0208379050a15fc2c5820503ae0eda2bfc22903f601cc00f88bd031915b629980731092161c45e88c4850b07ec039804106f2007c789820b1d5653a41d342398082013c1e683bf06f217842ee8a070c2a187c74f8ceb1a0508a60fd80730082013c1e683bf045208e41148285035e07ec0398041009e0de41bd856d0dc222948e185210673340ca4c42398d92177a114c22903f61d544d8422983f60a140d7956923861d543a281990082013c39282c704721e94440869d0cbe196c19c8229130602ec32787c0867307ec0208379130a22fc9d782ca847307ec0d788b10eaa06f411c823722ca24bc4b283391e790a160fd82850afe1d5603988bd0aee22c22bfc07301a2241c2bf8f1a850b0a140fd80730082013c1e683bf06f20a642ef89070afe34046818e9e853301cc02086c9009d0a160fd80730082013c3a286c9012f154c020804f079a0efc1be837b114a177c33b8187012e227439d8ffb0615025e020804f114e154c03980d119d63a7c1428299012e0c2a3a2c55303f601cc06883791bda22c2382c23d12cd099613289648cf717ac497453180820f341df837d06f23bec7868f050a620ff42ef8217192620240fd8c7c86631b8c89141bf866226c2025c041009e0dec1e2844121ae038438690f8808301041df83cd037e012c2ec8073098e412225ac24f2bf10bce1f1943c84cb08f4497404b86f201cc1d1804100960bcc312861f010506fe45c81bf0aee01ca0dfc8b9037e0994020804b05e601cc3b289b111d6237442541bf9172010402582f304ca1d72084c907021226a2032ce13100d012e0df875500ca01cc02588eb0fa106fe020804b00e606fc00e8745119a0efc1e68041037e12d433e85d900961d1400f819101a2098ca2c44b5808206fc025875500ca1c143ad833d0d220f2c1df837906f610cc25a80b90cf6448c38684410eed1c163aa8065009606fc02083cd07960efc1bc837b0d1e19cc3a08705086612d409a867b2292448a3aac0410096))) (q (ReplayFast.packedGroup 6 0x125a2c3c01923b915fe00c887482a300640a8419d803206722bdc019285915de00c95268aeb00646b74573803249fa2b6c019139115ae00c92a08acf0064adc453f8032532a298c0190c01148e00c86c08a3b00649e8451380324aca25fc019269112de00c8fac85df006417744b5803241f2258c0191f0d0f4600c83d0894300647c8449580323dea010c019004110ce1d081dd00be149c1c883cd817645021e5d05f07e64c6c7cf88b708b213ec3689433092a458a1e2c70f09c10efe9e688090777439c7d784be876f106c1c040818032532c04090ee8753283c4e5437d80fe56aa127d18b049e0eaa1bdc35516650de610b8a4886df0884002931286db2d1c0358ac68663006401a934925cd0cb636682f6862708842cb93cd110e202482f8faf21560cb2185c7af277d0b1e00c839307a60fcc86a838d0a3630d424a8fb28587149c13b42c19d422d9a153c59d08c20b943c68652849f186c7eb907b275e462c2b2824f26f60a9a15ec6d929ba21da15cc69326f501de1f980930c362bec03b83c317f905062d1862107e622245fe854302810a9e30d91f107b604e47eb907b231610b412785230a26159430482a7225e12dc35e87390de10a9e2588d69235a506c89742a5a512136a151c70f22310a669629052837f06fc66d4295842208bc04983f304e90a2e012803f1012201c3f287ef070a54ec1d2919e850b0f7410a8621080e075c8fd836c850711bc9d9426b8092039c133d3af085a04e49a9907a84cb13ac201947e84b321dc5018809100e417c7d787ef0402166445b8f9f263651fc9fa86b30cc613ac42042518db222da126c52d0bb50906a1593f10cd2065200ec01907aa48045b5822f07e622246b78d2d0d82402c97882af053a0aa423e801c847b04c48b542398aca0e320a0c0190b460fcc1ec8141246908a636f85b90e024d8a0e8c2c11f41072e1fc81c19012417c5fc41bf87e6184c2d189e5045e084c0eb860d04e61af439d9012835b06340c981750d02195a0d5c01920ed069e0d185672015057e2d292571821056e4e0815d02b6297a084c6df025e057c0fd810914de430a0cdc0912c01057e36f90df09b2047424784610266398a084c1fb1d8613ecaaa84150dbe04bc3808d6c81a31c9427240c181063aa204bc7290e562942039c3d92225013e9b783fe809700640d381ab0041010600c90a1198a1c7a00fd41120162c0a00ec15720a5006600e80730082013c1e683bf06f20dec00f804b0ea60e8c2bd85d9012e12ec220801922be3bc200cc0970082013c00e804b0ea60f3439f83c500e60de41d1856f0c0e0dbc00c84391de63ba44da84bd229d025e020804f003a012c3a980730eae23ac4688097118625940af88e2812f025c020804f003a012c3a9807311d623442258982812f0104027801d00961d4c1e6873f078a01cc1bc83a30ade181c1df801f0af6176482480191de23c3c78b8efd07d6137408483f71e0e387c4048807025a439c3f7963300c50066020804f003a012c3a983cd0e7e0f14039837901a20e8c2b786070d3e15ec00f868f07960dec00c8295012e350486b82a7055e448c36784b5011d025e00e804b0082013c3a9898a8097007403988b90b02265a00fc01d00e60104027874b0cde007c2f19493003a01cc020804f0e921cd43ce868f01a20de416188e10ecd007e00e866f0d861a3c0398041009e1d1c37085d307760c2a00ec073079a0efc1bc801f012e007402585d90aca0e8a025c01d003e0104027837d0c2a187c2a4401d812e007400f80730082013c02586c90ec9012e00f80730082013c364804b00e623ac46789ab003a025c020804f0eba23742268988812f012c04b89930096025c4d5801f0082013c1bc864f140e260474f86950892262204bc01f0082013c1bc8693140e3a7a00ec01f0082013c00e87510dd60304349809681830104027801d0e76007c37587510e9e034406082590cf609040e88e9e81830104027801d003e1bac3a888d3012f090474f401d803e010402783cd077e025c3a185df0bb206b400e81851e89007604b83bf079a007c020804f0e86176445180c1067a1a4433a837d003200742a48c130e160a940cd41ad812e0efc1e6801f0082013c3a185d91146030419e86910cea0df41bc8d01035a1524385819ba246066c88f82b8835b007c020804f012e1d0c451833d0cea012c1be837b135a24fc182911f129e3fec0cd82b88183007c025807306fa0dec28e85651ff626b449f8305129d025e03988eb003e010402780971146187c45c4097803e010402783cd077e007413588b90c3e17643ad81ad017d007e03980970ad601041bc809701a2012c00f891d04ce03047518ea507c6280c1fc8d99100e1fbc1cd800101224d7470140c18096025c020804f01821d644c940c18096025c03988bd120a258c11e892d0096258c03988eb119e034403f815d11e1007e03988bd003e07ec3aa818c812f012c03980970ae626a204bc097009601cc0df80c11229025e0608041009e0df41bc83311162093404b81c11a0655a414a854911561c2c1dd41c1809626a2060c07306f20e8c068804b050a01540608575037f15944d440c1837e0de40208073074a3ba402581fb0212385c87287790fde0044752877f05c61e043ee8cf303960344029828b009e0f2c02383970256) (q (ReplayFast.packedGroup 6 0xd421948b987e20f8c925920d1b06105400783f70132202459695e7169e35c2458c6b100da10241f8804d10ee202459686ff001e0f8c43b88070fde4fd421a881121a6203c8458809165a22c4a618e0e916300fc04c83f1241a1054af3812f091a116462988328dff329472b920d082a10a421895e724ca37fc23d92568d6301b435886ff115f3884007873d1c051bfe03686ff08111efe35d8e0c8dff1bfc007887710121bfc407908b165a1efc01a9403106622960a78423014629c401081732bf120ce35d8dee8f7f21dc37f880f21161aec6b946ff90ee201c3f78809165a0fc41f1867b88364fccaf380011bfe0e640a7847b0cf51ac643b880f211605e4710800f0d76380a340c59d26b51026722800f1c120a161f188aa80db01b414283d708121a0435883e306e6003c008859910ee2024a8a935b1b291ac62d784bb07c6020c1fb8809165a2b843ad8d990f7e118472d468188120a141eb806d0626003c0088dd88b6b3dac4228f0488130a141eb806d0b5e0f8c20488771012201c4058b2d0fca1fbc8318ae10eb61184269800f0e0a545473c44d38106545472d440987ae0f8c0bc939b07ee3c240028809001e3ebc3a18ea6862716bc0418ea71e12082c189428580da4c0c2698285081237547b58ecf00ba07ec189440987c6072a142d303007e21dc4048b2d20be0a142048f8509f6163e36f85b50eb5102601f8f6b1d9e165c1c784fb04164d9a142d3030b5e0a142048f0489a70f8c26985271932447420a83f710122cb47d7868101fa3764981858f1b3d1a061f183f71022434c4048faf165a1054078939b000a03f498195150d021d0c73082e510651a0676982e71d35134e1f183f710123ebc98185af050a2294204c5af050a0f8c1b995150812523c5708e5a88132b847574285810631b47e4406d87e20f8c142806d117622e407f8409117e378c76f83f726ae01744078811023a07ec84590d30f451026142806d117622e407f803f01e20eac90c94691ed2105437f406d850a0fc41f1806d08120f741eb88b107ee36cc408809125f643d401a90d31cee04f48f08123254510261f883e309a6149c07f8c9921e2447420a84091bae0fdc4048b2d2bce05446c94409882a0fc4026821724e204744578d6d0da219b4a38956f0b4e187c2c284e7032642ec3588681081122be6ec8d9f07fe20247d7858faa2a1ab46c744d387c622bc6d98f171e0e4bec1fb93231ced01b601f84d307ba0f5c4588261074a28aca8a806d1cee048c56344d381e2163c29380ff223a105426985910dff21dc4048811165a434caf395151f3a50c473345919eda3b441ff880910163ebc83191510b3a088400286fe89a7149c88e8415042e49c408e83ff01e20fc41f18807101620443f790631036434c9fa953b0092115c0b184350a6606bc34b813d072a162c047861f09ce134a2c7c0f1007e0e942c782611e2e003c7568a0317b6510c29981af0b22163453683531769163e01f83a5042e148443b880710161fbc831953b009214cc0d7858d0b1e064c30f9248917f3f8c90c8091075522f67898c8d1b6122ee1ee83d71e2522e61f88f151e0a21dc4048ce308c2054473a48b187ba0f5c78348af87c63f8c04880931b6a3664455c72f07f522a65969271023a4d6c2308595091e229e368866c914b3c2475395150d5a39c2142cc91050a05e443b8dd51012106c59695e72a2a3642142cc9106fe0fc40bc88770e6e202440783dd050a1484596908b1146054444e46c98d92020a451d271023a0ee42ca866d0da2123c2ce8dd8913b3ebc1f1837311364d6c6ec86ad1b3d226e6ca86bb1b0d226611b8704911f15b4263488b8ada3602315c4dd0c550dbe1f183f710123ebc1b7939a910352fc2f6487f87b239343308dff03863afc612487d9ca6492c7104879908a395a1e5c3f907962022080c7871f5e040243ac6f9010521be2d1921a90ab1394401943915c62ec4029815a90973fbca8c4849a2b236ba3e4cc2922b2364c26287c91bbd211600780828e6f131c39b4841801e15e478b47378e6e020a3fec7fd2315200e1a9835703751ff692d83aa8fdb0f6c376c46f07e20f422e1c5c30dd91f9e54c90848fa330846be47cb8dbe0fdc4048b2d20be1f2a3e0d3e929111efe00887a5a5f63aa23d1c091006a3a1c87a821b027a090c8a581628f3b0dcc1f183fb184220223bbc6df07ae51a486a841509f6425c07e4767845e0ae23adc6df21e51a2e345868d072d1d6620a80fc8eab028c289c88f0a251d3e7d787428e8f0fbc9b090ba8e8b55546a491b885cf0d4c173474384424c4a361c3a50d851cde0078de88e1b16843fe4705805e0094617953b008630741c246c9801e3db2329c4150ca51b0e4059063005e00949268809100e1f943f78385233e0e6a360c3ef0a46195210ac3dd042a024c03b93708d3b0f542ba8459249634b42b9911d113245f233ec12f239912e617a842285e7168c1bf83e3074a026451284e109ce0fbc38786150c0e14cc25c82f28cf7354c21146758c3e28aa333c1791af5197e273836906a62ec232dc6db1bcd19561f78bfd1f620f42329c6d11ad9193e29982f2835b0f4c109920d0a5a10949bf85e10dca06b231ac5230901189683d860189f626fa2f5c60d00fe423a00cc0191485178e00c8eca8b8300642e044978032) (ReplayFast.packedGroup 6 0xf8c404931b0b32417c7cf88b704021b74242825884b736bca8a8d8884b3201c3f788090fca3ebca9d948304c903e6036825907ae0f8c1b9804d01f235641f993031d9e0fe4404905f26363e7c22c84fb07a216a42d5874481f313b464c85270a2a013412d80fb0b320ce415982a1055a336462388d301f23fa4078835305ca29d219cd555085235241f983d707c60dcc8a383d108b24df212dc3f307ae0f8c1b9825b0266028c1fb880926361164289425b87ae363c65e802f0e8a32ac2f18e9484b309647828c9102f2375212cc06d009a09640ee804d192233ec1f9856901224c5c97342598b1e17941f1837304b633e467a8dad04b23a9a120c8771016418c40387ef10121f940178705004a520ca9d838500861084342406d809a01b41f183f304820f5c07f83390b6a35ac76f84091bc6177e048931700ba42dc19845b587ae15d4938920d08b20474650433987e6149c1f183f710122cb428a91fb2aaa1054af383d7025e1234601845907a216ac1eb87451ace05446604241809a01b42da8241007e324445e42418bca0f8c02683a707ee2024403880b0fca1fbc8318241042a3c4c2c88de284830f8c1fb8809165a142c1ee85a30aea3f8c10b927108b2047424786d10cda177ca0f811d07c60fdc4048b2d0aea116424788070fde179402687ad0cb6200c5d8953b09c609042f18477067116d61f9804d23f615a42c780830a16342c048931703ba4b9a2c7c21100ed142e0418ead1b661026a63887680db01b4204809119323f8c7b4440980da10246458f68881347ec28a85272aaa35741eb83f31a9210a43a291470bc60f447b2847f098a3a62036c40907ba085c02e806c88133c1c7b48d5d050a31b41088afa80db47ec0368dd4850b020c78341e58b1e04263fb80fc80db05e4782406586e601b40328109050a10240f2850b001e4f3440392d90b5e392445d8d7c8a1716bc4658e5283cb0f8c1b981e5001e165ca038ae11c1510262d783e306e622e44228e1b08b654ba142c10900da0194142837f0812142c2f38e491c96492c6be450b9cae21f46c14409850a01b403283e3005e21dc403880b0fde206c9fa953b0a661024007853b0c0a142a27bcc9309ed142e01f80990d1a0dfc0268e491c96323c6448527241a1054214843109c2499451d8a3701e210dc4de861f0a16115c32b8e4f107a1a64357876a881318147264285821201b40328409001e179c1428e0a88130f8c7268e2110ee201c3f7835186a24fca1b7c8791c3d0426036840900cb0f8c1b780650b6a1ac49e688070212116c3fd8caa8d630dbc03285b50d621e747b88c991bc11ac643b88070fde0f8ca81810981fe2b8408445b58b5e0f8c1b985b50e9e003c9e688450d62201a3a7c3e306e61d3c22d931b29811d3e7888c911bc116d62d783e306e621dc40385b5001e2114358d2d915c23aa22dac8771016418c40387ef10121f942d783e306e616446108f108b232264041406586de019407f85b50d62164445f8f6f0bcf0ffc22d8d148b230f8c1b98c990b22377c2f394068b2313842c846b18b6a019407f86b1117e3dd2358cc9909c216446f445b580ca03fc1b78373007e21dc40385b50d62218496c8f6e8d6321dc40387ef101e422c07f84e10b22540c35d8ed88b6b21dc40387ef007e16d44308f748b6b13842c895031ee5164602688c280cb0dbc2c885b50d6222f4648887700ca3772358c591001e1ac439b8db304c2066a358cfe324e2148404888771012203c596908b114604cc44e45b586e621dc40386b10b6a4b640bc8f0c8d630dcc42292d91e1d16d61f1887710122cb41b992710a42047445485b527a61b443368595280d16d60bc81331ce516462c886b11fc616d40488de48d631cdc78b45b587c60dcc7f192710a42024443b8809026622a46ca459182c21642120c02507c64de40cc82408b2305e4788436f86de164407f85b50d621d3c7678c991b3d1d3e3a78f630e5e0ff23a7cc991ba60ffc364ccab1012002c3a746b18b6a0a140b08ecc8b6b3dac7b38c9902c237622c8c36f0b5e16d42c8800f108a3c0c1fe8809101e201c43287ef0d6236b4048803523c2092c8f546b19d4e0f8c1b993f504424c6c25e919c8b233c24648808310ee376411b8809100e22c4405436f86de3da41ee8fe3012237540bc87f31e090dbe1b7800f009a16443588c9909c2230c6eb46b1801e0f8c3648fe3012222ac6cf4591801e013435884e10b22230e93882170a4e0f5c88e90f11a9210a405e81930b0a17742ed92630b4e42bc46992c28d63003c3649271119a04cc46186b0919b05e475348c382f2328c78146c98d923c1a358c1791ce10dbe7b68f671fc649c40488dd902f23c2490684e129f203c421c80b9150d01b61f1806d0d620dbc4618e53008a2b8470648c386de1ac403688c302ca2332467cae11ae523362d781e51197360c00888ba918b04f465841e5993e0f8c1b988771012201c4058b2d0fde418c9fa953b01e210dc024931b0dbe04bc07e820508be29bc20e81e4918716bc1f188b9108a0114460cae11c0522e671088770106131c4048807101608dc6c188b18fca1fbc831870486df1ac42d7806d1c82391442280451c320dbc45d8d7a86df01141b78e088d6301b41f184090d6222c445c8e53001e22ac70648b99172395c6c0800f1177)))) (q (q (ReplayFast.packedGroup 6 0xdb4a148dd6890f121c030800906da11b41bf83a707c60fdc40487e5076e13da245d05f091513de030800907c60fdc40387ef1f5603e439b44eb9abe4d1a245c5992a8e4c6a1dbc503076d121e041836d88da121c235836c85470fbc151436d80c200241bf83a728520f8c6cf83f906a6203c84592711fc6085c08e81fd0d760db45988dd90c2a1eb2243c46b00c200241f183f71012203c8458b2d1f5611b41bf83a724e204cc2438b7b1135121e08e83dd042e15d422c848f0da2507c1b4880309ce2ec2236c0610aa600221a8c3fd100e1fbc1f1835088a70f8c36144458dae3fd2219c46108d9100e36f93252bd50f3629385150e890e7e23c83d086cb580c73c42a782520a9a0ccc009033202641d2867506570da44018a1285e705e47104199a54e06620dac3f1175d066637c8c8310ee056640387ef1012417c04183db02b23ab46cc85992a06081409c85b91d520af436884450375056604183db00ca01b6040930c80cb0d4c40890d3101e422c1ba8db51cf203c4173400980ca01b40da8199001200440ac42418c3a3e3a0acc2411c1a09041f1815915c239420acc3e307ee202c40d88071042202459683f30482325402685a3241a1a7492b84151c92116421c8c032a720564229424180220902132d24b0865090629381dd07420e4401a805f24960f32004c199036a019403680091c3a21dc40387ef10122cb41f183f308364fccaf380011bf60e6430284351c92056e211847b029e4a4a01bc4e706d2200c50b400987c60fdc00480110b5e0f8c04188c08013004401b8c93001100de2638e1e8013002427088070fde0f8c02680370002056c299839710ce07e621c8e1a82b715a41f981dd0c264e342d1858d0b16182c5b3902f15e6419c0ef92e72bfe176402983c12b563f940ad8a0f152100de0ee856907e6184c9c685a307c601341cc839b086a14cc2c5860b16ce40bc57981df25ce57fca3885d9006e0f0415a95ab0d462152004c81121a6201c3f788091f5e1e1c1f181f90016000400493f31c0607f4a5193a9027a37c45389529084507e60ee856907de184c9c685a307c601341cc839b086a14cc2c5860b16ce23641b2870f0bb2139c65d4199836a019403685e507c60dcc0cc8d7f07e621dc40488070fde4fd421a81f91c3a13dc72882411c1a08bc2cc931b280a4d6c22c8e491bf6053c94991348483099443b41f990ee202c83188070fde20243f282410b5e16420ccc3e307ee019403681b503f20bcc40387ef10122cb41f1837307e60664117832b0a6654ec2cc931b280a4d6c22c8d7d1ae2053c89a8f890052354c1cf432b8a4e42d41e1875922390666032806d036a07e417983e30132233c032806d036a201c3f7953b1016418c1f193f5080614cc34685271022434c40d880906e609946308b21097603c421d8049035e06642c5869708ae166498d848726b644840b1832b057e1e3a132c5e504c9100e293837f0bca18642738a25146e16042c284eb147a278c32e840310e10bce4059063100e1fbc40483e306e60bcc30d822f091616649ad94051ae235f40a791351f12077c014864f0c11122e117861b0b5e1f942f283e306e654ec2c88533216a18242cc85ab26b650146f88e1b226a1c6417a42f38b5e17940418e0304ca35d20fcc80b1036201c3f781b500ca01b42f282f30c36075c0df8d812a7609042998e1f216a149c0fc42f39022434c4059063100e1fbc4048b2d036a019403683e3009a026417985270916360464e8e0f27ea54ec21a853301e2540c0248e4b035e4cbc2c486190e1e162c30486a32595162672c84e728f22e5c551448b87e6168c309920d1276495c20a86d109150bce032806d05e612260418e1e85e7019403681b509120bcc6ba448980ca184c0368c9301320fcc40387ef2a7614cc5b383a5144a162439f8aa6836b01940368e41036a00440ee80351c12163c72180831c32149c1d0839100be1054073820107fe0044704880b1036122472386190b261a5c22b44899022434c407908b2a9a1224ab1458f9c820f8c64983f7002238240fe83530ad21454276881121a6203c84588091f5e00447048035190e0134051802102da144c49e821b2a9a07c472382df253e046c37394148a27028c09e913702ce047496f44ed9022434c4038e0903fa37dc50782e52bde44a4244c13d04b7086c49e41b580ca01b472083e3009a35ec12d81b50cce38641fb852703ae186c403880b0fde206ca9d8533234a07e62c583c30d2e44740788c0e836b35ec6408c8507c60dcc704887714062024403905f1f5e1fbc9fa939b288610dc21d8005036a521498d88b7262607e427586b30cc6030a12dc3f31c8214546438e430b46184c3338e1903d3483492b9127127501b6026806d002203fc1f1858f074e0fdc40387ef01f308441f993032a322adc1178093078600a44f989ed144a0e6c0f485331416182c308861d0b6501b607c806d04b60f8c1fb880906e612242cc935b280a134c73295151dad134e1f18ae089130f8c1fb8809165a149c3ac955484b703e41f183f7101201b41b9825b0b324c6c9ad9405192212243d28e5a8913202482f88b70402122420444858afe00da204c81121a6203c84583f30f45096e07c806d0bca0dcc1f18599280e0fdc404935b0b5e020c12d82650673134c754426586e6) (q (ReplayFast.packedGroup 6 0xf8c1fb880900ca0dcc0e584d31842382a173c3ab013228920e5c5e507c60fdc40387ef0d162084407908b1012154c03283731c96325c1898e0f08b654e421c845f006600c43e98147072e40f42ca81eb0f9e14cc37d88910c0e1c0c392862e81cb030c1f1806501ca00440e58d8081cb030c00483e307ee202482f8b2d0aa6019419980e50b161f6c6b940e587c60fdc40387ef0d1601941b980e50396383a072c3f7101220448698ae101c907c621195ed035503967d78b2d03e237f4af3841d082e325c7d7845f03e237f49ad859f0ed61f0c1a981fd01ca0b9a199c08320be2cb470f87db1c05030e1f983e307ee202459685a30186495c9068459082a04bc24640c387c60fdc40387ef00ca030c00888891aea14ccb1193f2818700242a983a307c60fdc4048faf00ca030c6ba8e030702138419943819c0607c46f881230cbe04ec30a8ac683e300d40a780a3084607c453840c38012154c1d1806501860e041a88e0a870313842a983a306672f6c30a865e818700241f183f710121f9421083f3100e1fbc345880b1036203c8458b2d00ca0dcc2d984152bce0e0c1c0800109fa0e641cd84350a7215542ab815b18b637bc21d843708ae117c06180f3066516ce20d85b283e3008416f821b03fa05b40f845b397a62f5430a84e689db1c54441435980ca0f8c0e58e1e84b7203c8458e0909da053c1a981fd04b506de0db83590491169e09e825b84b60912282c4650e1910862828421070107ae0db835903d5163e1ec861510dd162e1d592191b0116260088894884b1094906458588de2d721cfc5a7073d142e2d289bc8a131674af444f78c3e51c225ec04b182507ae0f58248895b393c2b68e4688bf117c386449f965e3f344e28a3c88db00446c1442790ee201c3f7880f10ca0f8c29b8597279249a42f684bd0ff510161a48c1a86db137c51d43658cd24ef219cc3e306e620ea18cc20727710c4e3028e4a858f0fcc163826707550bee38c860c852f116c8b883fc850b012c84a4267872614542938b692239098621a828284b306e44e8425784163e7c17284fb27ee109c18c41f787b649c4906852d042e1a2425284ad23c61a3c34888d30bb6168c3af92a70c590746539880306d218b45da41b38b46127c2ba416186a607f48534159a28e0f42067d2150ee903366578f9e810f0e9c4f04065810e04e41ed93c5010e0334614806502720f6c1f180cf07ee201c3f793572a2a3664a818ea8819b021c09c83db278a0334067803f00ca021c0ac88951cb505660ac8065010e03340678139007e048444a83a51d521fb417281d082b30584066c08722b206cc03280cf019a021c83d84fb275e07ec9b440cd810e3f5c0498d9880cb021c7eb83db0102021c032803f112a021c9d781fb019a01940fb8877007e08dc404905f07c60dcc2cc8f9f263622dc33184590d6a10540ac85e50a22096210fc3ab152507de032803f019e03340438895027239dc09082e519463c3c3f683a503a32c3c5554065819e021c1f181b307f2456403240f981f23f5a032c80920be201c04383e306e616647cf931b116e13ec22c907b0d6a3624ac780650db2212412b8db68367021c06680cf22b2021c3e48db281f3462c0298266819f033443a8086819b320c043c0870022021c07f846d06da021c27b80cd074e36b404984551e0e166410293cb057a28ac784861d1e15033600880ff07c60dcc1d3846b07ee201c3f79341001e04cc06680f906c9033610882370996098468582951081021e23680cd019e0f5c45f81b3012200d467f805d26aa04740fd80871da2398443b88b51012525c09e8d64810f01740fd809106a6074443b88871022086c86990c9010d074674c95cb07fe08842048f6c8367033423680cf117e0f5c1c784fb03663b441029368836711b406783d7071e13ec06684f7117e26fc2888dd6829358a41c740cf819a13dc1b68ea702920a1443b880f2116033c6d6960b04364f9c18940cf90ee202c83188070fde203c84588091f5e417c67a8cf907c60dcc0dc894b14064fd402480050a7214d4067859904024c6c45b8f9f262607dc12484050d72198c10f81d082930db40668ea709ee11b49388fe3042e04cc0488e71074e36b417281b903fa2ca45768d451fd103361b6846d07c613dc19c83d7117e03341fb8809100e2cb482f81e50292024402e935503f6399c89d82fb07e63b8a0a4c3e307ee202c8318809165a04bc6d181491cce545467392bd1db105263c3931927510336236836d09ee0ce445f83d710ee204486980cd012233fc204811d0c521614b0040cd917e0f5c1c784fb137e21dc40890d3025e0d4c0b594a3019a04f4407908b101207f435d948d17e206e40d981b70436087c6268c511bd21f3414b8f8920121e4401480e519560522072c12f0fb22cb4af382e501ca0c6219cc3e306e61424285887710123ab42cc940726b60ce2285c3e306e60f749388fe3042e047409980911cb636641fb8461279620246898eaf165a18546d3848e8a130f8c284850b01222b8413096208a1714241f18ae10a1514267f18091042e3f8c1d3835303fa2d1c59885091681161601a809107e24c54a4b8e87027a274c0b180e7157913de030800886db32441b64409a6ae017408e81fb08110db603080092c320db2243c5992bf90db624380610012) (ReplayFast.packedGroup 6 0x5847108a5d01ca020a0b0c5370b2e2204934409d813a00c400480651ca6003caba8e0d063637ea04ec3a300ca0024237803107c60dbc1f881112aea0f641e8859510ee203c4328161013a4fc420a81d082c30194018887710123ebc0028001279238446ff81fd1e31044600782f301c90276710834f1c0500c60048111254e0194026800900620274088816107a60f8c1b98c9502f200441634179809a32541e58e0c82c30f4c64e8e5107e6099a088c161013a002403283e302f204440f58e1d1c360fcc00883fd0b3235d440387ef19d251f46f88533216a0f0c29f41ef9012201c40587e50fde418c2c841eb82220584004806507c60fe4404878703d6186c0eb81ef051607e41f9822f04b61c1c12bd0ef28a64ae20fcc031098d07be1f1817907f2202c83188070fde20243f2905f022208dc04e80310bca019438284c717ee36120f5c111002207ba088c161013a0024026806507c60fe440387ef104207ac70e8c6f1c3615a4a8186611aea37c4051811083d700c40414179806201942448e1f002205e46c0416182c207ac0049575045e0044018806507c60fe4404905f03de186c0fc8a030a66114c12090b50596388c2ca94da83f3417c6b88599040a04846b285b9027a1b6416e41ef813a019470e81791afd07ae0f581618062002403284891c3e00440b0409d813a00440f7825703f10986216912f26ca2f8a12dcd7d144635c212bc895001107e6008803100ca0f8c12b88771012201c82f87ef03f2121c6ba41f99f5607e49fa425780ca0f8c70f8e4b1b023eac1fe41ef813a00440188009009a01940f78a550b2a07c434a8c9d0506081415e8ca683df02740088031001201941f181ef10ee20247d7957504ae0b2c6ba8df11b4a4dda12bca5d282e35c40028c3083eb08149fb41ef813a00440f741f187a60b1a0f7c0310012019470f816182f2222a04ec06502c200241f9809d07a607bc70583fd10121e1c511853f1bdd07be04e816100120f4c43b881121a618941f980310012019472596130a7e37f204ec031010601940b084891c36380c1fe8809101e204482f8faf2116434c0d0960b13a2086c0d7893d027a086481589bf116e0c2427d809d27ed058600481ef00620134032851d0b2a07c40b08e0f18ce21dc5828205101207d488e416180ca00c4004846f04320e4c28e85950bc6154caba842d05ee095c14184dd0d2a12bc3688009009a019443b880920be1f645b681611bf9095e378862f10060da45e78b99060e2cd20f8c1ef001214742ca8031010601941f184891c06149443b89bf1012203c403905f21161fbc2dc89d10db2155c7118261072d07be018800900ca0f4c24481eb90ee203c84588090fb23ebc82f8031001201940418e032aea37c41a989d1024206bc12b403180120f640328031192647fc2c78803009a15b40f581ef028607c40b38793104219820f8c12103df0f642ba84751bf6317c92141eb991e490c724403180120f6402680310c2e06de8ff8b250a5614643728ff880630024032856d006600c41f183f910121e1c03281b7144637ba0dbc3e307f2201c410866100120f642ba845907c60fe4403847108e62084407908b009a019462f949920f6163c6f88e011f5635c401a81fd2a9a086c7c4813d2a7100ce1ec84750ae900c61ec8483009a382c647857508e611c423a94991bf2163c256835d05ee0da41728121155212645ca4009801201941f180330062391400783ff1c12203c432834e8063019401980090aa600c46bd83ab005e1444704822f1956280c71f85330482139c55381eb17b500c60328033190a320400483e306e6004470483ff1012203c4038faf21161fbc0f88e4303de38fc21c8605072e002c018931b290a080428285352626118c28081b7138d07c6004806500660ffc4038821006a0fcc6438553009a168c0f78e3f09c219846fb80a3202e07c41d1920d24ae11fc9d641f197b618540a28e4683df004412d41458aa642cc8309188806700242a9806507c60dcc1fb8809100e202c3f79063103600cc01f93cb28fa0eac0a282f3243203c472b80490aae15642458456828b00241f183f7100e1fbca3e8553007e0eac7d5814503de13845128bdb0c3a07aa0f7c5330b06222411783f30012154c026824109da0d642738a2503d646943a383c30b524eb41c641eb84da2bf42ab855917b229ac5ee414580120f8c1fb88070fde51f42a9803f0756202c831806501320b9c270932f01e201244e1855903dd030e2d186150c0d00ce00483e307ee201c3f7880f10ca154c0328373018603940198629039605147088e0f24d230dc6698b21043632b46f74145801200cc0a241cb8756051e04c8a2a828b0f8c1fb880f10ca20247d7806506e60d3c6c18e57006a166410087d726b639340f88dfe8067019400483e307ee201c3f7831303960f8c1fb88070fde1a2c405881b1042203c432908b101201941b9845f069e327c726845b2a720d446558439280a051c0a28e21006640f40f587cf241a224420a87030d361142189c3e307ee201c3f7880900ca0fc41898e1124d210d4671815b08c237ba189c5af07e20f8c1fb88070fde203c4328809165a0134032834f0dfe19ec71041cb9c222c8493440e5801e11b2061c00907c60fdc404806506e6030c07281cb00221f446c041cb87e6))) (q (ReplayFast.packedGroup 6 0x21ac5e6425786ba44c20a2c5af003a05141f980091e92168c0ff957b1df6495c22c82dc828b16bc00e8615046e168c00483f3028a495c906914d08b2139c0ff82dd1e9e0d7412b42dda41a0b2e20a940a828b00240a281ff051f48c493d8daa828b0e8c30a8009006a07fc273828f028a3d3a147c00905960e8c564828e859755ec780428f89ce4622141c1ff247e1e0484587690486156c2ab855f16c1087e1f985ff04da022a0cec5ff099e29c2087c411004103268f3920c815b1ce49ea407984b64282000cee100024cea00ec0ad0012007403c80110506024c7a59303025e0f5c1d389ed00e2273a03cc0091c723d2c004883f1eb2352c66580431b9a3b1c0dc83d7071e04bc1a98079026603247478fcf05ca06144ee900f13bd01e61eb838f00f2061410f40c980120f5c03581331d1e0b946518f530bc60bdc1d58b2880870f5c1f985de803b02b406482130012007402140c98b460fcc08783dd1fc6085c2ba8091033a03241d3828f17fa17749eb852b0a324464291865711b2102c2068b3c851f18543d68803166109f621c8bbc816305d413e9017031e15dc05880b509d50a2e06287eb09d5085643983f317fa09f410a817d051e00642bb80b1014a028405a84eb0cae4b2c2a38ff0842b063c15e84f514cd043e2d183f3001231fc7038c7b1c6e043c92b92190a5a483443080e5042a5054273832706a638f412bc369266d043e0048e331c6e381c70b810f042a35e401791b4842b00247198e3718f6381c63f85a307e600d40978353042a095c1458873097e0b2c16e818f09ea05cc3058607162e077c39f8735282a2aec1be833085bb006417780b10146205c6fa42cb9e7a0d8c16a82bd831e13d458b428b9c0e0d4c719812f1c7a0da436d8abf179e2f1409d85d70ae6138a12bc00918f631fc2d183f30baa446412d828b04ba010210ac0091c0e0d4c2d18257051621cc15e81d906c6085215ec193051e0d8c59a428b801231fc63d80350b460fcc29585192232096c0ef870f0e1638d4a4c8ca3014a37d425e802109624a7c30581732bfd095e703835306d22cd2087c0091c2e38dc70386151c7a0d540878d790372009412491530669043e70386151c7a0d5471986db07e60da409782570b9e17342ba8ac3179204ec271810f0845095e59c8b3113d640542e58523202601540c94215966201544f540ad815a07ec004801d008600240fd801d045e004471c8093156e4d041d389f3111a29a2021c009046e132c10a8e17002235e4012802f1c660e9c11783f30c2e4d3c44484f5025e095c0c681910bb606bc36886bd2026010cac9876f1c6a2cb49e9425789ea069c805818b009602c456340ad815a095c00481fd1d8d0a0e0048e3884af07ec0cec5a323d20f541f9852d203e178430a85230de502b6004883f00120a0c12b82bb03f60f74a79813300ba168c1f980c9051619b42ee85230c2a42bc809945b032602b40ce884e857707f4752428b89f600941c287e31f2e07f472f8cd504ba288c7614283801207f4703426d87e617fc020834921fd09762ba85e32205007615d85791c722224349801c84b70aa4805902e84af07ec0fe8ec71b3a381c1ee805c844b186c1f983d3046e0e2c0eb8527271a099a093c393046e0e2c29691a7084a084c0eb86210f124792083c78721ce049c08341f987e631242ba41ef84060e9c5a341eb9012439c0e8c203284d06b610385990449031e2b580c68333544c83d4161814215aa004c161025600220b0c00907c60972088c1ff13fd03969068431006a0fcc2d183d50a5a148c37993ad0c2a21cc0ba9017203e12fc05a818e813b137c24f40658a4a4ee2018c1ff259d0026018809d0b120022018c09d00124a9c08880e50b2e019401885af013a00241f18629279a203c40388650fde05847068537084e49a42f68e0b086a1bec23783f109a213747de81bb0d3613bc83d4161822203949e6880920be00245d0809c822301940188e11013a002483d860101cb02740188009009a0194072800f0022329472b91a703ae06b2072c00900ca0f8c072811107fe203c43292a706b6383a088d22900110396004803100ca48a472b409d813a00c403281110b5e03947108e1b001e0ff4364889e81cb16bc018806507c621140418e4d01ca0ff452e81ee822300c403288af0062019404e8111006201941b781d10aa6066443b880f2116058400483d900ca07ac319825710660ce435d8e0a83d721dc40387ef10121f94272880306d22f1450b8bb100a6160453d8bc7089a113ca2e800107050746032816110ee201c3f7880f10ca422c3df83e324d20d3c590416190ee201c4108031001201941f18e4d195621fc0009296813b02742d7803100120194088889f01060ffc40788112116434caba8df102c20e9404c8a250c5628aa0b0d60b118a57ba04ec09d00620194088816082f310bc9644161801200c4032836f07b20fc41cf855307c60fe440788112116434caba819905ee058435d8def05ca05e426e861f175105e6172812110060da40b5881717322e545c884a50b022e4c2278b9a82c338446ff95ef118a572a04ec0310012019404e85af02f2058426e83a30c4e05e4088889f0106388c34d835d17da3f545da41799ca6211470e4161813a0194004846f006221dc407880710ca1fbc2d783e307e2) (q (ReplayFast.packedGroup 6 0x14b424e81f9012d12b62448098893f2f845ef872717b90c1e5ef8b9f060e2d0224ecf271b8a3bd41448f38862b000424484fb0a5a122c0fc83a70b460fcc12d91190082175418a843b003e026485b448b9e4236fc79982891ddd0c562d195532232401c29683a7202107e629683a710d607e42e484e3062907e62b185a3091617540fc448b8a56168caa99119200e121a244c0110426185caa985a30bb6446412d871f0c9a2c941ec9279074e137c7e28fcb08822f4c5ee844917ad121e4358af1069d1036206847188162a1221bcc05086e301a22fc86b1fa2064a22bc86b20ae064a229cc09180e1ca45e2405180a2516a11dc5ff047511461b1911f24410f163b283c50eb91136355875c88773514168819e886f1c9c604442f943a292c3958a4e828317342e581410325109e5cc8b83060a2f3a212c7610eca1c4486c4421804e51ba20cc5a317fa1b9c370923d0656442a11dcbb104762dc2203ca5b0be62b02200c1df29c63fa208bc1170232052c5ba9434812f294c04b8a21143d0f8e5ac8b570e5a2cca1e5c34900810f1e5ac8b23060a2caa1cdc02720810e665178a2d0e4e28c21cbc14d18350e2e6068c2d18161ca45e342ef85de12da08ac0a302290e1e1c38b8d17550e1e1c3830f060a2e521c3cb7d05fe2e021c0c8ef140a0bfc18789f4833f20140cf81e686fb524c0c7801b02e602fc96f9286833f3e340cf436f845e09ca08ad23d02290d6e6048c050e562f121acd0d321110d3e1a78b1f0cca2e141808b9c862b2e245a0831517bd0d46882949f221d0d3e1a68b7f163d0ce61fe942314450cd636682f485bb0b741fe4333874a044a198cca31cd90cae0ef94e305e90c9e2d1861510e64292184c30915f10c4e1a493d486132c4c3948b1483b71b6c0ed8357027a1e2c18f42f390520bcc0918df285ef436ca2542f38e2620a2177c47b211e077c5b9415d82ba295a094c129020b118408242dd90122cb49ac41f38b46182c9a784f50e22161c7c641ef807202a401041bf9f724f4a0dbc5d70283148c809410f828206fa000c001046e038c30b81ef021e0f640db41ef8b46101c1ec81be81c70e2c2654001800247ec641810e803b15d4a1081b280030074000856d0146043c29086130ae60f541f78423029e24f40ad823305ea218c3268fcb0bb6511c86b80c501c6006200ec01d001237d400083ef18f631fc2d18f8b0ada043c0f786130a2a11840f48e17020b4bac999882300062862000c009003a38d4082810f03de14543098c7b18fe168c09783f303d2000470b4105803a002471a80331bea119c0a18c7b1c0e3e2c17281051f2e1e4c69281951c7906061e38a010c1900de1ec85d9070e12ba00ec181006e00740f983d900c200242d185750a3a11d42b381951f16200c1b482dd241a139424e8aba85bb3be4147cca31cdd06060c0837f074600740f9888f0ace0654401836909ca2ec20c0c01d03e6184c3848181248506561ec857508e6163c30a85190a563fe201bc009003a07cc1ec85a30a3a3b0c01993fb1cbd007600485a3003a36741478ea5032a0f6428e8ec3006e3b140198e5f2896047c7584037806e0652147c01d0012367401185a307aa065428e91d91d85065600e80091b3a008ca3981ee806f002400e8cd51896490a00ec01d03de0f6400485a3006e14746e4803327f6363201bc01d03de01840048099006e0dfc0ca9253074e00cc746811f24ea13ec2c7832a832b00bc2d785e50aa608240ca4037803a07bc3fe801d03de0f6400485a3051e3bec868876d0fde540c01b428f99e6281c92140378a3a3be200ec0610012168c241801d0c2602641228c3f187a148428a812d208636ac1ea893b223a4eb43708036848b008c874923e83e707bc0878009249607cc12241818d261a3c0ee818083e701840f781ff05dd07be087800903de47ec71941ef80123b041f981ef1b8e00bc0048d3b1a6e043c30985530b4616bc2f281ff0a2a07a477b8195a84e48b474e90450ef21df40d886690fde418c0ca920f2a7907be1f980091a6a34e469d8d371d82043c2a985af249600d477b80270ad207fc91f87810efe04ac1a9904524ea1ebc1718669083207bc74480a3004205b414781f30436144c047428f8b3e48220f7d23f0efe0b8c3bc88210012198483995ef118a3d1a0a2c5e30ca9043e0a28009003a3b0493c81ee803b0a3c93c828f10c20a3c1ea8145001215d422c85af003a04c410180670efe3edc08782cb2a09043e66a838b021e34b430a8ec325ba06ea147c28f03df185c2d7801d042600440f7428f8b5e00740048131028a410c7524245a59a3a920a2c245028a0392087c79b006a0f542ba851705ba100408740e58b460fcc5fe83d5243214b41d585d90f360392122c5af003a00241228f4918823bea122c5af003a09140ff8009051d091601a81450b460fcc5fe83a30b5e007411b80090ace07fc17b8ef72aee509c3c0908b2166091443982f306c64b2c1a980f501422cc424a805e85ef16bc00e81ff00c20bbe9dc87810efe422c17182ee85bb0f542d183f30aea1e6c5fe91190d8e4ca49798480848b13ec00483f30b463d3c1ae95c3048a06bc2ad821b0116182c27a818d031e50e416e42f390e60fcc30589f7011e285425e42ef846e0d4c2d394a285cf04b49dc87810efe422c171825685bb) (ReplayFast.packedGroup 6 0x742b6852b0a5a14640008195060e3f142738fea832b168c1ee814481570eac00e856d0002168c90c80ab0cda065430b83070132284c1ae8310843f40142ff8aff1c563cfc59d8eb8832b168c055866d0bb6084c0a3417d9e7e3cac36d8bee8157486400e800109f602ac2e3825d187633b468b8025161902ae2958519003a168c0a283dd0baa051c44481a706dd016e513819313da21ac11f8a2d0ab63ae200ec5a3003a18540ca85d907aa0e8c0be801d0b46185402d81950bb20ef44218bfd015600e41098f3d223e286a0bec01d0c2a168c0ca85d907aa0e8c0be419fa86a1a0c0cf417d815600740ca805b0c2a168c43980350bb20ef45fe84bf003a18540ca858f078a02ac01a805f00b6087c0be8576843f02ac01a805f1a12007430a85a3032a17641de8bfd10e6063c0b98350833f405c968403983b200e425f41958156016c00e86150b461464295817f0baa0fcc01a81950aea00845fe91190d8e48f420884808157016c1098217003a18542d180ab030a35140c185d9077a10ec0cf82d90eba077c04c83808157016c1098217003a18542d180ab043e17641de83d510860e9c04c911f1e7a28bc94789f905060224182888d1415087e055805b003a185400085a309f61464296852b0baa0e9c1f981950aea2ff488c848b0d8e48f424084110e822c0c025801e8157016c1098217003a18542d180ab0bb20f540f7c3a7028d061e7158f2b2af63bba055c3f30a5a0e9c02d85d502fe13ec00e861510d200042d191190e1652642ba84110156122c504873f007a007a055c01d0c2a21a42d191190e16526402d818902fe102c2088a09007600f421280c480b7007430a85a3141a176ca0f95a52aa60f7404b8bfd04b61c2ca4c805b015605ec0c38363053a0b2480595f10316182c00b8ee508a201fcad592de830f007430a85db283e168caa98bfd04b6025c38594990156061c0bdc1d902f607bc5ba4187a03e0e8c055801d0c2a176c506803500be0f142958b0882ef12745a340ab8b46007430a901f074e016ca0f83dd028d016e00e86150b46554c5fe85db283e025c385949904b60f74ad28a0d03be016c1b78361045e222462e9053201601ec1578157015612f202dc17b2a46061c2c380a90af656ac05f4051834e222200ec0511906014402d826d20f6007206bc035011228e414f82b301ae161c0bb91ca803b122402d81fb00a2007401a8369043d09b61ec857508e6146429585c91ff1087e000825f00660f642ba832d07c60d542728bc5070e087c435838a813f21ac1d18fd11622286a02dc05107b2122400085a30bc213ec28c852d0a5615d48978c7719da55dc6664051803a323400e84890002168c136803509c60da402883d5241a176410f914d0716027a028c48900a20074136800103f6097c1e5803507c6138c1aa8bc500b6173c10f838a80b721ac02d9007070d115e70281311d690f8e7598e0522023a8a184ce1502623baa141d435017d016e1aa869700b606bcae187bd2116213440787330db60ffc78e405b90d6063c27a84df06122f0c2ab8bc080a309b400e84890002168c2f085db2aca0f5401a80510116086c802805b18ee33b46668d171a46347c01382832ab1014624483690002122413685a30bc20f5400e830709c600d42ed80510bfe3e241a4871f0c76115c24e83e280a30c1c271838b10d6115c0c9867300a10c3e71881bb03fe097a136c26d0a5a0074187869100b70e8c02d426d8a32168c187826d0baa17241f990cf0081109e1aa842684db0c3c803852b0a5a146400e84890002168c24383f3006a138c183826d219e3fac1b58fa303b258c2136c5c704d90bc61d1941300be0b24178449d83fa080c70243119d66381475a91751d450c3e29683a30a5a00047e284e3093e0c1e7938f311c6245d477a409f9c6243dc18a40978b460ef42e39118803b12242d185af0bca025c1ec91a7074e007404f85d90bc20c1c18785f90bfe17f45138a2f0622198c0c1849c86230e9c51389f90cd601046a2849c861f0c1c0008097234e0e9c00e83d90b46027c2f081fb04be0e64183809710d63f548d383a7061d0c1e04b8489234e0e9c00e809884bf3c9c7188ef5225a3ce200ec3d9000249c410b8575003a12643478691093e34ca04fc097234e1224000852b0a3213ec1ec8575225e31dc61d8ced2196333204bc3ab013e168c04b866d0912000490c8311060e12b4803833d154a192c25b81fb04be3f6427483cb1e7d12de2ed85ff13e629a44f644ad860e0c4404f85a3012e19b42448001095a559425b82d10592064a25bd09306d50c4604f85a3012e19b42448001060e0c4425a81fb145e28b4509872d062912d685b83f30bb617fc0458c1920720e52188c307013e168c04b866d00020c44256c1fb07320c52188c307145e284c18889ec879738ac7958f33260e3bba18acf271e6238c418a8f38813f0eac1839219012e12242d785e507960b5457886590c7a3f6c7ec809f0a9a1276513808713e6065c35b8a2887970c1c435830f945e27e41878a12862b04c41f287aa860f168c24480970cda02620fcc2330161025e04b84e3042e000427d852d093a07e41d3849f200e0c1a04bc00109f614b424e81f9074e0c542e384ad012e0e6450084b4812f12b418a85c7012e17f42ff83cb0119025e256800109f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ff4921809e81cb0e947e340c9961e1002055c3cf0301027664c8264812f3f1422f408787e2056a03ec61d246d007e23b801e80f31464285405b8412143a028c01b170d012e7758e151dda0c240df806680733cc4718957b1de9007e05492a8803b184c2d182c0803700042fa801d00361bac30a80e5000217d402d801b0c2a168c1f98bfd003e014443980ab009612741d18039168d016e00d8615000217d400e86eb01ca168c025801b0c2a007c05581ee80a3007c00085f5003a006c375861500a2039400d86150b4600042fa801d0156012c24e86e10dce1bac0c38b1709ea08540c64051803e00042fa801d003618542d1868f0e6a0fcc43990230c0e02c42a6401f800217d400e801b0dc21bac30a86d10b460a8c0289271023a007c0d3805b1fc618542d183f30c16025c03e84b0803f01442d1801b0c2a0a8c00085f5003a17442e9852d09f61b8437583f300ba44641d3848b11b2007a02dcd171a3e0a5c68d40518a5a0e8c00085f5003a006c30a804b0ba605da025c213000217d400e801b0c2a168c025873b00a24814303934f09ea094c0c640518036012c00085f5003a1cec30a85a307e64462025c213000217d400d86150b4601449028bfd10e608bc1b781d303e6414a019c13128dd007e88a801f16065264052804a803700042fa801d00360da41f985a30c2e084c117884317fa3eec13a860d04d24f540c985a30a3214ac2e285d10289006e02d8079042e00cc2b680010bea00741ee83ef073e404c0c881730036064c8ff91e700ba213c062405b806600042fa801d00b60f542f1856d0191016e019856d00660fbc03c80010bea00742d1808700b600d404e83072bbe051c0a0817b0b96178c2ba847702fa4cbc0ca8b7482fb07240ec85f500aa06540c1817c832b33b468b8d1b22ea31da0bec2990cae40144de417b806a577c04e83ef0b462ff45ba932f00aa12cc81b863d0c961bca0a0c3ef02822c5c15e84f5036e06320a3ceb91c5607fc12e405b810e00cc1f78079000217d400e85a3074e02740bd81470b9a172c1cf83d108ee016c4028d4502fa060c32b8099137a151c8028b511832022a0c1c5cd0c7a40ec24e8b43169215545a2417d85420ac40f3417b9e4236fc75c94cf1c55027643590030cde064c37985d70bc5021e01983ef0b46185c5fe8213000217d4117888906de068c2a781d3053100ce019809d1fc6021c90c80551915021e04e8217275e01e404e9271023a0f748ff80010bea007401990030da2138c0bd8087074e35149ea817c810f02747f1803300aa00042fa801d0da249c408e85a300f202ac0bd83dd23fe021c27182172006067411d8b4082f73c9c79c82971e61027600085f5003a05ec1ea920d013a126c2ba409d82f6486490680010bea00740199003013a07ec2e691e70d7a218418a8055085d02760bd80330b46407c90c920d10c20154a7c809c82f700042fa801d0066400c03c85a302f60f648ff83f3092e0c3c0c185cd0329060e00085f5003a0f648ff849d0b460fcc24b83d923fe00041bd83e282f7138c0c18033000217d400e817b061e057c00085f5003a400c520819d80aa05f20cac15f06b5060e00085f5003a05ec1878033200635149ea84df074e05f65ee8bb10e562f820bdc03303aa0e9c30b809f89be2f6a019c079000217d400e817b0b9a172c019927107e606cc0a040879d663adc14b8eb4806701e400085f5003a05ec2e68395248a172c04f85a307e6405c24e8141006606cc24b90e3153631dc0928cb280b70e9c04c808700b6284a0bdc09f00f200042fa801d0b4602ac1f98bfd02be408c9a7860703f215320afd3d506920d1c49e40ab87ba313a04fc079000217d400e85a30c2e084c1399205248a0e5411693d5110901e600085f5003a168c28c852b0b8a17440a280010bea00742e885c50b460fcc2ba80792231014602880010bea00742e285d306dd025e0529498803b168c00e83ef013e025c30a870f17fa210c88c90230c0e176c2a690850161025e04f815f013e025c0c18368812f0f54055809f003a025c2ea86910e321c54a4c817b02fa0dac16982f082fb0044055c09f0156057e592836881570eac90c809f1faa00041ee83d902be060c05585cf060e026425a83988157057c1ec83ab013e3f5400e83ef000202ac0be41838c2e084c2ed415f87ba171c0e5801d013e025c38c888920160a741b340ab8b4610ec1098253038e49442ed409f803a0fbc2d1809f0c2a1c3c3b0875d2232408c30384dd059e50542a6863d02be2c245469436813f00742d180ab032a00d42b695df09ce067404f85730bc2178c4368183070d027e055819d0392076400e856d09ce00d4aef823f0b46065433683ef00020f5485e809f0bfe0a620cec01d0ada02ac2738035047e168c0ca866d0002087c2b985e30aea067409d8a0f013e483413682832a6634ca04fc4e707460c1c04f849e843f00742b680ab09ce00d4aef823f0c2e168c0ca866d07de00041ea85cf217a0e8c04f88db0326017c10f82cd05310a0e80b93ac84db02d4a1a423f8b460654055801d07de2ff42ed80352bbe12fc2d181950bb202ac1ea83a3047d09767158eb905ce3caa11fc5a30bb20f641ea8001013e05f6a08817c832b02ac00e8001002206542e385c904ba01743478691199a34cc59d8c76832b) (q (ReplayFast.packedGroup 6 0x11d40688001006d02161ec87250002211c5e8404b817a02540868105028e1bf4392800106d2200c0428df50286012c0ad8bd0810b02f404a810d020a051c0ae8f8b0e4a200c0fd83ed0dfa000401380690ef2208452380851cbd05760a386fd07b21c94000884706d2200c5e841478002051c71d4037979639a48168036828f0004764815d1d220d740a3835d0e4a0da41048b3482bb474c80c944a821b02544fe80bd012a04141ab800102ee0434474814783f6009c09580690efe0b8c66e95be821b025405e810502ee00040ae88e907b21c9400086fd06ae04ac66e84e5108e051c5e58ad315d60434aaf8bad06022e3a0bbc2130002057437e835707b21c940688001108e051c5e5944f15d6050c1018df482bb0d5c71d812b27de1dfc17195bf027a050c9a841058e4a139405e87250002041477f40958e4a138c0a0846b02ba02f41ab80951c6604ac0088dc727de057e63c877e812b057c1b8812f0db602520afc0011e9a38ec22d812f0db610820aec0bd06ae1c9427180011dfe1bf40254147908e2d6a05ec0bd046e045e39284e5021f1c940a040bd821e045c05e8c830227002470240bd822e27f408781170226051c39280010dfa139439280bc82270004087872509ca044a0add40f15c9051e000846d051213ec19c92231bfd045e08787250002138c08b814186d2200c5e241178e4a041408b41138e4a044c75786fd1006012a089c725020a044c710411787ca0fdc4048b2d0226446c7224113812628ea087c3e5231e030c1f280010022043c00783fb1012439ca598da8821f52f46da41058dfa30240258723205a2ea417f8c0681eb009c1f28302811740b421381890bb1021611b82210116539c5e88fd9046e08840428b7881cb00246cd40c380123a8a05ec04b18120d3481693e11fd502b6392836c813f0fec40490e70b7e509a045cb79087a2dba025cc09087a2f12019c6db006500e6906901f0d7e479a00dc33507a10066390871b053618ec35340018b46006c00091fb0c2614542fa83f3021e2ff49218019003a00e4387849d0096218c37386c10bae027c2f587510115027e32483a88117012c00d85150b46184c00085f5003200e437386c10bae0f0400e8863021e47ec24e870f13ee0fcc5fe9243013201fc2f581dd2b561d247e3841900a6283c54b815d151d012e000801b0a42184c28a85f5003200e408791fb07e61c3c06185a313ee00745fe924303d215a4a389415064e012c88f84ab0eae2fa4842928f1f8e0e94228807f09b6411c145404b8e1e15a41f987850eba0ad42b8856f265e426ca0980988073006400d80010bea184c2d183f317fa490c08791fb06d2200c27380390276283c55d4039829e0bba00ec3f304660bea00cc01b000217d430985a307e62ff408785150a420064421801d00721b9c37087510e96195c1b1911f05a20b240c985d7081a15d201cc01b000217d408791fb0a42007424e86130b460fcc00c8843069a2ff4921856928e250541b184ab210a3cf416a928f09c20c9c0ef870b0c06022c047809902ae045c735819f023a105401c87950a2500e68738b2d00ce38a48fc8e26803b006c00c80010bea043c1b44019803600042fa86130b460fcc5fe92430a2a148401c801d0dce1b8432b8019006a0774270809f11b2180c7e3808b011e014c971804b0bae11c42ba404b803600042fa86130b460fcc5fe924323f600e4368810f0a42007424e851503d2006401a81dd013e2364301804b011e4b8c37386e10cae21cc9dd8193248a104c20a80bd10f641145078df3020a389a04fc01b000217d430985a307e62ff4921801903ba0074270887301864d3c3b186a30ade504c07a81a8803300042fa8039003a1b9c00d86130b460fcc5fe85150dc2195c439924303d2043c8fd801911b2027c2eb85750822039204fc0ad093a02644f74019803a00042fa80390dce006c30985a307e62ff428a86e10cae0cac43981e9021e47ec061934f013e175c2ba84110032039607291250076125200cc6a3035200ec00c80990665027e00d80010bea043c8fd849d0c2602644f8401d8072006c00085f50c26168c1f98bfd2486043c2b491fb0a4200740ee84e302be4d3c119849d10062ccc2eb81b70a46063c8f38350803b00e41f9801b0a2a168c00085f50c262ff40f4810f23f6007424e825f02be000400d85f50c26043c8fd8099085d007601c83f3003600742d180010bea184c5fe9243021e47ec337856f093a1bcc29185d7168d00e600d851507e6168c00085f50c262ff4921856923f61484a3885d9078200e4439809f006a07741e284e10d461a7c3b09295056a1c2c06b86570152006407a8a1b0ade182c03f95ab06f9027e00d86130072044c04f87648227006c30985a3007221cca38851507e600042fa8bfd03d2043c2b491fb0d461a7c1d282b50076027c3b092950e16195c05480190132044a04fc0010bea006c30985a307e62ff492184e08073006c309814128e207ec28a83f30b4600042fa8bfd248607a408791fb013e00d42718803080a1c7c326863b1f9600e42208bb7177a3fac35482db089629ea04fc01b0c26168c28a83f3000217d45fe924303d20e9404f41418036184ca3881fb0a2a0fcc2d180010bea2ff492181e923f6050460b803882830fcc00d8b670ade184c2d180010bea) (ReplayFast.packedGroup 6 0x604035808b022e138405d8de301e22a2ca22911f06a62f1205dc4e10a22375c1fe812f10222b3c86981332c26364a035c06b034603e40d1819b00d7045c045817b0346045c04580cd0a4e555420a83e500120fe4404905f09c2265460081b71b7655540788a8b00d602ec45b8acf062e2e2a0dbc2dd0b625022066c117011603340d14189800e5022035ca3b00d606220d9cca12aa903361f283fb1012417c06641a3822e022c0d183e503320ff4404800907ca389c0d4c45b263613844ca41a3822e022c0cec3c907f905ee1f28198822f022c08b819d034603e4791843907ae1384048803500ba06441a9817b1779068e6e68f232a061fd4171889529863d2a0cec1171c72022c0ce8f2308724b54747842d07a6444a0cec11701163c8c7a58e39025a138421c8d6117f63a3c22084471cd619346224147828e20aa0adc13102b50646a7c84472aaa05fc2bf415ba93608f208bc15b022e0eac8c595f282ef2a6488f41178322056c0e58117085a045c0ad808b02ee08047128439006a50cc1c9819d03462d4c0bf81ab1bea3e2c6b04177822e0f4c1c6943302b6022c0bb8bf51476014c545844f089630145fd86710d560a7c223417794220f4c272820d286606a468b83930a3644bc0bb8435248e195c37181c31cf6050ca0090192bdd05de1c98035286606740d18b5302fe06ac7c581771cf506a61e9838d09ca083401a943308720e4c0ce81a3146a014c544844f06a62ffc3ab8bbe8347092c223829f0afe1aac0bf8b63089e29920cecb4d17e605fc819802082ef584c80c8066822f022c0bb84e129f2045c1f08e24822f53e408b8415041a05f20bbc4e102b6022c0bb8e2508722fd45fd824b0882111c545863f053e113c3558c04831f125455e4177841a08645aa415b82ee056c0458527112a063c0ce8f1d01e2067e1a98c9a833b0f5c88e84152a0610e43fa881d0c8d063e1eb911d29f236e421c889509c22fea0c0c0992c0105f622d940a82ef056c04c88952c01045e270811682b70e8419084e107422f6a08bc3e11e39022e0458181022e056c04581771ede06440be417782b6063c0ce81770116020c2888dae833b045c0c8c09122b258020c7c08b022e06440c7419595d209620c8c191001214446de419187fe202482f800907ae33fc048840900ba580451d8f3703f6129494084fb2865063e045800902b63cca0bec5111bbd045e045811702f905de0418f0c822f045c0458177030f0f241ff41178116045c5d983fe82ef020c70d415b811606040ad808b0106061c0bb8c99009a002468f83ff101e422c0f886bb1e6d06261008b54830f022c0ad80091e6a00242708a3b04023ca42708b5500d6060e0978ace82b7022c0ad818180123ada0adc08b02b605f60048f3482b7022c0ad808302ef0024776415b8116056c0bb87c700123cdc7148dbd041a53220bbc3d3009a0fcc0048d1f04cd056e045811780123ca471480d3841a4372045c11701164a9c0458f5301a63d1c7618c991b921b7c1a9812f07ae149c88e841501e22092069c0d31e8e3d4c7618e35041a4ee43c09081103d051e8408bf881a73d547a9808b1eae3d1c71a8ec3041a4ee43be90630f02420478f8ff70da2034c53c8dc881a715a41f985271e8e4ee43c0908b1a8634fca4081dd006a0e841e083c300be164c1c8887309c21a8c20a90e1056a502c0ef80d501a6046cac2408b822e022c7a981471eaa056c0bb8ec282f72a6422841778442572c6148e8a82bb0d4c025415b9d8638d47a88f5504420eec42f8c371e3d051e0458ec31ea2051c7a9820b07a634fc1a980d71b9206e412487bb20c609aa06bc3f3244e017404893171846035c0ab414781160fcc7a98ec31c6a08346a18d3f025608640338a9f0f022f9484096292865022e0458f471ea63b0c0a0c81f10b61ea435d408b8116045e0418ef88117022c7aa8ec31e8e3d4c0828e3507ae0fcc086c5230dee3f9c297911c820b082c068d3b9213a1dfc1dc8fb70eb502f684088b681173d4c7a386df1d8604bc56c820b16ca08640358a4c8073084c126401980721c9400c803709be128c90640398e4a00e40a04019806e00640008725011600e4272872506d2114a00cc725000213943928c07003202f43938fd5180900663928c09087a40b400c40bd8e4a02f201cc213007102f6229801980323faa01cc037245200dc39280390499022e734902d1275013e1ae804b844207fc1dd910c806f045c02789fd006e012c000808b1ea902561018c588117003c78f404b806e012c09580091c51012e027804b06ae0ffc40890d319ba059a025c0370002012c0458095025604846fc409587ce0d5ca2880111afa2ad41fb408b80123cda025ce1b0256012a027c46b006e013c0458ef91e8e38d4013812d27fe1e043bf87dd05c61b6ca3784590146080c0ed408b8e4a138c01b8357178a022c71f8e1b025e0ffc4048b2d08364732045ca3b04c6080c5aa404f8e4a138c01b90a302762b3a025c04f004600446d740378e4a02f404a810d006e0da41bc804a810b04dca79404b8e4a200c1ec8001275e07ec02586fd07da022c72f88b30242050c52381011061012e7648ca31d2100de082810d012a0f6405e87250002051c37e804b06d2200c042808b006e381a045c72517a21c8c734808a806f07ec392880306d2))) (q (ReplayFast.packedGroup 6 0x3cbc01283e7279a3b9c40584fb20c656d4ad88ba681ff047441440cd801a03fc0d491750b36000406641a9801a03fc0d481c30012000471483e508b60ff44048edb1c5906a60d481c283b7030c71541a98012009417940ff801a03fc0d480251a7906a60048f2f024f07ac9e640ff801a00940e18af501fe0094115882881ff2d7c9f940c3a0ea3efa006c0ff01ca003407f80c2801b03fc071812707ae06a40068009199a0b1a0d4c12701fe003400481f71d7a0b1475d400d81fe00340e4412781fe049c00080091c0a076c75d412781fe00247028ebd00460f9c0d440ff81fe077407f800d01c607bc093824f001230ec3448dc3058a3702093c00d01fe07bc0938225210d049e00680ff03de07e40078045024e370211fc0091b8107be0048dba81ff00340f780ff0df20602114cd2f0d1107be114822f047e04ac01181ef219908fe114800d047e002470a423f8386038c0048c7703e108a6114823f00123bcca5d93cc847f38840078e14845300340718895045108eea818439225508a611d822900460024797950d10c23cb211dd5870476070c0048d1b004618841ea907103f616da11dc0cd0452008c004950d1e5d08a6713800f1c8907a61f38da083b7008c400419b885a309203ac33f0035003600680e5001a01d406181db0012066c72e800108c23aec3ad8fb7101a0fdc0f3c3b30071066e0008ebb2a2a066c75b41db801200047028ebb004604b49cf87810efa1dfc3d7906305c6081c2cc8a61112607a203ac00d0186003403a80091d7a00240ed8e5d07ce0fdc4048b2d2bce105499541db87ce0024a8a8eb708b6339c0978ca080eb002475e83e70012381424183f71012439c22b90cc8073048c230820503cd003600681db007200241eb809300ea04742bc81fb045206446e04039801200e20f1cd71076a360201ccd77007200046e0815b03c60ec483740399b8600e40228dc0807335dc098959f10c2188401c41f98012370a01cd20d0ca600e20edc00d03b607e200dc2f50d96006a116c4e70c4e28ea0edc3e701c6076c116857903f61f2a116c0e3008a076e00780ff045a076c4308e2c845b003c0ed83e7025e03fc7168c770c42147ca828415085210c46b692650da224ea0f9c18903e508ae08e812322de37fa114c093242d07e60fc800d001208a407f8e2e845307e40068009274204b43bf90e71f6e20241148f4123060fda114d3a1218204b48448415043f54147e1821d8a3e0eaa0fcc00d038207e210ac7950f2e1e1c8319345020507060e083fe83f3000400481f901fe38b20fcc22f00464e8409681ef8efa1dfc83182e303d303c4530821d02c502ee1b980ba83cf07bc3ad4165809248342969202801b07a4006800f1b5100360f481e70446003c049845502ca0034778416582ca39da006c3e7001a334a0f4c1e701c607a205dc599017507ce1fb93a5064620220f7c2e50be107a60f480931fc60024778930307863bcc55b822f196e0ffc0a78ef5101239b4596837683d3024c7f1821100123bc40f480771e2252542cc845b29120814450882283d300240498eed074e1664456940883cf002470a8a7f03bb00246d441db87ce4e8a0bbc0350fce05dc02c41838e4a18640c141d9806a22920eac209041638e20d2c3f1006a0f7404893151d0e4d5c11a89d3157a069425041d388f62dca0e5c5a1138d07260048eb4838f116c0d941c38012389a068c20701a1064636f8190837f2dd402c41b78f5e3e5ca7841a9893a41c20d1c62f000218b20d0c20915ae019a0cecb111db906461148701077245c41fa406b80123cba032c06500d6022e76380091d7501ae03581830116456444a408b80ca022c0c8800907ca1f0475a419b8dbe06720c8c06b030601940458ec109c206446ce8c271d6506461eb805d01223acc21c81911465060e032819b03050036003800c833b0ff4404905f165a116c24782dd023a105426c955503f646620cdc0830185060e0418ea480d70194045808300d600240ce8e0480d701ac75281831d66367468c8e06818f41ec21681350146031a0c1ce070256081c033877910421fbc1e98eb30cc2397c0cd926d03063b220cdc7c71d8901ae03583e5033a1f04704406b9d8201ac703415b840e056a035c20708b6056a032c06b0106019408bcefd01af0024778406580d6020c0cd808b00ca00241fe88090f0e288c736406581ae045c032419b811601ac032808301ae045c147418387e614fa08bc13707b6020403a40d781ae020c035809903420ba206bc0d700ca045c041806b011600246118330822f035c045808300d600241f283fb1012439c0f18e1481af020c032806b011633bc08b83db1846035c73791111dfd045e03580830116019470b820d0256019c3bc8f970432288c737820d025604d454f40bb87d208aa032c06b011602ec0418f071dfa0f940328db3022e13841fb881121a6347473b81330305045e77e8db307ca4e8c70f40659dfa3c1c1ff96011012024487380651c3d02ee0358117010602ec0c0c0091dd502ee08b80bb0115045e035808b01063bdc2cc8201213102ee1fe880907ca06a2035c08b022e01ac05d818101f2002471683e50061060605d819b0116045c03583e500123cb45808e2c81772254035808b022e060405d85272aaa105400486d31e5903360048f2c8177) (q (ReplayFast.packedGroup 6 0x447420a802b001a002400b80051026154c0058009002e00ac00684031e5d00162a980c3000a03340048e2f00560034110801704020f9c00483ff18aa43146b18809036200b482f8663116d00160668553005600240028ef307ce00ac0068009002e1aec3dc87b720be3ebc417800a81eb00ac006800906a6005c11b942f0442221a002c8950009002e7cf88b70cc61d0c00595c6800b03342a9802b001200147758ef3279a2024407905f1f5e21941f38009002e00ac0069485044222dc98995c70dba002e0b7802c800b0334015800d0012005c10080e52b0e3cbc1fc830b1f5203c44058005001648aa066c0cd0186002407a807901ff31dc63981f081eb00ac0068009019a0f6c00b80f507fe202482f88b70da21b6460a8ef481eb2254066c0cd0056002400b81c11dd503360268009019a0f5c2f180e51a360f32072c01707fe2024596905f03c90336061802b001a002400b8e2701932b341ff40978c32019203cc017005600340048c651c2900b62868540802f005c11f8009002e00ac6d49219075600ac0068001002e370cacf8da9005a49c461d86891b764f3440788650a121bec4048b2d023a14b40e38dbd241a105410b81b3092611843688d8b09ee139c593402d8002005c6e1802b2b3e00340888d76802f005c016802b00122254778402d8056003400480171de23cb4064802d00f2144479d407980123d0428a85272aaa10541eb80091a5601343a285e3025e300c79a402d805600340048017299e38b200bc02b00120004016801700f208a47794079802e00b4015800d046e07dc015800d0012085c524831b1cd900b6000802b0012013401680c91de648641d592712432483429682170002002469783dd254900b6000802b001a0024016809700f200ac006800110ba00241df8e271c5216740f94079805a0004015800d001201e404bcf2f1c5e483420a922f218204c48444079805a00ac006804d07ce48341ea8009077e31dc1ff880f10ca571c1f88533073e01e49d6402d805600340048e1500023bcc1f38d550fbd00ae01589d7005900ae06684d5000200ac064802d18ae03340268d9501ca328c04b8de081cb0324000802b02523762066c001005603246c1802d03fe000401580c922ce360a064d3cd0e5e00b2015c017190600aa00bc017018600240008e2f279a203c84580c88057005c004802500021cf40158f2e8193000400486bb1c5d025e04b87ec8187533c00b409f8c363df2040c3db026e4f12016c02d01021be40168017001a027c00080091aee166c6e0409f8012005c006959f231e35da040c09f0102088c016409f805a005c006809f1af6032400080c2819335ec0938dd8813f005c006812f001245746bb4081802e07bc0408017005a002404984551b8200e46c54081805a005c006809f000202046bd80c38b36375a040c00d002e00b404f80010102030c6b8859b1b25030e06181e303ce360204fc081001236ec04f8d712a8a365204fc09f1b06030e01393ef05ca080c8c38781036e1de204fc37107ce0fdc3408808810304bc0908d8e806f0f6c7e4402d81ca005e00b800d0106027c00b8037005a0f647eb808100123adc19c8e5c813f005c01b8009001a381407a8eb6806f00b401b87ed002e00240718ccd012f04e42e193ae806f005c016800d001255d470282f71cb900b600b81c9001a0094015c12f1051005e00b86f9002e003401280e300560004016885d012e0fdc404880f21ce1f944328837070a0744004800106fe38a47178e310dfa00dc3108e2b06ae1cc42aa9462812f000442e800906e2188c04b8e291c5e0a241fe859d09f6201cac792231be5025e375809e805b00b4024d0db03a100b600483d907e211bc1e885a5000200941bf8c771c5e00b41d38e2b0a924f34aa4880b09f6084c83195b1042620542c183f12b6a025c962825515fd00b600480011c5e0f9c1ec83f108de0f442d2802506fe18841d280f107ee202440587e520c60e1402484fb035e16345418d110aa100ae00680e3018600240158f3501ea38b2015c009004a166c0228e2918ee31d46388e2f07ca0a241fe822f07e6297428384ff101238ac7d78edb0ad2118c23384650c6e37cc9d2800b005200b4015808f226e0adc3ea82e103e9030e00b800d0012030c71680092aea0bdc74140c38012166c1bf957503b637cc0228e2f07e2186c06482e5074a2e8a05fc2e5040a53c200bc0cd001a00940048017017e000479680c32ae23cd2061cab7027a0024000814f104e3a0a05fc017019a003423580c3004a02fc0f493f2818702fc049837101864d047f18f6507fa167440392db02663a62061c4551ed902fe0048093017e07ac22a8f412c7a117474140bf8126002422a8f2c802f0024066800d06e2038c07f80bf002e030c10880770d0e3cca00bc0bf156e00241b88f29002e16640a68e7d2c360ff205fd5190076005455b813d0012024c0aa814f002e030c05f80391d0102fe85b822f0c360ae415a81cf04f23174164834d289202fa01cc599007102fe05f80c5023a10541ac8166802f546401d8017012608bc55b8d1b04220a54a91861d0316557c13840ff801a03340d480ff06e24d0408e81332b420024794839d1cf906a6066800d035203fe01280ff268107ae01280ff107106a6066800d0126038c10880091a36) (ReplayFast.packedGroup 6 0x51b2139c42b16d109c6143835081631914058426d87e20a62135c5230ddd09a631c863f0c762faa133d02d0e361b1c25742658bd2130a12fc529086254120eac20f00d1001600281d484bb001415d4259800a561212ac00510b1094e00288c884a300143e241c5800a0712127c005142109360028f8a849700143c14243800a353a11fc0051eb908b60028f5a8457001461f4229800a32e2112c0051a95084e0028d3a83f3001463d41f7800a38ea0fac0051c7107ce0028d7883df00146fa41ed800a38f20f5c0051aa107a60028f5883cf00146e641e5800a3c8a0f1c0051ea507760028f5e83b7001475241d1800a3b220e4c0051d81071e0028cd48387001471941c1800a3d2a0dbc0051a6d06ce0028f48836300147a741af800a3d1a0d4c0051c6906660028f56832b00146e44191800a36aa0c5c00519e106260028ee8830f001477b4183800a3be20c0c0051e0105ee0028cf282d3001477f4167800a3d520a4c0051b9d04de0028f4c825300147b04127800a3b0a08ac0051cdd044e0028e8e822300147484107800a32d2080c0051d1103fe0028e9281f300146c640f5800a39ea072c0051cbd035e0028ec481a700146e540cd800a3c92064c0051e3d03060028db8815b00147124079800a3c72035c0051d6501360028d16809300147934043800a371a015c0051ba1005e0028d9c801b001470b400b800a381a004c0051c6d001e63f80058012012400280110012001c00b8001001a02b475740098012002c0028007002e00046488e2e8017001c00b8001001a013471040078e7a0f9c003918f000e0014648800b0056001c1b880170002001470493cd083620244038b2d2bce4b646f781d91c1500ae00383e70056463c0354007801a002c1f38017000200140218ea7279a2024403804d1c06461c00392d9020e3aa40ec8e5a809b005c64680048087003400583e7002e0f6402187f91c05010e00b8c630009005e00284c7001a035c0c3801700f2002c00680c10086020c751879d0099005e00b800500f2131c00680091dda0334064804c819b00141fe881121a600240069613184639b203cc00b0106002c021804d01920014026800d1c064bec01c8e5a809b00340c04043802e00ae8ac8004802f002c006800901063852006d0db001a0004005802b001201e400b93b8805700ac002804d001a00040048e2d1a56010a03cc00b00f20024006802b00023aec056c3ff101207fc5224079801200ac0068001000a38b407c8f2c8057061c03c802b07ae0014006840907fd02761f9814f054a2e5a015c079013a070c0058009001a0004023802a813b003403c8009040231dc02683ff1012417c04e817b1c5102761e9851d160a16548c0943280f30014005804d001a01ac0048ccd008501ae0058112806305b40d5402d82021e52006c00d2452002c016806b00123af4023803080d700240068005005a03e4717402d801200b4914800c805b0014006800b005a3aec1ff80f910120eec716402d801a00b407c8004805b002c016806b21da3152035ce05040e3152016c60f001b0034035800d005a00240028079191a389a03cc00500220efc75a402d8012003400280111d6a3cb403c809d005a3caa04ecc99000901e60028011001a3ad41df8e26801b002400280790022003404881a51f9e204c056400d800a00340088ebd15ce38ba03cc009001a00140088ebd1e82034c71780911f9e47140fd811d0321003600483e7000a004403c800d013901e6002807900220f9c04881a51f9e02b60bb91c5023a13847e79601142e17240e383531d6d027639e8e0480f3001400883e700f21274a9a802a80f3001400883e70f3600d40488fcf238a05dc08e809d07ea20448698005002218a40488035015a08b498a932f292e032c95d81be805738145708e2c802f081c3d88eba801b1274a9a400b80220016015800503ba00ac006800b002e16bc02380788187086c0d0407983da005a005c005001235dc004800501ca36ec00b802b001a002cace81988017001400480e51b76002c61d8c39002e00ac0068b052aaa0ffc27d9608801700240028dc32b3e0fec404880f20be3ebc8458865002e00ac006820104425214ae382430aae002a016d3cd101e2194404905f07ce08047cf82212b8e155c8624005805a01e4002802b001a002400b8c651c5502b6056806480f30014015800d0012005c2d780791dde011c0ca4079805600341eb8005002e0ffc404905f029100b601585110019001600480c3005a033403c80ff002e16bc015800d046e00240618005005a033407a8e290402389c1fe880920be111207ac0971c610336061802d000a2d7c03c80091c5e149c066907b1c4d033601680c30012001471480170056003422d83fd05ae2022016c005005600340048017046e16bc01680cd03063bb477a83fd1012417c12840cd912a0014026802b001a002401683ff1022434c4048b2d07ae149c88e84150a2a005c07880cd01ea346c65183531cfa44840b4811d027a352408a40f5a912005a066c00901fa3ca2016c02b001200b407a8ef2805b22540158005005a52542a9800d0012005c1fd8809101e417c7d78865001600aca4a83fb1016418c4038f0900563c4422d9495002e166458e818908d100b6002881307f2203c43288091f5e417c59683d70a4e)))) (q (q (ReplayFast.packedGroup 6 0x139413e819881fb00440dd8035292e29c4048821b03da04ac0d040d380220f4c1c683a11f7a068c401836917722f342248bbf1a822f12068c20b025e0b4c3ee91091056215c3ed40c18222003c07a404382ee079c06081910106010c06880d301d7166c0f940d382ee03040c880830086024c06984fb04ee000a069c1e7040a1b7c2cc85bb10a2215c0978f971f823edc05f948901d603e2068c1e70322034c20d83b70fd23edc07e40c180860344001800103ce065422d80c106e60fa458e8779037e0c640f941bf818206541f4800103ce0dcc22d931b10620a0c09e8b1d10a216641eb8ab7002e08047cf91db09f600ac04b838e81a3034400140bd817a124a0d2d0b707e208bc30e824118ba023465b84f304f24b140f0854c81a3010c0d281f3000203440f341a58086545407c80010072079a0bbc001000505ae0fd8237010607040c3820d197e070a09bc64d08f204dc26b84d0826f11e436283d081f718a403240c381f6030c9f7807580ea05a2061c7810efe1ebc17196130d5a059a001c003018604dc007807881970b941658a588187000c06180ca82cb08fc00781e4818711ac049801101864d54a8a8133074a13845dd40c38512003c06140cb8006032c084805d00464e843be906322a20506066804503c904260fa804503ed03ce00881e7008a0522065c0af00ba04b48ae802327421df48319151031201343bf8fb7046e038c008825f043e10542148287091a499413d8004815f07dc00780ac80bb00440a4800f018100160b3800f0191000e001805d015e020c0c383d7038207241098137036e0d4c002951526aa04cc67381af269a10a4218875504420dd41e7847f247a05d43db917f105e13e429985ee815f072409b84d50636040202ec05d000a070c0e48137006a06ac0b682091f521e9c35d405d8392070c02180232476454403c40058202072418d81368007000c002800b00ba020c0ed83d701161b7c097803901ca4d54a8a8133269a13840868ad0800b01740018353000a02bc04880f307ae09a464c8fcf0c5205dc5e28c9907ae0244127803509ce138406583f1262a4cbca4b810d037e1334584875c81e7020c08b825d02d2165c01c9099022a4bec0c140af80060174002812f010603cc05783d70212207c10585970eee215c1d58fb70eb24e1a084c1e703ca07f4a6187950f2e3ebc8318c6881e7045c0a0816881870a9411f40af829208fc10580878212530a002c12f03ea07dc002881f0b2e215c84c91091f6e06a4169843305be108c0f7405d800601740058c8d00ba04bc001800b07ba071c6258017010e072c45f408781e2076c20d8025266a20649858461086a049c04380e480eb060c888811480bb0d4c001807500ba07dc057800d2496002435d831b0f6e07bc0ec87ef015a49b40d4405d87ba024402e81a509c205dc50b40af80ea000c0fb83710d760c6c3db81ef25b207640d4407586a604bc00180c303d602bc0a481f7298603c403a879702d2418c12f90fb045a147ca8284150852209493288a68187000c06180f302ca05aa0e5c2ed0a3e54149388217254905ae18d84d501f10596a6180f10f2e418c0b5816504b905ae07894c30f2e418c3ca8faf02d60596938821702c905ae634818881e70d4c09781f903e6001c0068099298603c412f8ab10f2a1e5c596906321f6002428f82dd27625412061c07503e603041f581fd08360dc4097859d01864e24075d5150329030e09780f904aa11842f8932680eb530c31891be800704ac001807501a2022a03ac1ff00ce1e043bc877f21020b8c7db94c3294604f403a804701861f6c11f40c386a6207c0f280c3053229c2061c82103c6068422d950b0872099203ac1e7103e0522001c12b05c2000c00b803503a201ac1b992cd03b6492c06b8203054e019c0728779083e4b6410d81b5024d000e0958c410412018403387810efe1ebc17182e7006a471c09e800307aa030c0d5816d1f5203ac1f88a7100ea074a075c0cd04860824033877f05c60d4c0b580f301d61e043ee953f0ef2059c0be950b082e10740e581a081870b9c095820900ce1dfc17191c7027a0d4c17480c314e1000e104806102d2000c7d4803105790ba6030813b0256019c3bf82e302d6138412c8abb281612ac225844715950b9e095820900ce1e043d7877905c205240608373000620d496c80f905be108c0ca429984360a62170c02300c61df483182e122a201aa170c02300c61dfc17194c2800708841d6800320e50b7628f861f2a0a2bdc49d42db87425502124c20b04910b66000811685af04ac0e642d5822a1b7c0e283af07690b4640182d0817f02fc1da42d386a61b7c18f42d18dea0da411e87708563166415842cda232096c02042cb961e0cb41e840978e4a025a11ec6d90dbe06c2107c63f2709075636f820f03aa42443bf83b91f6e08f205ec0bd10550b1e23a83d0858b18d41e8410982121e52160c20d0595042659686df021229ba15ec1ef01ea4b3408a42bb86a63412158c2050db21dca152c03902210a861e185ab0b524eb488e429da036019a14cc12d052f0d4c0d04123824604b40f7428f81e239fa145c12b041e1b64848428983ca00e407a4287a3ee47e20e5c59f0395069697c81a485070fa499c4095824a025200cc4bb003109a6320826883370f4c0cd427588fa) (q (ReplayFast.packedGroup 6 0x7e01684fb072244741e180d105b6483400f879b00a2001c008821900aa014a028c02d09f60e4488e83c301a20b6c906801f018e1e6c00880510432080c02a80530c72190c11281c711a61bdc36f8353167101561f98035183608cc51c83490c220154069405391b62dd4ad982b480a300b406882db241a007c063879b002200d40e4821302d601e40298101023e35840d795df00a1014e90680c7005a00440e4816b0426034416d801f0f3600d41cb805196ea13ec10c805b06a6064cab5855b059e0d2c59b402da41a031c008802d038607240b581c11f3e216c86090e4805b48340088065005a022c09681ac805b019490680d1005a031c3cd803500be04b43d881ff0ef201447cb80f70226577c029877b01364ea202fc05f00cb483400881f5014e014402bc03903dd014690680d100a2036400882db034600b41f9801f018e1e6c01a83972536015c223929b04ea01fc5ba920d01b6019203fc52f07120562032c27516ea4a6c16d920d0042405c1428173056a019416786a1228e0f441c4914080cb483403f85ab07a20e24032407fa41a45fc032c21915dd015e01a8397029e027486b8cd70c9a4e9a028c0d107e60b6c906801f0f36004401a807f0e4a0194aef870f00ae2ff40288d2720462dd4058405781a201fc90680110e4a019401a95df005a0f0c1e785ab223a12e401a80d12bbe0fcc90680c70f36014c3bd809b19ae029494580d5027a08940038229040e4132029c3f3006a039c0298057216e0224973813d044a001c10381230539029e005820103e901fe01680d107e60b6c90680c70022139c03f8065180214bc1c48fc504d60b347f584370b562a9203fc0c709ce03443cd80352bbe1d1c03f83c30b56447494c80a5032901fe00880c7005a139c06887470f36007c01a95df16ea4834053807f02ea587a03fc79b01a200b4053911d0782004406384e70e8e007c01a95df16ea0fcc16d80dd0c7e435c94580e1050a182c58b807f03390386149943481bb0b6c90686a5162e0a1406dc2192489029e297851b07120512028c72505460192016c38d07860e4406883f305b6483400f879b002200d405381a3005a036406d8f8900a2184422384050e16055c13a917e81b74834068801f01b200d43cd90b3259503660088225038e001c02fcf9f1f2a1ec2016c01105b6068c1c8851b071a0f0c1e080d107e61e6c01a8693034e13d425e85610a9617e402f8cd705523e240739247014615dc50a813d22fe528426881fb0e9a1b3c16f8123053a058c01681ee814f00d4053851b07e61e6c5fe8d2704b62dd45818f81097a3e240528a150e2a45fa068c0c7000502a63878096814f15f43388b0900bd007e06380030566031c3cd83f3014e054c00f80a925160f0423c92988153029c3cd815305660a7c15582af04da086c9978091003e0b6c90680c7006a03742bf901702da02a406a911d078203442078c452b5503461e183c102a64cbc04883f300221c54693908f03461d3436782df081e047406881f5052e022a068c011251a070c068800a81ab0e242f1917e8153036406e82b305560a7c1c884b12825029e05483c101aa052c05382ab05ea193484140d581520f5c063813b081d034e27a818c815302a400884aa81530b6c88e879b241a14bc06384e1053e1aac05483cf01a60acc94d83f3006a03848468f8927ce035406d877a81c31e6c159929b079e447401a82c5082215aca4f40d387e600440d182cc81530fcc15982ab053e004401a83d1228e02a420980e11f1217dc29880650e4a0dac1ad40c7818e50cc01a8161293d031e1e9838d074250cc3cd8011006a031c15680fd088e034c0878725026e03ec3759476826f0f4c1c683a128660aa480582ad0f3600d41f98233080a18441e784f1095e1ba4130410f87a60e341d09433018e0aa480580350022068c0878233080a1822087c3d3071a0e847de80110346034c01a9433018e03f42238267150a014c54c8a3903360d6c8d6804901fe066408e8d6081fb0fc4aef846f217205545f184db09e2435c326920d0b5903de0f281e31ac2044a069c0c707a60e341d08011006a034c07b84dd088e03f460d920d01f503f607b84dd01a60f4c1c683a128660aa4805829b055a1e6c008833b068a0d241a080fd0e9a14b407d83f327ce18442788219069e19fc13040fd80ca1bac294844c81ef034c008880309ca055407e40d387a60e341d09433002200d439283691006068c7de84e517722f340698136818f0f4c1c683a12866004401a80c70e4a0da440181a31f7a2ee45e680f7021e139409bd49700a6113c53e410f8022043a07bc0110e4a0da44018bc501a70044392836909ca13341f8846f182e148c33b85c10de1031e01a80d301ee04dc0638156826f0f4ca19879b07e211bc26e813717c612bc85d84f10dd2195c0528035032b00842b5817304e103de06983d3286606541f8846f0fc21374539813701ee2f8a0cac0d307a60e341d094330022111c0d0806b06a648340dd81948343111c06981a1002200d41a98127098a031c07241a187a60e341d09433034248340ddc3a107a6004401a80fb00ca0fcc7c4922715421d4c2fb8089058e2f8c029824d0932101a0d0c011032b065488f95a706c506565db8bbd0892112c5e3949d14f5034e00883691006012406980fd088e) (ReplayFast.packedGroup 6 0x572c07c4031846e020c0008149009607ca015c027045627ec02181f1004e010c1e9802b260648a4079402b804e010c9148027002e0d4c021839307a608ac4fd81e7041600c49c3911d09f6146c89780350f72417c2de86d10db212bc01584dd01f500d600b8375029100c6013842d0085009e0138031006a131c028403580a645640138415085a008401a954b000d00d6013842d00420f64000805322b2159c20a8035002205e43768045208a07dc0d4911103de013c0d580a321de4b7caf04053a2b2009c20a8011001604ac2168021008a0e6a028c42d004100c601a8027006201440488cff1f9e02cc05c818e80a305dc0138415005a014402981c303ea1b7c05e4053806a00440bb805106a60114016800307e644ca028c02d004e105400881c901161b7c0a38492808b080c0fe800a806300840bb84c6805b04ac09781c28043004c0018021001a004c0b483db2606076c1ed831b00da0452010c01302d2008402981da804300840c8922f06a604ac0af4021802604ac00881db041205a400180311f322f9a009c02d002601440064013805a00440ed803505b20fcc0008013082a01841068021030e0f7c0be81832bbe011423081150036108a022c01103b60b0416c4021805a00440ed82d9008a00843c04045841a4392010c2d90b32004c016801103b6083401a87af008a00840b6803127ed01168408a0702f600440ed82d9041a00d404d80b501660284051811528021de47cb8fdf0306577c5ba918106f900b616c859902f6281c102805900be076c022818700ca5454016406585b2000408a80470769011602c8a0702f60b64102805f03b60d4c1f983db00ca019c08a8139008a01ba033c3f300b20f6c29f4065824214fc08a405f80020844981829500ee0f6c30e83a7047a1bd45a5405985b208140c88013082a003409590c70f021dfc3ee8fb700b2017c0c0867d039a00c40c3405f85b208140c890c70ef23e5c095841500be060c0be8a23030e045466e82d9040a0644a8090c680b7187411783f327da023462e803b029a334202cc19105b208141f9800103b6026410c835313d6424c085403185be4ae40e2401380b2016c0ed81830026328c08a401380260034099803100260034a7d80e724fa061c0ed819f0305016e00980590306003403284551fae045c0c385992bba062202cc013001a019ca8a805b03b6019402c8455038a41a408b820513d1016655b805880cf004c006805b0422076a02dc013001a545402d40658126004c006405b80b6004c006811500ca045416c81390072061a02dc115024208dc1f88013001a0d4c032800105b2082c0e2806700b601ce2cc8bf908c2231a037c817152e273403782ca80cf0b441b483db0596205a032c31b02d1016e0c383db048d011608a819122b603c40654031a4e2045a009c01303b604ac01840138026011408b812b00b5011603080448027009c0c8802302d208bc1f982d900e6431c3bf8fb70b32004c0958065030652240c380670c3a0a2c0c04013822a05a416c8599004e064403990c70ef23e5c3c087af038a04949fb94f10026563c032818280e7081c16c4067a2264ae41e18ca880cb016c08b803103b601840228169040e009c0c8802300c61e043ee822f00be06040328115226a0b7c0e64065804e064401881db00b6045c02f8181040e008c03187810fba0b9416b405f80460184031877d20c61de47cb87810f5e01140b4822f02f6281c0d2805f022a0fcc02a80bf00f61f840c3405faa4a06d202dc03103b6000402cc16900a7003c0c4403183fe009c0c88a770efa418c01191510311009e0088035003e014c013800107e6131c127811702f6062c0ed800d041a016403387810ef21dfc84587af05c600c408a82570302016c0c384612816107420b805f027a04fc7c4821b22524c440b6816f02e2121417582b72595017e0138001098e007c08b803507e600440ed8053001a083402c80670f02422c3bf82e304ae060402d81870062045423087791f2e0a7408180e701361dea02dc0270002131c00f8031022a014c006801103b6045c106805900ce1dfc17187791f2e1e043d7961303064e0c04a4031803e009c00084c700a6003400881db022e01640188035041a019c3bf82e30f021ebc988821b1f1204f48e34031806a00c202cc053003e009c00084c702560032027c13503dd009e008804f00b6049c0e8859d00a6002c00f81db004e131c1b88003040604ac034877925b6016202dc003003e004402781db098e014c0058027006a0fc4101812b00d21e043bc87af1f2e015402cc07301c9015683990a90129013e001801f009e05a4263805903fe509c3bc8f970f021ebc013805500e60442027c05903fe016c027801f0302509c3c087af17ce000c26380730495013e027805880b7016400f805b098e05740b4405b800601cc001801f00b629cc00f805900ea017c088811f0185017e0ff94270daa1e0202dc4c702d20c6c08a405980a607dc00f800d098e000c0398053063607ba02ac09520e6288c09e821b14e2059a029c05322b2000a029c01f00a332440289159030d01460088c9103b60d4c0488fe3022e08042cc9227027a04bc16a92fb005b42640c1401f806a007c0488cff2aaa3f3c0bf81850942016200fc2db003e031c0d98009002248340f4810501ad))) (q (q (ReplayFast.packedGroup 6 0xc60078093006e472408e801b2a2208dc0718011038200b6102805f0005006e11482130096089200cc01b0031007636f859905ca1e3442d882d0b761fdc248401b80360072013c00f018100760498fd70005006e018823701c60a5200cc015046e038c0078011002e001c0f781f5015e0064012802103e200e40e14019815e02b400a81f5001e005c8ec915103521dbc3ec8faf0f0e07bc12682e5040a331c05f81cd027a070c3f081ec802b000402180ae801f088c0078015000202ba00ac01704460064007800d004a0054004803b03da07d428182b0801f006401d80170046003c00080210256018c3bf82e3003604f42cd95bd03b9006e007812b002e008c031877d20c608bca928f88801f003c00d813d002e008c09594fd2b79006e8778002803300440748177044600ec00b801b003206c401381ec803300ec00c801b047a1bd41ab84e7179209bc603401b844600b401d801703ea07740e080230066018c22d878103c61f7401e401980761bd400c81dd03821b6c94840198076139c01d823d147d005600a801b0032188400b801d000a020402881408033006c0078015002e00740028081003201bc028cd190211003e01d800f0251006e00a92b900a6186c117803b002a11d400e801b00a2212c00b90eb09ca0d6c02e40538c3608bc1f9803b002a11d400e801b00a218342d580010cde1bc2028d00706261e6200dc01d045e186c1f98015007601640388051003a0fcc00a803b00a61304429829b00364ae2038c01d002a212c01d801700bb06640f68d190091014600e83f3002a014402e82c70b563b9495c801480bb0074117861b07e6005401d80598786183480392b880a700ec27240518c3600ec2728fea802b007400a403d80a6053c0e9835704061b6c06f4015802a000a019c0230262129c01981dc802b005402e803b09c608dc07183f3000208bc30d82b900b202ac01e86090c1a15141e1807105360b2402886f5003650e41864071807608dc0719137056a0cdcad589e680a300ec14d82c90dea006c1e38041840608140fa403d846e038c117861b05720fcc02c800100762a9419e803d039e010416483df0586098c2938192802b017401d823701c61354049800307e608bc30d82b92a3201dc85b8059212602ac00a86f506960144803804100e20462028c3f309c618341e180510619003e0078048807b1b1411b80e307e6469438b8545007901be01d80490032050202ec03b09c608dc071801100060fcc117861b0572016402e806f27b62a2a037c0f1002d017611b80e30006186c11782b907e60164000803b09c6004400b805d0362066422d80f1007600040ee823701c6186c11782b907e601640088a8b288a027c049815b03d901767f5835b041e4f5435e8443288a1bbc33c8a8480b70fcc38585ab0c1900ee02e80030c3a08bc15c823701c6016c00e83f300b200042f284e1088e00ec2a9870703ae15a41af91070e22077c01e82b70d461d947f386f7160e19641488b77032e06f43cf87a10f664024113828d065e2df201dc61d045e0ae42f2823701c6004401d83ab2a462dc457e8bd70d1a01bc1b08f8304c6506416786ab0ce2064a037c197002e08dc94a8bb1173e0ca415f827f05fa0be43da8ac5171203b405b8a8080bb01cc037802100ea43bc09e805d0df2042202ec01701e204ac02e407580e6005c078804300de0084012801d000a4764056812b19ba0172039c01101d2212c00e80170042009403981a923b202b2039c0210002007400b859b03c634640f2406f802203a202eccc302c5016614f82ab0296414a01ed13720a500ee154887300ba01f2018c04d001e1d9c0f5402b809a003c0f54027825e008c0ea401f800200741f8847b029e42fc38e80830042009c1e9802b003e00c401d809900b2192201dd5d924664faa018c14f07e224f47f7808e804f54540138001003a053c49e800b006207d410d82010012005c0dc80cf22f5009e23d809d003a053c030893d0466009c04c932f0c924ad486b4031800200740a7893d08f602741f890bf0e3a00c401d84e7112d00ee119808300420fc405486190d461a7c965932f213610fc04c91470742181c2b89412806300740a7893d08f6027466b811b246608c411983f1217e1c740188b2709ce18643ae89db06c60b242559047018900c623d809d029e0fc42648896803b11ec0a783f1002255d403780150076046c001822f013a435c823864d003a0eac47a861b00620d0c03940318c1a18241e1856522390076aba806f007611ec001809d21ae19440a7822f002a046c01e801d0a9a090427381df164d0076aba806f007611ec001809d21ae193482380150c3600c41c683c3003a01ca018d575000601bc0a78ab700020054254811d002e008403a81f50062070a03ac59b2096106c0e04073829e11ec9d3406f836a08bc001406d825e0aea033c357222d012e102804a80cb06e487d9153049101762d4854c80b3006c0a6833f0119014e08e916f0245014619b801a80970b940394043800249c409c8002806b0004001813907ba33fc01a9555043a0e3201ac001085a000a018c12f174900ae13983d30b520b1a00bc0270062005c01581e700020172015c02b0042009c0218031002e1be40754031804e00ac0108237010600040a4822106a6010c0188217010a) (ReplayFast.packedGroup 5 0x1e00b803f001e000c00580430039001610280088007008c0018353000a007c1eb8011002e00fc1d5838d085210541c780350046146c01280f10476001c03281e28023008c002801f00060fcc1eb8035270e1454086842906a6009401884e129f200445e48bbd047a10e40f14025800a007c01a83d7008e09a41f9802302a2178c12880250cae0894109822904160022012c1b7020e0ed4665401f8046003c00b81c302ee000c0fa8599064a06a400f8056804700dc002c021005605dc010802b002e00940078c83000a008c8ec81a88047005c01f80292aea0e9412689ce800b00ac000800f03ee088400b802f023a013c00291570eda5292007c017007e00cc0078001003b00ac44a8020801f005c1228039004200ac2d78017004600740078553005a52b429d853d063a1df48318fdd22c254f41c185fb01de0d92016c01729721fc2007c01d002e00e401f806100520e9c007802d2b1228a43f8828121ce07ec8634039806600de9a580168067000c00b802300c21ffc0008040800b00140224031800a025a016c00504a500ae00280828053001404c4027800a022a00ec00503a1006e00281c8803300140934015800a08d2009c00501c900460028368801f001406b400d800a01aa005c00500150026230801c800f03c4003823b1e5601b479d40079ec601b47b7400580120004002802b07e2000c11b80e3000e1614008821e800f002400080050006001c030800f002e008400680f1167e03fc1268067296500360108005000e0184007824d07e2005c011820300d21e043bc877d0f5e3e5c831805500525292002c009000a000400c8026800b002400080048013006c00380610282001c00880150b36004c016801b009a08dc071800903e201e2004c009019208bc00380150022005c011811f00c61dfc7db804d046e038c1bb80492722003465b841507562aca016c01b001e03d200dc23701c60054003800f0022005c2cd8021003608a4013947503e2040200dc017000e008c00d400d8c3608bc02d8241196e150c1e182a1275a08e2004c019001e03d400680090029003600784bb001a003c00a80070022166c44a81148037047c9574019800e047c00b802308ce45e40a18214802b00540088017000e08dc0718225022e07940b2947503e2070200ac017000e03c4007811328961df4831953d03c9003612c81af08ce0402004c0bb002d001e00a8019003600b430d800903ea16640088017040a3f84006800f03de001c11b80e3049a012c0f881c2805b0054084801b8126544401091c9023a00dc0078017003600c40168adb022500b60499511006e08dc07180110059)) (q (ReplayFast.packedGroup 2 0x1c44a8189074a00ac4e18001288a344406680150ab9001e0018005002e0034056807906a60a3a002c017007e010c0158021112a000c02181e5005600840068017041601e409780868007005c00780030016010c0158021000e006c0978005002654546738019082a31aa002c043004e006c01580050041) (ReplayFast.packedGroup 0 0x1801701e2001401f8029001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43220 : (runProg 6 (evenMask 217) (s43220,get4 s43220 0) p43220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h30 h36 h38 h44 h48 h56 h71 h74 h80 h82 h85 h94 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s43220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1099 21),(R (R Z4834 u8 8) u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u57 Z2067 57),(R (R Z5839 u48 48) u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,Z6931,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z335 71),Z3864,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5014 u36 36) u48 48),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2325,Z6077,Z2325,Z2325⟩,⟨(R u121 Z2982 121),(R Z7366 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4288 u48 48),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 Z1505 30),(R Z5377 u36 36),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2552,Z6554,Z2552,Z2552⟩,⟨Z3232,(R Z7747 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u82 Z918 82),Z4604,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5601 u48 48),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2690,Z6728,Z2690,Z2690⟩,Z3378⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3739,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u21 Z1152 21),(R Z4857 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2134,Z5942,Z2134,Z2134⟩,⟨Z2898,Z6999,Z2898,Z2898⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3991 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1382 91),Z5100,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2366,Z6094,Z2366,Z2366⟩,⟨Z3091,Z7395,Z3091,Z3091⟩⟩,⟨⟨(R u30 (R u16 Z674 16) 30),Z4360,(R u30 (R u16 Z674 16) 30),(R u30 (R u16 Z674 16) 30)⟩,⟨(R u30 Z1525 30),Z5432,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u82 Z2580 82),(R Z6586 u99 99),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3262,(R (R Z7772 u99 99) u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z970 91),(R Z4680 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1860,(R Z5667 u36 36),Z1860,Z1860⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6824,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3509⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3780,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1223 u56 56),(R (R Z4888 u8 8) u48 48),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6005,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2934 121),Z7023,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4052,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1400 27),Z5145,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨(R u121 Z3137 121),(R Z7661 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4456 u56 56),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1591 91),(R (R Z5466 u36 36) u48 48),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2618,(R Z6611 u104 104),Z2618,Z2618⟩,⟨Z3297,(R Z7794 u99 99),Z3297,Z3297⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4739 u8 8),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1891 101),(R Z5732 u48 48),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2784,(R Z6853 u99 99),Z2784,Z2784⟩,Z3551⟩⟩,⟨⟨⟨Z247,Z3821,Z247,Z247⟩,⟨Z1240,(R Z4917 u56 56),Z1240,Z1240⟩,⟨(R u37 Z2285 37),Z6053,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2950 57),Z7337,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4164 u48 48),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z5237 u36 36),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6480,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3186,Z7684,Z3186,Z3186⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4532,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1650,Z5500,Z1650,Z1650⟩,⟨Z2674,Z6666,Z2674,Z2674⟩,⟨Z3314,(R Z7817 u104 104),Z3314,Z3314⟩⟩,⟨⟨Z1033,(R (R Z4789 u8 8) u36 36),Z1033,Z1033⟩,⟨Z1958,(R (R Z5773 u36 36) u48 48),Z1958,Z1958⟩,⟨Z2804,Z6876,Z2804,Z2804⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1109 30),(R Z4838 u8 8),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u121 Z2093 121),(R (R Z5849 u48 48) u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,Z6976,Z2854,Z2854⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3875,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5032 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2339,Z6081,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7371 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4304,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u30 Z1510 30),(R Z5390 u48 48),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2563 u18 18),Z6559,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3237,Z7757,Z3237,Z3237⟩⟩,⟨⟨(R u82 Z927 82),Z4632,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1750,(R (R Z5610 u36 36) u48 48),Z1750,Z1750⟩,⟨Z2694,Z6769,Z2694,Z2694⟩,Z3446⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨(R u71 Z1180 71),(R (R Z4863 u8 8) u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u74 Z2152 74),Z5956,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z2908 u104 104),(R Z7004 u99 99),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4004 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1387 91),Z5127,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2370,Z6246,Z2370,Z2370⟩,⟨(R Z3101 u108 108),Z7647,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u30 Z681 30),(R Z4384 u36 36),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1558 27),(R Z5444 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2584,(R Z6591 u99 99),Z2584,Z2584⟩,⟨Z3268,(R Z7782 u99 99),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z980 91),(R Z4696 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5689 u48 48) u56 56),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u101 Z2738 101),(R Z6839 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3789,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4895 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2226 44),Z6010,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2938 121),Z7027,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4080,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1421 91),(R Z5155 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z6456,Z2414,Z2414⟩,⟨(R u121 Z3144 121),(R Z7665 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z750 u7 7),(R Z4476 u36 36),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u91 Z1598 91),(R Z5470 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2641 u99 99),(R Z6618 u104 104),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3302,(R Z7804 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u82 Z1018 82),(R Z4749 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1896 101),(R Z5736 u48 48),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2792,(R Z6858 u104 104),Z2792,Z2792⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3830,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1244,(R Z4981 u36 36),Z1244,Z1244⟩,⟨(R u37 Z2294 37),Z6061,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2954 57),Z7341,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4188,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u30 Z1457 30),(R (R Z5273 u36 36) u56 56),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2488,Z6490,Z2488,Z2488⟩,⟨Z3196,(R (R Z7733 u99 99) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z4548,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5507,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2678,Z6682,Z2678,Z2678⟩,⟨Z3326,Z7837,Z3326,Z3326⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4801 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1969 37),(R (R Z5779 u36 36) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2821,Z6881,Z2821,Z2821⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1133 82),(R Z4847 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u121 Z2109 121),(R Z5853 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2858,Z6980,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z380 71),Z3883,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u82 Z1348 82),(R Z5066 u48 48),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2354 u38 38),Z6085,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7375 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z656,Z4320,Z656,Z656⟩,⟨(R u30 Z1515 30),(R Z5400 u48 48),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2568,(R (R Z6569 u99 99) u104 104),Z2568,Z2568⟩,⟨Z3246,Z7761,Z3246,Z3246⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4652 u48 48),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1762 u66 66),(R Z5653 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2698,Z6775,Z2698,Z2698⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3752,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u71 Z1193 71),(R (R Z4867 u8 8) u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u74 Z2163 74),Z5983,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2914 57),(R Z7008 u99 99),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4016 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1391 91),(R Z5134 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,(R Z6258 u99 99),Z2377,Z2377⟩,⟨(R u57 Z3106 57),Z7651,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u30 Z691 30),Z4412,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1570 27),(R Z5454 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2588,(R Z6598 u99 99),Z2588,Z2588⟩,⟨(R (R Z3289 u48 48) u56 56),(R Z7786 u99 99),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨Z995,(R Z4712 u56 56),Z995,Z995⟩,⟨(R u37 Z1879 37),(R (R Z5710 u36 36) u48 48),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2758,Z6844,Z2758,Z2758⟩,Z3525⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,⟨Z1231,(R Z4901 u8 8),Z1231,Z1231⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),Z6019,(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u121 Z2942 121),Z7031,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4108 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),(R Z5176 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2429,(R Z6462 u104 104),Z2429,Z2429⟩,⟨Z3158,Z7675,Z3158,Z3158⟩⟩,⟨⟨Z766,(R Z4500 u56 56),Z766,Z766⟩,⟨(R u30 (R u16 Z1618 16) 30),(R Z5481 u48 48),(R u30 (R u16 Z1618 16) 30),(R u30 (R u16 Z1618 16) 30)⟩,⟨(R Z2646 u99 99),(R Z6624 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3306,(R Z7808 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z1025,(R (R Z4761 u8 8) u48 48),Z1025,Z1025⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5749 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2796,(R Z6862 u104 104),Z2796,Z2796⟩,Z3577⟩⟩,⟨⟨⟨Z293,Z3839,Z293,Z293⟩,⟨Z1248,Z4988,Z1248,Z1248⟩,⟨(R u101 Z2307 101),(R Z6065 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),Z7356,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4236,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5329,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2519 121),(R Z6539 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3206 u94 94),(R Z7738 u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4564 u36 36) u48 48),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5544 u36 36) u48 48),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2682,Z6715,Z2682,Z2682⟩,⟨Z3353,Z7844,Z3353,Z3353⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4809 u8 8) u56 56),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5789 u48 48),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2830 u56 56),Z6922,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4853 u8 8),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u44 Z2119 44),(R Z5870 u56 56),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2890,Z6995,Z2890,Z2890⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3891,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1378 91),(R Z5092 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2359,Z6090,Z2359,Z2359⟩,⟨(R u44 Z3064 44),Z7385,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4344 u48 48),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1521 30),(R Z5408 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u82 Z2574 82),(R Z6578 u99 99),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3257,Z7767,Z3257,Z3257⟩⟩,⟨⟨(R u27 Z945 27),(R Z4664 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1787 u36 36),(R Z5659 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6819,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1202,(R (R Z4884 u8 8) u48 48),Z1202,Z1202⟩,⟨(R u44 Z2175 44),(R Z5994 u99 99),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2930 121),(R Z7013 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4036 u8 8) u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1396 27),Z5140,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,(R Z6264 u104 104),Z2381,Z2381⟩,⟨(R u57 Z3124 57),(R Z7656 u99 99),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4432 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1584 91),Z5462,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2604,(R Z6607 u104 104),Z2604,Z2604⟩,⟨Z3293,(R Z7790 u99 99),Z3293,Z3293⟩⟩,⟨⟨Z1008,Z4728,Z1008,Z1008⟩,⟨(R u37 Z1885 37),(R Z5721 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6848 u99 99) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3546⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3816,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1235,Z4909,Z1235,Z1235⟩,⟨Z2276,Z6028,Z2276,Z2276⟩,⟨Z2946,Z7035,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z548 91),Z4148,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),(R Z5188 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2433,Z6472,Z2433,Z2433⟩,⟨(R u30 Z3173 30),Z7679,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4516 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1623 16),(R Z5492 u48 48),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2656,Z6660,Z2656,Z2656⟩,⟨Z3310,(R Z7812 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4784 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1939 101),(R (R Z5768 u36 36) u48 48),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2800,Z6872,Z2800,Z2800⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3858,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1252,(R Z4998 u56 56),Z1252,Z1252⟩,⟨(R u101 Z2316 101),(R Z6069 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2978 121),Z7360,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4256,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u30 Z1501 30),(R Z5366 u48 48),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2537,Z6547,Z2537,Z2537⟩,⟨(R Z3210 u94 94),(R Z7743 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u82 Z911 82),(R Z4580 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5583 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2686,(R Z6723 u104 104),Z2686,Z2686⟩,⟨Z3372,Z7851,Z3372,Z3372⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4828 u8 8) u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5818 u48 48),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2837,Z6927,Z2837,Z2837⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R Z4835 u8 8),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u57 Z2070 57),(R (R Z5843 u48 48) u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2850,Z6972,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z336 71),Z3866,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5017 u36 36) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨Z2998,(R Z7367 u99 99),Z2998,Z2998⟩⟩,⟨⟨(R Z640 u5 5),Z4292,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u30 Z1506 30),(R (R Z5378 u36 36) u56 56),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2553,Z6556,Z2553,Z2553⟩,⟨Z3233,Z7754,Z3233,Z3233⟩⟩,⟨⟨(R u82 Z920 82),(R Z4608 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5604 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2691,Z6729,Z2691,Z2691⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1161 21),(R Z4858 u8 8),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2142 u10 10),Z5953,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨Z2900,Z7000,Z2900,Z2900⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3992 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1383 91),Z5103,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,Z6095,Z2367,Z2367⟩,⟨Z3096,(R Z7643 u99 99),Z3096,Z3096⟩⟩,⟨⟨(R u16 Z675 16),Z4364,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u30 Z1526 30),(R Z5436 u48 48),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2581,(R Z6588 u99 99),Z2581,Z2581⟩,⟨Z3263,(R (R Z7773 u99 99) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z971 91),Z4684,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z5668 u36 36) u56 56),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R u101 Z2729 101),Z6826,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3783,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4890 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),Z6006,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),Z7024,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4060,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1401 27),Z5146,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2403 u48 48),Z6286,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R u121 Z3138 121),(R Z7662 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4460,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1592 91),(R Z5467 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,(R Z6612 u104 104),Z2621,Z2621⟩,⟨Z3299,(R Z7795 u99 99),Z3299,Z3299⟩⟩,⟨⟨Z1014,(R (R Z4741 u8 8) u36 36),Z1014,Z1014⟩,⟨(R u101 Z1892 101),(R Z5733 u48 48),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2788,(R Z6854 u99 99),Z2788,Z2788⟩,Z3563⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3823,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1241,(R Z4956 u36 36),Z1241,Z1241⟩,⟨(R u37 Z2287 37),Z6054,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2951 57),Z7338,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4176 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 Z1450 30),(R Z5261 u48 48),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6482,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3187,Z7685,Z3187,Z3187⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4536,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5503 u56 56),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2675,Z6667,Z2675,Z2675⟩,⟨Z3315,Z7833,Z3315,Z3315⟩⟩,⟨⟨Z1034,(R (R Z4792 u8 8) u48 48),Z1034,Z1034⟩,⟨(R u37 Z1959 37),(R Z5774 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2805,Z6878,Z2805,Z2805⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u30 Z1110 30),(R (R Z4839 u8 8) u36 36),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u121 Z2096 121),(R Z5850 u48 48),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2855,Z6977,Z2855,Z2855⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3880,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1307,(R (R Z5038 u48 48) u56 56),Z1307,Z1307⟩,⟨(R (R Z2350 u38 38) u48 48),Z6082,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7372 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z645,Z4308,Z645,Z645⟩,⟨(R u30 Z1511 30),Z5392,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2564 u18 18),Z6560,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3239,Z7758,Z3239,Z3239⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z4636 u56 56),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1752,(R (R Z5634 u48 48) u56 56),Z1752,Z1752⟩,⟨Z2695,(R Z6770 u99 99),Z2695,Z2695⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3747,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u71 Z1182 71),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2160,Z5966,Z2160,Z2160⟩,⟨(R Z2909 u104 104),(R Z7005 u99 99),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4008 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),(R Z5128 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2371,Z6248,Z2371,Z2371⟩,⟨(R Z3102 u108 108),Z7648,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(R Z4396 u48 48),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨(R u27 Z1559 27),(R Z5447 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2585 82),(R Z6592 u99 99),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3271,(R Z7783 u99 99),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z982 91),Z4700,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z5691 u48 48),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u101 Z2740 101),(R Z6840 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3521⟩⟩,⟨⟨⟨Z172,Z3792,Z172,Z172⟩,⟨Z1228,(R (R Z4898 u8 8) u56 56),Z1228,Z1228⟩,⟨(R u44 Z2227 44),Z6014,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2939 121),Z7028,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z512,(R Z4084 u36 36),Z512,Z512⟩,⟨(R u91 Z1422 91),(R Z5165 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,(R Z6458 u99 99),Z2415,Z2415⟩,⟨(R u121 Z3149 121),(R Z7666 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4480,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1603,(R Z5471 u36 36),Z1603,Z1603⟩,⟨Z2642,(R Z6620 u104 104),Z2642,Z2642⟩,⟨Z3303,(R Z7805 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u82 Z1019 82),(R Z4753 u8 8),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1898 101),(R Z5737 u48 48),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2793,(R Z6859 u104 104),Z2793,Z2793⟩,Z3572⟩⟩,⟨⟨⟨Z287,Z3833,Z287,Z287⟩,⟨Z1245,Z4982,Z1245,Z1245⟩,⟨(R u37 Z2296 37),Z6062,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2955 57),Z7342,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4204,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u21 Z1461 21),(R Z5297 u48 48),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u57 Z2490 57),(R Z6534 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3198,(R Z7735 u99 99),Z3198,Z3198⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4552,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R Z1657 u80 80),Z5508,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2679,Z6692,Z2679,Z2679⟩,⟨Z3341,Z7838,Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1046 21),(R Z4802 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1970 37),(R Z5780 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z6882,Z2824,Z2824⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3701,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1134 82),(R (R Z4849 u8 8) u36 36),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2112,(R Z5857 u56 56),Z2112,Z2112⟩,⟨Z2886,Z6981,Z2886,Z2886⟩⟩,⟨⟨(R u71 Z382 71),Z3885,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z5078 u36 36),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6086,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7376 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4324,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1516 30),(R Z5401 u48 48),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2570,(R (R Z6570 u99 99) u104 104),Z2570,Z2570⟩,⟨Z3247,Z7763,Z3247,Z3247⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4656 u48 48),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R Z1763 u66 66),Z5654,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2699,Z6776,Z2699,Z2699⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3753,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u71 Z1194 71),(R (R Z4876 u8 8) u48 48),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2164 u108 108),Z5989,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2916 57),(R Z7010 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4020 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1392 91),Z5136,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2378,(R Z6260 u99 99),Z2378,Z2378⟩,⟨(R u57 Z3111 57),(R (R Z7652 u99 99) u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4416,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1571 27),(R Z5457 u48 48),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,(R Z6600 u99 99),Z2594,Z2594⟩,⟨(R (R Z3290 u48 48) u56 56),(R Z7787 u99 99),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨Z996,(R Z4716 u56 56),Z996,Z996⟩,⟨(R u37 Z1880 37),(R Z5712 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,Z6845,Z2771,Z2771⟩,Z3536⟩⟩,⟨⟨⟨Z185,Z3811,Z185,Z185⟩,⟨Z1232,(R Z4902 u8 8),Z1232,Z1232⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6020,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 Z2943 121),Z7032,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4112,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),(R Z5177 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2430,(R Z6463 u104 104),Z2430,Z2430⟩,⟨(R u30 Z3167 30),Z7676,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u71 Z768 71),Z4504,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u30 (R u16 Z1620 16) 30),(R Z5484 u56 56),(R u30 (R u16 Z1620 16) 30),(R u30 (R u16 Z1620 16) 30)⟩,⟨Z2647,(R Z6626 u104 104),Z2647,Z2647⟩,⟨Z3307,(R Z7809 u104 104),Z3307,Z3307⟩⟩,⟨⟨(R u82 Z1026 82),(R (R Z4764 u8 8) u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1936 101),(R (R Z5754 u36 36) u48 48),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2797,Z6869,Z2797,Z2797⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3840,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1249,Z4990,Z1249,Z1249⟩,⟨(R u101 Z2310 101),(R Z6066 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),Z7357,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4240 u56 56),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R Z1496 u94 94),Z5341,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2525 121),(R Z6540 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3207 u94 94),(R Z7739 u99 99),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4568 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5546 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2683,Z6719,Z2683,Z2683⟩,⟨Z3355,Z7846,Z3355,Z3355⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4816 u8 8) u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5792 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2833,(R Z6923 u99 99),Z2833,Z2833⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z4854 u8 8),Z1148,Z1148⟩,⟨(R u44 Z2128 44),(R Z5871 u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2892,Z6996,Z2892,Z2892⟩⟩,⟨⟨Z406,(R Z3980 u8 8),Z406,Z406⟩,⟨(R u91 Z1379 91),(R Z5095 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,Z6091,Z2361,Z2361⟩,⟨(R u44 Z3069 44),Z7386,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z670 u69 69),Z4348,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1522 30),(R Z5412 u56 56),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u82 Z2577 82),(R Z6580 u99 99),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3258,Z7768,Z3258,Z3258⟩⟩,⟨⟨(R u27 Z954 27),(R Z4668 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1788 u36 36),Z5660,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2714 37),(R Z6820 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3473⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3767,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1203,(R (R (R Z4885 u8 8) u48 48) u56 56),Z1203,Z1203⟩,⟨(R u44 Z2179 44),(R Z5996 u99 99),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2931 121),(R Z7014 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4040 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1397 27),(R Z5141 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,Z6270,Z2382,Z2382⟩,⟨Z3129,(R Z7657 u99 99),Z3129,Z3129⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4436,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u91 Z1585 91),Z5463,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,(R Z6608 u104 104),Z2606,Z2606⟩,⟨Z3294,(R Z7791 u99 99),Z3294,Z3294⟩⟩,⟨⟨(R Z1010 u18 18),Z4732,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5723,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2778 u38 38),(R Z6850 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3547⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3817,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1236,Z4910,Z1236,Z1236⟩,⟨(R u37 Z2278 37),Z6037,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2947 57),Z7333,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4152 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),(R Z5189 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2434,Z6474,Z2434,Z2434⟩,⟨(R u30 Z3174 30),Z7680,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u16 Z780 16),Z4520,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1625 16),(R Z5493 u48 48),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2662,Z6662,Z2662,Z2662⟩,⟨Z3311,(R Z7813 u104 104),Z3311,Z3311⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4786 u8 8),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1940 101),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2801,Z6873,Z2801,Z2801⟩,Z3602⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3859,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1253,(R Z5005 u48 48),Z1253,Z1253⟩,⟨(R u101 Z2317 101),(R Z6070 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2979 121),(R (R Z7362 u99 99) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,Z4272,Z618,Z618⟩,⟨(R u30 Z1502 30),Z5371,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2541,Z6548,Z2541,Z2541⟩,⟨Z3211,(R Z7744 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u82 Z913 82),(R Z4584 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5587,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2687,Z6725,Z2687,Z2687⟩,Z3373⟩,⟨⟨Z1095,(R Z4829 u8 8),Z1095,Z1095⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R Z5819 u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2839,Z6928,Z2839,Z2839⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 (R u21 Z1104 21) 30),(R Z4836 u8 8),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u57 Z2076 57),(R (R Z5847 u48 48) u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2852,(R Z6973 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z346 71),Z3868,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5022 u48 48),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2335,Z6079,Z2335,Z2335⟩,⟨Z2999,(R Z7368 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z642 u5 5),Z4296,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u30 Z1507 30),(R Z5379 u36 36),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2555,Z6557,Z2555,Z2555⟩,⟨Z3234,Z7755,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z922 82),Z4616,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5606,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2692,Z6730,Z2692,Z2692⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1163 21),(R (R (R Z4861 u8 8) u36 36) u48 48),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2148,Z5954,Z2148,Z2148⟩,⟨Z2903,(R (R Z7001 u99 99) u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3996 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1384 91),Z5113,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,Z6096,Z2368,Z2368⟩,⟨(R Z3099 u108 108),(R Z7644 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u30 Z679 30),Z4368,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨(R u82 Z2582 82),(R Z6589 u99 99),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3264,(R (R Z7774 u99 99) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z973 91),Z4688,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5669 u36 36),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u101 Z2732 101),Z6827,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3515⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3784,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4891 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6007,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2936 121),Z7025,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4064,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1402 27),(R (R Z5150 u36 36) u48 48),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2404 u48 48),Z6288,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R u121 Z3142 121),(R Z7663 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4464,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1596 91),(R Z5468 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2627,(R Z6614 u104 104),Z2627,Z2627⟩,⟨Z3300,(R Z7796 u99 99),Z3300,Z3300⟩⟩,⟨⟨(R Z1015 u18 18),(R (R Z4744 u8 8) u48 48),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1894 101),(R (R Z5734 u48 48) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2790,(R Z6855 u99 99),Z2790,Z2790⟩,Z3564⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3824,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1242,(R Z4962 u56 56),Z1242,Z1242⟩,⟨(R u37 Z2290 37),Z6055,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2952 57),Z7339,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z560,Z4180,Z560,Z560⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5264 u56 56),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6484,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3192,Z7686,Z3192,Z3192⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),(R Z4540 u56 56),(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨(R Z1654 u94 94),(R Z5504 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2676,Z6668,Z2676,Z2676⟩,⟨Z3316,Z7834,Z3316,Z3316⟩⟩,⟨⟨Z1035,(R (R Z4795 u8 8) u56 56),Z1035,Z1035⟩,⟨(R u37 Z1960 37),(R (R Z5775 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2806,Z6879,Z2806,Z2806⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3692,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1111,(R (R Z4842 u8 8) u48 48),Z1111,Z1111⟩,⟨(R u121 Z2102 121),(R Z5851 u48 48),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2856,Z6978,Z2856,Z2856⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3881,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z5039 u48 48),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6083,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7373 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z647,Z4312,Z647,Z647⟩,⟨(R u30 Z1512 30),(R Z5393 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2565 u18 18),Z6562,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3240,Z7759,Z3240,Z3240⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4644,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1760 u66 66),(R Z5636 u48 48),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2696,(R Z6771 u104 104),Z2696,Z2696⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1183,(R (R Z4865 u8 8) u36 36),Z1183,Z1183⟩,⟨(R u74 Z2161 74),Z5981,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R Z2910 u104 104),(R Z7006 u99 99),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4011 u8 8) u36 36),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1389 91),(R Z5131 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,Z6254,Z2374,Z2374⟩,⟨(R Z3103 u108 108),Z7649,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 Z686 16),Z4404,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1560 27),(R Z5450 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2586 82),(R Z6594 u99 99),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3277,(R Z7784 u99 99),Z3277,Z3277⟩⟩,⟨⟨Z985,Z4704,Z985,Z985⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5692 u48 48),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2748 u85 85),Z6842,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3522⟩⟩,⟨⟨⟨Z174,Z3795,Z174,Z174⟩,⟨Z1229,(R (R Z4899 u8 8) u56 56),Z1229,Z1229⟩,⟨(R u44 Z2233 44),Z6017,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),Z7029,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4096 u48 48),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),(R Z5168 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2418,(R Z6460 u99 99),Z2418,Z2418⟩,⟨(R u121 Z3150 121),Z7673,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4488 u48 48),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1606,(R Z5477 u56 56),Z1606,Z1606⟩,⟨(R Z2644 u99 99),(R Z6622 u104 104),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3304,(R Z7806 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z1021,(R Z4757 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1899 101),(R Z5747 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R Z6860 u104 104),Z2794,Z2794⟩,Z3574⟩⟩,⟨⟨⟨Z288,Z3835,Z288,Z288⟩,⟨Z1246,Z4983,Z1246,Z1246⟩,⟨Z2299,Z6063,Z2299,Z2299⟩,⟨(R u57 Z2956 57),(R Z7353 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4212,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u21 Z1467 21),(R Z5317 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2511,(R Z6536 u99 99),Z2511,Z2511⟩,⟨Z3201,(R Z7736 u99 99),Z3201,Z3201⟩⟩,⟨⟨Z830,(R Z4556 u36 36),Z830,Z830⟩,⟨(R (R Z1658 u80 80) u94 94),Z5527,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2680,Z6702,Z2680,Z2680⟩,⟨Z3351,Z7840,Z3351,Z3351⟩⟩,⟨⟨(R u21 Z1051 21),(R (R Z4803 u8 8) u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1972 37),(R (R Z5783 u36 36) u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),Z6883,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,(R Z4851 u8 8),Z1137,Z1137⟩,⟨Z2117,(R Z5863 u56 56),Z2117,Z2117⟩,⟨Z2887,(R Z6992 u99 99),Z2887,Z2887⟩⟩,⟨⟨(R u71 Z385 71),Z3888,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u27 Z1364 27),Z5088,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2356,Z6088,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7383,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4328,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1518 30),(R Z5402 u48 48),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u82 Z2571 82),(R (R Z6571 u99 99) u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3251,Z7764,Z3251,Z3251⟩⟩,⟨⟨Z936,(R (R Z4659 u48 48) u56 56),Z936,Z936⟩,⟨Z1782,(R Z5656 u48 48),Z1782,Z1782⟩,⟨Z2700,Z6777,Z2700,Z2700⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1196 u85 85),(R (R Z4879 u8 8) u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,Z5990,Z2170,Z2170⟩,⟨(R u57 Z2923 57),(R Z7011 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4024 u8 8) u48 48),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1393 91),(R Z5138 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2379,(R Z6262 u104 104),Z2379,Z2379⟩,⟨(R u57 Z3112 57),(R Z7654 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4424,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1572 27),(R Z5460 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2597,(R Z6605 u104 104),Z2597,Z2597⟩,⟨Z3291,(R Z7788 u99 99),Z3291,Z3291⟩⟩,⟨⟨Z1006,(R Z4720 u56 56),Z1006,Z1006⟩,⟨(R u37 Z1882 37),(R (R Z5713 u36 36) u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6846,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3539⟩⟩,⟨⟨⟨Z186,Z3813,Z186,Z186⟩,⟨Z1233,(R Z4903 u8 8),Z1233,Z1233⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6022,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u121 Z2944 121),Z7033,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z5181,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2431,(R Z6464 u104 104),Z2431,Z2431⟩,⟨(R u30 Z3171 30),Z7677,(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩,⟨⟨(R u71 Z770 71),Z4508,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u30 Z1621 30),(R (R Z5490 u48 48) u56 56),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2649,(R Z6628 u104 104),Z2649,Z2649⟩,⟨Z3308,(R Z7810 u104 104),Z3308,Z3308⟩⟩,⟨⟨(R u82 Z1027 82),(R Z4771 u8 8),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1937 101),(R (R Z5757 u36 36) u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2798,Z6870,Z2798,Z2798⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3841,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1250,Z4991,Z1250,Z1250⟩,⟨(R u101 Z2311 101),(R Z6067 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2976 121),Z7358,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4244,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5352,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u121 Z2529 121),Z6545,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3208 u94 94),(R Z7740 u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4572 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5547 u36 36) u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2684,Z6721,Z2684,Z2684⟩,⟨Z3357,Z7849,Z3357,Z3357⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4826 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z5798 u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2834,(R Z6924 u104 104),Z2834,Z2834⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1149 21),(R (R Z4855 u8 8) u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2129 44),Z5874,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2894,Z6997,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z417 1),(R Z3984 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1380 91),Z5096,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,Z6092,Z2362,Z2362⟩,⟨Z3074,Z7390,Z3074,Z3074⟩⟩,⟨⟨Z671,Z4352,Z671,Z671⟩,⟨(R u30 Z1523 30),(R Z5427 u56 56),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2578,(R Z6582 u99 99),Z2578,Z2578⟩,⟨Z3259,(R (R Z7770 u99 99) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z964 91),(R Z4672 u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1789 u36 36),Z5661,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6821 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1206,(R (R Z4886 u8 8) u48 48),Z1206,Z1206⟩,⟨Z2181,(R Z5998 u104 104),Z2181,Z2181⟩,⟨(R u121 Z2932 121),(R Z7015 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4044 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1398 27),Z5143,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2394,Z6272,Z2394,Z2394⟩,⟨(R u121 Z3132 121),(R Z7658 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z724,(R Z4444 u48 48),Z724,Z724⟩,⟨(R u91 Z1586 91),(R Z5464 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2613,(R Z6609 u104 104),Z2613,Z2613⟩,⟨Z3295,(R Z7792 u99 99),Z3295,Z3295⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4736 u8 8),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1889 101),(R Z5725 u48 48),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6851 u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3548⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3818,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1237,(R Z4911 u36 36),Z1237,Z1237⟩,⟨(R u37 Z2281 37),Z6038,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2948 57),(R Z7334 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4156,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,Z5211,Z1446,Z1446⟩,⟨Z2464,Z6476,Z2464,Z2464⟩,⟨Z3175,Z7681,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z783 16),Z4524,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1626 16),Z5494,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6664,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3312,(R Z7815 u104 104),Z3312,Z3312⟩⟩,⟨⟨(R u82 Z1031 82),(R Z4787 u8 8),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1941 101),(R (R Z5771 u36 36) u48 48),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2802,Z6874,Z2802,Z2802⟩,Z3603⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5008 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),(R Z6071 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2980 121),(R Z7364 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,(R Z4276 u36 36),Z621,Z621⟩,⟨(R u30 Z1503 30),(R (R Z5375 u36 36) u48 48),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2544,Z6550,Z2544,Z2544⟩,⟨Z3219,(R Z7745 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u82 Z914 82),(R Z4588 u36 36),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5591 u48 48),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2688,Z6726,Z2688,Z2688⟩,Z3375⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),(R Z4830 u8 8),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z5820 u48 48),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2840,Z6929,Z2840,Z2840⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1105 21),(R Z4837 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2086,(R (R Z5848 u48 48) u56 56),Z2086,Z2086⟩,⟨Z2853,(R Z6974 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3870,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5029 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7369 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4300 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u30 Z1509 30),(R Z5383 u48 48),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2558,Z6558,Z2558,Z2558⟩,⟨Z3235,Z7756,Z3235,Z3235⟩⟩,⟨⟨(R u82 Z924 82),(R Z4624 u48 48),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1737 u38 38),(R Z5608 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2693,Z6767,Z2693,Z2693⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1173 u7 7),(R (R Z4862 u8 8) u36 36),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u74 Z2150 74),Z5955,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z2906 u104 104),(R Z7003 u99 99),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4000 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),(R Z5120 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2369,Z6100,Z2369,Z2369⟩,⟨Z3100,Z7646,Z3100,Z3100⟩⟩,⟨⟨Z680,Z4380,Z680,Z680⟩,⟨(R u27 Z1554 27),Z5443,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2583 82),(R Z6590 u99 99),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3265,(R (R Z7775 u99 99) u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z977 91),Z4692,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5682,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u101 Z2734 101),Z6828,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3786,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4894 u8 8) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6008,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2937 121),Z7026,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4072,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1403 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2406 u48 48),Z6454,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R u121 Z3143 121),(R Z7664 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4472,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1597 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2633,(R Z6616 u104 104),Z2633,Z2633⟩,⟨Z3301,(R Z7803 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u82 Z1016 82),(R (R Z4747 u8 8) u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1895 101),(R Z5735 u48 48),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2791,(R Z6857 u104 104),Z2791,Z2791⟩,Z3566⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3825,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1243,Z4980,Z1243,Z1243⟩,⟨(R u37 Z2291 37),Z6056,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2953 57),Z7340,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,Z4184,Z565,Z565⟩,⟨(R u30 (R u21 Z1456 21) 30),(R Z5269 u36 36),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6488,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3195,Z7687,Z3195,Z3195⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z4544,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5506,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2677,Z6680,Z2677,Z2677⟩,⟨Z3322,Z7835,Z3322,Z3322⟩⟩,⟨⟨Z1040,(R Z4797 u8 8),Z1040,Z1040⟩,⟨(R u37 Z1961 37),(R Z5776 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2817,Z6880,Z2817,Z2817⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1115 30),(R (R Z4845 u8 8) u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2106 121),(R Z5852 u48 48),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2857,Z6979,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3882,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5058,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6084,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7374 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z654,Z4316,Z654,Z654⟩,⟨(R u30 Z1513 30),(R (R Z5399 u48 48) u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2567 u18 18),Z6564,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3245,Z7760,Z3245,Z3245⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4648,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1761 u66 66),(R Z5637 u48 48),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2697,Z6773,Z2697,Z2697⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u71 Z1184 71),(R (R Z4866 u8 8) u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u74 Z2162 74),Z5982,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R Z2911 u104 104),(R Z7007 u99 99),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4012 u8 8) u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1390 91),Z5132,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,Z6256,Z2376,Z2376⟩,⟨Z3105,Z7650,Z3105,Z3105⟩⟩,⟨⟨(R u30 (R u16 Z687 16) 30),(R Z4408 u56 56),(R u30 (R u16 Z687 16) 30),(R u30 (R u16 Z687 16) 30)⟩,⟨(R u27 Z1564 27),Z5452,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u82 Z2587 82),(R Z6596 u99 99),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7785 u99 99),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨Z989,Z4708,Z989,Z989⟩,⟨(R u37 Z1878 37),Z5701,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2753,Z6843,Z2753,Z2753⟩,Z3524⟩⟩,⟨⟨⟨Z176,Z3799,Z176,Z176⟩,⟨Z1230,(R (R Z4900 u8 8) u56 56),Z1230,Z1230⟩,⟨(R u44 Z2239 44),Z6018,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2941 121),Z7030,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4104,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),(R (R Z5174 u48 48) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2424,(R Z6461 u104 104),Z2424,Z2424⟩,⟨Z3155,Z7674,Z3155,Z3155⟩⟩,⟨⟨(R u71 Z765 71),Z4496,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u16 Z1614 16),Z5479,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2645 u99 99),(R Z6623 u104 104),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3305,(R Z7807 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z1022,(R (R Z4758 u8 8) u36 36),Z1022,Z1022⟩,⟨(R u101 Z1901 101),(R Z5748 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2795,(R Z6861 u104 104),Z2795,Z2795⟩,Z3575⟩⟩,⟨⟨⟨Z289,Z3837,Z289,Z289⟩,⟨Z1247,(R Z4987 u56 56),Z1247,Z1247⟩,⟨(R u101 Z2304 101),Z6064,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),(R Z7354 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4224,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5321,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u121 Z2516 121),(R Z6538 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3205,(R Z7737 u99 99),Z3205,Z3205⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4560 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1659,(R Z5538 u56 56),Z1659,Z1659⟩,⟨Z2681,Z6704,Z2681,Z2681⟩,⟨Z3352,Z7843,Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1057 21),(R (R Z4806 u8 8) u48 48),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1998 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2829 u56 56),Z6920,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1140 82),(R (R Z4852 u8 8) u48 48),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2118 44),(R Z5869 u56 56),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2889,(R Z6993 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z391,Z3890,Z391,Z391⟩,⟨(R u27 Z1377 27),Z5091,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,Z6089,Z2358,Z2358⟩,⟨Z3052,Z7384,Z3052,Z3052⟩⟩,⟨⟨(R Z668 u69 69),(R Z4332 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1519 30),(R Z5404 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2573,(R (R Z6572 u99 99) u104 104),Z2573,Z2573⟩,⟨Z3252,Z7766,Z3252,Z3252⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4660 u48 48) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1786 u36 36),Z5658,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2703 37),Z6778,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R (R Z4883 u8 8) u48 48),Z1201,Z1201⟩,⟨(R u44 Z2172 44),Z5991,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2929 57),(R Z7012 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4028 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1394,Z5139,Z1394,Z1394⟩,⟨Z2380,(R Z6263 u104 104),Z2380,Z2380⟩,⟨(R u57 Z3117 57),(R Z7655 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z706,Z4428,Z706,Z706⟩,⟨(R u91 Z1580 91),Z5461,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,(R Z6606 u104 104),Z2600,Z2600⟩,⟨Z3292,(R Z7789 u99 99),Z3292,Z3292⟩⟩,⟨⟨Z1007,Z4724,Z1007,Z1007⟩,⟨(R u37 Z1883 37),(R Z5718 u48 48),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6847,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3545⟩⟩,⟨⟨⟨Z187,Z3814,Z187,Z187⟩,⟨Z1234,Z4906,Z1234,Z1234⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z6024,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u121 Z2945 121),Z7034,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),(R Z5187 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2432,Z6470,Z2432,Z2432⟩,⟨Z3172,Z7678,Z3172,Z3172⟩⟩,⟨⟨(R Z773 u80 80),Z4512,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u30 (R u16 Z1622 16) 30),(R Z5491 u48 48),(R u30 (R u16 Z1622 16) 30),(R u30 (R u16 Z1622 16) 30)⟩,⟨Z2651,Z6654,Z2651,Z2651⟩,⟨Z3309,(R Z7811 u104 104),Z3309,Z3309⟩⟩,⟨⟨(R u82 Z1028 82),(R Z4776 u8 8),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1938 101),(R (R Z5761 u36 36) u48 48),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2799,Z6871,Z2799,Z2799⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3854,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1251,(R Z4992 u36 36),Z1251,Z1251⟩,⟨(R u101 Z2313 101),(R Z6068 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2977 121),Z7359,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4252,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5358,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2532 121),Z6546,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3209 u94 94),(R Z7742 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4576 u36 36) u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5568 u48 48) u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2685,(R Z6722 u99 99),Z2685,Z2685⟩,⟨Z3359,Z7850,Z3359,Z3359⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4827 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z5799 u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2836,Z6926,Z2836,Z2836⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1150 21),(R Z4856 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2131 44),Z5878,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2896,Z6998,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z421 1),(R Z3988 u8 8),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u91 Z1381 91),(R Z5098 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,Z6093,Z2365,Z2365⟩,⟨Z3089,Z7392,Z3089,Z3089⟩⟩,⟨⟨(R u16 Z673 16),(R Z4356 u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u30 Z1524 30),Z5431,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2579,(R Z6584 u99 99),Z2579,Z2579⟩,⟨Z3260,(R (R Z7771 u99 99) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z967 91),Z4676,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1791,(R (R Z5665 u36 36) u48 48),Z1791,Z1791⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6823,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3508⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨Z1212,(R (R Z4887 u8 8) u48 48),Z1212,Z1212⟩,⟨Z2209,(R Z6000 u104 104),Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z7022,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4048 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1399 27),(R Z5144 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2395,Z6282,Z2395,Z2395⟩,⟨(R u121 Z3136 121),(R Z7659 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z725 16),Z4452,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1590 91),(R Z5465 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2616,(R Z6610 u104 104),Z2616,Z2616⟩,⟨Z3296,(R Z7793 u99 99),Z3296,Z3296⟩⟩,⟨⟨(R Z1012 u18 18),(R Z4738 u8 8),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u101 Z1890 101),(R Z5728 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2781,(R Z6852 u99 99),Z2781,Z2781⟩,Z3550⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3820,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1238,(R Z4914 u48 48),Z1238,Z1238⟩,⟨(R u37 Z2284 37),Z6040,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2949 57),(R Z7335 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4160,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,(R Z5215 u48 48),Z1447,Z1447⟩,⟨(R (R Z2482 u104 104) u108 108),Z6478,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u30 Z3178 30),Z7682,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4528 u48 48),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1641,Z5496,Z1641,Z1641⟩,⟨(R (R Z2672 u36 36) u56 56),Z6665,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3313,(R Z7816 u104 104),Z3313,Z3313⟩⟩,⟨⟨Z1032,(R Z4788 u8 8),Z1032,Z1032⟩,⟨(R Z1957 u104 104),(R (R Z5772 u36 36) u48 48),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2803,Z6875,Z2803,Z2803⟩,Z3613⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3862,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5010,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),(R Z6072 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2981 121),(R Z7365 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z628,Z4284,Z628,Z628⟩,⟨(R u30 Z1504 30),(R Z5376 u36 36),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2547,Z6552,Z2547,Z2547⟩,⟨Z3226,(R Z7746 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u82 Z916 82),(R Z4596 u48 48),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1712,Z5596,Z1712,Z1712⟩,⟨Z2689,Z6727,Z2689,Z2689⟩,Z3376⟩,⟨⟨(R u21 Z1098 21),(R (R Z4831 u8 8) u48 48),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z5832 u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2841,Z6930,Z2841,Z2841⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43220 ok43220)
