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
private def s34745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 6778429481) (lf 1144008873822109724) (lf 6778429481) (lf 6778429481)) (node (lf 5436416009) (lf 990906279244038224) (lf 5436416009) (lf 5436416009)) (node (lf 141303419117745) (lf 8117504229121800667168) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 900812294652502150) (lf 783712106397941788) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62126769446953) (lf 9371954888128416448552) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376104027) (lf 7674638242969750470664) (lf 6376104027) (lf 6376104027)) (node (lf 70926889558109) (lf 140751448047696) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10671546515) (lf 98966515908636) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 9298240000213807661152) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 8191147079233580695564) (lf 70925010329633) (lf 70925010329633)) (lf 116061638510494949099438144)) (node (node (lf 121506840682637) (lf 138551887888456) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341567) (lf 16577052686) (lf 17114341567) (lf 17114341567)) (node (lf 893035) (lf 122055320911886) (lf 893035) (lf 893035)) (lf 3440927))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 8486529180390187106332) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 15839158380) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7674737344151785357360) (lf 1859763) (lf 1859763))) (node (node (lf 1216014783430647814) (lf 1134993976845107230) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 483379) (lf 1080966176693944378) (lf 483379) (lf 483379)) (node (lf 12839492374438441861148) (lf 9445624753240890982408) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719037)) (node (node (lf 88520954929289) (lf 102265856147496) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548349) (lf 1112470480947937288) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 8707800028486463782924) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9482770506747171700960)) (node (node (lf 6375596055) (lf 139654083887216) (lf 6375596055) (lf 6375596055)) (node (lf 96718788228421268019740704) (lf 990873289868673044) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132507057873125) (lf 8117360107336654782484) (lf 132507057873125) (lf 132507057873125)) (lf 3260715))) (node (node (node (lf 2617319431) (lf 3309953) (lf 2617319431) (lf 2617319431)) (node (lf 7181131823) (lf 1144008873956327454) (lf 7181131823) (lf 7181131823)) (node (lf 16107839688) (lf 9445363544462503018504) (lf 16107839688) (lf 16107839688)) (node (lf 16980549813) (lf 108864268189756) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 1116994971498381370) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 1080989266438127716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135028616763703452) (lf 5460875833932270125068) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 115457138711704186634616894)) (node (node (lf 6107389983) (lf 13423181896) (lf 6107389983) (lf 6107389983)) (node (lf 103916399665325) (lf 639588116323221516) (lf 103916399665325) (lf 103916399665325)) (node (lf 893029) (lf 8117234003248553295886) (lf 893029) (lf 893029)) (lf 3383707)) (node (node (lf 1318945) (lf 7084360455804573614104) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 936847140595564592) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17114734823) (lf 8117504222524730900500) (lf 17114734823) (lf 17114734823)) (lf 3178813))) (node (node (node (lf 22541666164743) (lf 13422911560) (lf 22541666164743) (lf 22541666164743)) (node (lf 3288719399) (lf 7084387486198430908456) (lf 3288719399) (lf 3288719399)) (node (lf 14295916693) (lf 7674512142180183867400) (lf 14295916693) (lf 14295916693)) (node (lf 136905708437688) (lf 8117504250012521594950) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136348821) (lf 1144050654123114616) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023591) (lf 9150593972437638709312) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 8117234002149041668108) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808609)) (node (node (lf 6241361933) (lf 123157785346106) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808194401632412) (lf 990890333708189708) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121016361) (lf 8191147080333092323342) (lf 8121016361) (lf 8121016361)) (lf 3260687)) (node (node (lf 106113677910173) (lf 774711505353768988) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687948871) (lf 1112510066856788028) (lf 56630687948871) (lf 56630687948871)) (node (lf 70926084186193) (lf 96767761055776) (lf 70926084186193) (lf 70926084186193)) (lf 3260747)))) (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 160535408967684) (lf 7822284264148849655836) (lf 160535408967684) (lf 160535408967684)) (node (lf 14027399305) (lf 1112511167710609488) (lf 14027399305) (lf 14027399305)) (node (lf 2023669) (lf 120957017227296) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 900805696709787676) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678120) (lf 8855473075661373751336) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832853203) (lf 8707655911099364409352) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366109) (lf 8707863116264642429008) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 136349911810076) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 9372081019704308629600) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 8191201122429109239820) (lf 70925010214945) (lf 70925010214945)) (lf 141304358969569)) (node (node (lf 121508719730837) (lf 136354475212896) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819226783) (lf 1153019920428040206) (lf 12819226783) (lf 12819226783)) (node (lf 15906726115) (lf 9445723835731228196878) (lf 15906726115) (lf 15906726115)) (lf 3277089))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 401449) (lf 9150620974244193681436) (lf 401449) (lf 401449)) (node (lf 5302181903) (lf 1153042462899437660) (lf 5302181903) (lf 5302181903)) (node (lf 8389599349) (lf 8707755012281399296048) (lf 8389599349) (lf 8389599349))) (node (node (lf 86871016292486) (lf 98967590363188) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466515) (lf 1026926279700283456) (lf 1466515) (lf 1466515)) (node (lf 139103322218715) (lf 8707800026287440527368) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527069)) (node (node (lf 101715631349897) (lf 117659019165736) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064504349) (lf 846775145363636232) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564843680) (lf 129751768203276) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9482770504547611443392)) (node (node (lf 88521357582479) (lf 5829873772398985314328) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557171361) (lf 936836688792412192) (lf 106115557171361) (lf 106115557171361)) (node (lf 139104127639725) (lf 103364025614356) (lf 139104127639725) (lf 139104127639725)) (lf 3178801))) (node (node (node (lf 4764852231) (lf 10470121500) (lf 4764852231) (lf 4764852231)) (node (lf 19999309882) (lf 864785697729937448) (lf 19999309882) (lf 19999309882)) (node (lf 6107586579) (lf 6936615357632695353352) (lf 6107586579) (lf 6107586579)) (node (lf 991351) (lf 9445624781828193304636) (lf 991351) (lf 991351))) (node (node (lf 46731190542357) (lf 1116998270033264704) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515699) (lf 1144050656337707128) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 7674485122781442850828) (lf 69825498701911) (lf 69825498701911)) (lf 17249067231)) (node (node (lf 1270064576834289692) (lf 16107536496) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 106115557138605) (lf 806225706555179020) (lf 106115557138605) (lf 106115557138605)) (node (lf 1892455) (lf 6936696425724523053070) (lf 1892455) (lf 1892455)) (lf 3260681)) (node (node (lf 53328528793625) (lf 8855464059666025971736) (lf 53328528793625) (lf 53328528793625)) (node (lf 680003) (lf 11812134960) (lf 680003) (lf 680003)) (node (lf 15772475567) (lf 120956211920916) (lf 15772475567) (lf 15772475567)) (lf 3350935))) (node (node (node (lf 9740205152082650513412) (lf 16107266160) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524477583) (lf 8855301938875533361192) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416725) (lf 8707529810309797806088) (lf 16443416725) (lf 16443416725)) (node (lf 8523833403) (lf 120959567364166) (lf 8523833403) (lf 8523833403))) (node (node (lf 7822230218758660702340) (lf 92369177608216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 9298194946625347829824) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 6936696424625011425292) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 51129505521685) (lf 109964048269376) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592315) (lf 1153019920293822476) (lf 4362592315) (lf 4362592315)) (node (lf 7584129065) (lf 7674737325460087685134) (lf 7584129065) (lf 7584129065)) (lf 3195157)) (node (node (lf 106113677893785) (lf 8412471988117571960860) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023060679) (lf 1112503470458011718) (lf 127008023060679) (lf 127008023060679)) (node (lf 8657969201) (lf 103364830920736) (lf 8657969201) (lf 8657969201)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 9298023790048298139676) (lf 11745435815) (lf 11745435815)) (node (lf 745539) (lf 1112518864292118608) (lf 745539) (lf 745539)) (node (lf 2007219) (lf 8191345248612301635616) (lf 2007219) (lf 2007219))) (node (node (lf 147336437276676) (lf 1134992877333479452) (lf 147336437276676) (lf 147336437276676)) (node (lf 132503030833321) (lf 9372062974519473537064) (lf 132503030833321) (lf 132503030833321)) (node (lf 1126021967399051474) (lf 8191201120230085984264) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 141304224768237) (lf 129757136912476) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 18143619751945) (lf 102265185058846) (lf 18143619751945) (lf 18143619751945)) (node (lf 516155) (lf 9150666050922397696102) (lf 516155) (lf 516155)) (node (lf 123710025212065) (lf 108861046964236) (lf 123710025212065) (lf 123710025212065)) (lf 141304224751841)) (node (node (lf 990895282853224596) (lf 131956697071716) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 35738356260913) (lf 891811142442729492) (lf 35738356260913) (lf 35738356260913)) (node (lf 1941613) (lf 7305631310497920057364) (lf 1941613) (lf 1941613)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 9372080982320913285148) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396716473473078771784) (lf 5460866824533992112136) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566517) (lf 120958090969136) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 117659288035414) (lf 1204243) (lf 1204243)) (node (lf 7852236853) (lf 1135012670757371968) (lf 7852236853) (lf 7852236853)) (node (lf 139103053766813) (lf 129751499767816) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131228)) (node (node (lf 828746454143238280) (lf 131952670539816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311925) (lf 1112503466297262088) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 8707863078881247084556) (lf 15369789603) (lf 15369789603)) (lf 3227907)) (node (node (lf 122608365609119) (lf 7084252369413516525592) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197728417) (lf 12013797408) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104127590573) (lf 9445579723841686962196) (lf 139104127590573) (lf 139104127590573)) (lf 3309873))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884109) (lf 1080958479844114472) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 8117206978352254140424) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 129754989428796) (lf 2089207) (lf 2089207))) (node (node (lf 83417800140907063963435012) (lf 1135023663659057236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2023609) (lf 7822284277342989189172) (lf 2023609) (lf 2023609)) (node (lf 69825364353055) (lf 8707502790911056789516) (lf 69825364353055) (lf 69825364353055)) (lf 17114587327)) (node (node (lf 2214830101) (lf 131953073193006) (lf 2214830101) (lf 2214830101)) (node (lf 139101174472861) (lf 891811141905858572) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584145509) (lf 8117288046444081840142) (lf 7584145509) (lf 7584145509)) (lf 3195149)) (node (node (lf 53330676293661) (lf 9150666008041444212760) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369576581) (lf 891816092325429308) (lf 15369576581) (lf 15369576581)) (node (lf 131957100691630) (lf 8191345242015231868948) (lf 131957100691630) (lf 131957100691630)) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 702645114081869848) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702671) (lf 8412616109902717845544) (lf 11879702671) (lf 11879702671)) (node (lf 122609976631495) (lf 7305631303900850290696) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598971) (lf 8191345269503022563398) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080579607) (lf 109961363914776) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 9298276011418640646208) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621446814) (lf 8117288045344570212364) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926889525345)) (node (node (lf 33537050976269) (lf 126456722931776) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341807) (lf 846775145766289422) (lf 4228341807) (lf 4228341807)) (node (lf 8121098313) (lf 8707754993589701623822) (lf 8121098313) (lf 8121098313)) (lf 3424537)) (node (node (lf 864779649745649816) (lf 810742501396086812) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 126458200129735) (lf 999907980940656710) (lf 126458200129735) (lf 126458200129735)) (node (lf 16175177937) (lf 9445579730438756728864) (lf 16175177937) (lf 16175177937)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 9150485866255372320796) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 14765416540) (lf 1925339) (lf 1925339)) (node (lf 2056419) (lf 9445732852826087604256) (lf 2056419) (lf 2056419))) (node (node (lf 94568470126730) (lf 864777999202385950) (lf 94568470126730) (lf 94568470126730)) (node (lf 1080969475564880044) (lf 864790096044884020) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725987057693) (lf 108860778528776) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 140753327095916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330428896601853558792) (lf 138549069316126) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004373065261234) (lf 806221308240166920) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345474257) (lf 9445624755439914237964) (lf 141302345474257) (lf 141302345474257)) (lf 141304224555201)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (node (lf 70922862567457) (lf 12013699092) (lf 70922862567457) (lf 70922862567457)) (node (lf 1639371844329750628) (lf 8191075026037589147668) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3326245))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 96768366002312) (lf 837764099294576670) (lf 96768366002312) (lf 96768366002312)) (node (lf 1513271053890756680) (lf 7674476113383164837896) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16712114389) (lf 8191345257408394657840) (lf 16712114389) (lf 16712114389))) (node (node (lf 10134659219) (lf 138550008963196) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 1080981569856733270) (lf 134702859460757) (lf 134702859460757)) (node (lf 139103053717661) (lf 9445723832432693313544) (lf 139103053717661) (lf 139103053717661)) (lf 9335178535360133824700)) (node (node (lf 3959660563) (lf 11678351406) (lf 3959660563) (lf 3959660563)) (node (lf 11658900736126696767516) (lf 1112510063367127048) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1053968771944571042) (lf 6936642382528994508814) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3318163)) (node (node (lf 999887088878010510) (lf 8412471985918548705304) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 141300197630113) (lf 1153019921635999776) (lf 141300197630113) (lf 141300197630113)) (node (lf 1135037413930598572) (lf 8191246162823429537812) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877965025420) (lf 8412499016312405999656) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 9445723861019995635772) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117110136283283) (lf 1144037459983581280) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564839) (lf 9298167921729048674362) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 6936642381429482881036) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841393)) (node (node (lf 1946329101) (lf 125356405981236) (lf 1946329101) (lf 1946329101)) (node (lf 139100905906333) (lf 9395658764) (lf 139100905906333) (lf 139100905906333)) (node (lf 8121098343) (lf 7305703364793423233038) (lf 8121098343) (lf 8121098343)) (lf 3326221)) (node (node (lf 10625756967207516225564) (lf 6641539521041959993372) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125358554284164) (lf 12617441340) (lf 125358554284164) (lf 125358554284164)) (node (lf 1974385) (lf 9445732846229017837588) (lf 1974385) (lf 1974385)) (lf 3227975))) (node (node (node (lf 756688309476966532) (lf 900803497686532120) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1450033) (lf 9298059825442386935848) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 8191075019440519381000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 9445795924111591833670) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 136349643374616) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 8855473093253559795784) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 7305703363693911605260) (lf 70925010329693) (lf 70925010329693)) (lf 70926621089857)) (node (node (lf 88521223348365) (lf 139650862661696) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341855) (lf 1112503466699915278) (lf 8523341855) (lf 8523341855)) (node (lf 13282196226605658701864) (lf 8191291195521168441358) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3244315)) (node (node (lf 1008911880453079192) (lf 1008900885000749084) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 1153057307581481030) (lf 1646665) (lf 1646665)) (node (lf 16174948529) (lf 8191246169420499304480) (lf 16174948529) (lf 16174948529)) (lf 3195229))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 160532187643908) (lf 7084360458003596869660) (lf 160532187643908) (lf 160532187643908)) (node (lf 14027399367) (lf 999913472794427443) (lf 14027399367) (lf 14027399367)) (node (lf 1153054011597390000) (lf 8191291205416773091360) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 900812294652502148) (lf 810733704162213916) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369129474381430824) (lf 8486529186987256873000) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 761947) (lf 96766150443016) (lf 761947) (lf 761947)) (node (lf 70926889492573) (lf 8191345275000580702288) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642899) (lf 105563585773596) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 9372026976508780085344) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 7305757406889440149516) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002361)) (node (node (lf 121508719763613) (lf 125359358771296) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819325103) (lf 990890333842407438) (lf 12819325103) (lf 12819325103)) (node (lf 876643) (lf 129751902421006) (lf 876643) (lf 876643)) (lf 3490079))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 8855464061865049227292) (lf 2751782921) (lf 2751782921)) (node (lf 6376005711) (lf 15838666860) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 108863462883376) (lf 1728691) (lf 1728691))) (node (node (lf 1216014783430770703) (lf 1144001176099864606) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482931) (lf 1135009372222488634) (lf 1482931) (lf 1482931)) (node (lf 12839492372788973043740) (lf 114358336749576) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224653533)) (node (node (lf 88520954912905) (lf 105564391079976) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026805) (lf 806232303356608520) (lf 35738222026805) (lf 35738222026805)) (node (lf 1013431976714698912) (lf 9445669791436188024844) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9482770506747171700928)) (node (node (lf 6375596047) (lf 138555109113976) (lf 6375596047) (lf 6375596047)) (node (lf 106115691323553) (lf 1062947928283119636) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057873069) (lf 8191147083631627206676) (lf 132507057873069) (lf 132507057873069)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 1138755) (lf 4764803079) (lf 4764803079)) (node (lf 19998916654) (lf 6862999530218191224862) (lf 19998916654) (lf 19998916654)) (node (lf 16107962577) (lf 5460875831733246869512) (lf 16107962577) (lf 16107962577)) (node (lf 16443547861) (lf 8117459208518689669180) (lf 16443547861) (lf 16443547861))) (node (node (lf 29138736029715) (lf 1135009370007896122) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098981675319574676) (lf 1117024660526923888) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1135030266232471708) (lf 5903597691702104670220) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 14093889002893308837950)) (node (node (lf 6107389971) (lf 14362706006) (lf 6107389971) (lf 6107389971)) (node (lf 139100906021045) (lf 806222408020246540) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676963) (lf 8191020979543525720078) (lf 15906676963) (lf 15906676963)) (lf 3178761)) (node (node (lf 18144022470681) (lf 7822284261949826400280) (lf 18144022470681) (lf 18144022470681)) (node (lf 9445602264933327044768) (lf 1112503468981616688) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175128751) (lf 8191291198819703324692) (lf 16175128751) (lf 16175128751)) (lf 3195197))) (node (node (node (lf 40134926082057) (lf 14228217940) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 8264979106917989695528) (lf 4228259887) (lf 4228259887)) (node (lf 16443482325) (lf 81372987424776) (lf 16443482325) (lf 16443482325)) (node (lf 140754200477880) (lf 8191291226307494019142) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6641530511650192507012) (lf 1144052853146370172) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023575) (lf 9298167925027583557696) (lf 2023575) (lf 2023575)) (node (lf 140202699612375) (lf 8191020978444014092300) (lf 140202699612375) (lf 140202699612375)) (lf 70927023808577)) (node (node (lf 6241624093) (lf 125356808634426) (lf 6241624093) (lf 6241624093)) (node (lf 9298010295745849426076) (lf 999897532962947084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6912811049) (lf 7305757407988951777294) (lf 6912811049) (lf 6912811049)) (lf 3293455)) (node (node (lf 123705863954589) (lf 6862945485923151052828) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 1153024870713393212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 70926084186161) (lf 8117360113933724549152) (lf 70926084186161) (lf 70926084186161)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 1315106070263562244) (lf 7896071240443822080028) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 114362699792520) (lf 1062963868517138483) (lf 114362699792520) (lf 114362699792520)) (node (lf 2056437) (lf 122056528871456) (lf 2056437) (lf 2056437))) (node (node (lf 147336437276676) (lf 954848892238331932) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155863667154984) (lf 9150620980841263448104) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16846135515) (lf 7305757404690416893960) (lf 16846135515) (lf 16846135515)) (node (lf 68726792364093) (lf 9445732879214366670928) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7895918115861830975622) (lf 92369580261406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 8855473108646722584676) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450596896) (lf 8707709956493916209164) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304358904001)) (node (node (lf 121508719730829) (lf 138553498501216) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 806232304161914900) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 8707863079980758712334) (lf 16846266603) (lf 16846266603)) (lf 3293473))) (node (node (node (lf 106501) (lf 3187075) (lf 106501) (lf 106501)) (node (lf 3825541129) (lf 9150666010240467468316) (lf 3825541129) (lf 3825541129)) (node (lf 6375989263) (lf 1153043562411065438) (lf 6375989263) (lf 6375989263)) (node (lf 8121131093) (lf 114361021104176) (lf 8121131093) (lf 8121131093))) (node (node (lf 95667109314694) (lf 102266125246522) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 1035933478955040832) (lf 1482805) (lf 1482805)) (node (lf 123709890977949) (lf 9445669789237164769288) (lf 123709890977949) (lf 123709890977949)) (lf 139104664527037)) (node (node (lf 6789122479188201341064) (lf 123156577386536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860085) (lf 891811141637423112) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214430625952) (lf 140746884644876) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 9482761497348356702400)) (node (node (lf 122606352326807) (lf 6198808653873847435288) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197728441) (lf 936847139521822752) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104396091621) (lf 8117414150532183326740) (lf 139104396091621) (lf 139104396091621)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 10604339230) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 900814494748966952) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 7305550239107557474312) (lf 14430150867) (lf 14430150867)) (node (lf 1040503) (lf 114361826410556) (lf 1040503) (lf 1040503))) (node (node (lf 46732801155093) (lf 1135012668542779456) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 1144052855360962684) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 78074720927756) (lf 53332690001951) (lf 53332690001951)) (lf 17249067199)) (node (node (lf 1270064576834273298) (lf 16644407416) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 139101174472885) (lf 806241099718197260) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007367) (lf 7305631307199385174030) (lf 15504007367) (lf 15504007367)) (lf 3293449)) (node (node (lf 53330676293663) (lf 9150611964845915668504) (lf 53330676293663) (lf 53330676293663)) (node (lf 811075) (lf 990890336124108848) (lf 811075) (lf 811075)) (node (lf 17114685615) (lf 122055723565076) (lf 17114685615) (lf 17114685615)) (lf 3375425))) (node (node (node (lf 79791760605869319544422404) (lf 16644137080) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879702695) (lf 9150449844055423057960) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364884) (lf 9445399573259522048008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114833147) (lf 122059079008326) (lf 17114833147) (lf 17114833147))) (node (node (lf 7822230220957683957892) (lf 11543969816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 9150666030031676768320) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621479638) (lf 7305631306099873546252) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889590897)) (node (node (lf 33537319477261) (lf 117660629778496) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362592303) (lf 806225706689396750) (lf 4362592303) (lf 4362592303)) (node (lf 8121000009) (lf 108861181181966) (lf 8121000009) (lf 8121000009)) (lf 3227925)) (node (node (lf 123705863938201) (lf 8486258964412544385052) (lf 123705863938201) (lf 123705863938201)) (node (lf 118210990497927) (lf 13289021510) (lf 118210990497927) (lf 118210990497927)) (node (lf 7583965233) (lf 8117414157129253093408) (lf 7583965233) (lf 7583965233)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 8412616103305648078876) (lf 11342766215) (lf 11342766215)) (node (lf 876611) (lf 1153035865829670992) (lf 876611) (lf 876611)) (node (lf 2056439) (lf 8707854082677108604960) (lf 2056439) (lf 2056439))) (node (node (lf 774704907278172292) (lf 94568604327966) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607917) (lf 9372080988917983051816) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810525) (lf 8707709954294892953608) (lf 1810525) (lf 1810525)) (node (lf 141304224768221) (lf 140752253354076) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 31337759285257) (lf 105563719991326) (lf 31337759285257) (lf 31337759285257)) (node (lf 1007675) (lf 9298276037806919712880) (lf 1007675) (lf 1007675)) (node (lf 141302345490641) (lf 8117459182130410602508) (lf 141302345490641) (lf 141302345490641)) (lf 141304224751809)) (node (node (lf 990895282853224588) (lf 136354743648356) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222010417) (lf 1112497969544347668) (lf 35738222010417) (lf 35738222010417)) (node (lf 68727060930667) (lf 7674566191972782178324) (lf 68727060930667) (lf 68727060930667)) (lf 3227941))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 101716705222793) (lf 6862945487022662680606) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513262256791076936) (lf 5903588682303826657288) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852433461) (lf 122057602613296) (lf 7852433461) (lf 7852433461))) (node (node (lf 172051) (lf 123156846174304) (lf 172051) (lf 172051)) (node (lf 93091568025198314593337364) (lf 1144019870012129344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218709) (lf 140746616209416) (lf 139103322218709) (lf 139103322218709)) (lf 9445872513900345131196)) (node (node (lf 828750302635278472) (lf 136350717116456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 12013600776) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772475619) (lf 9445732841830971326476) (lf 15772475619) (lf 15772475619)) (lf 3252619)) (node (node (lf 122606218043535) (lf 8855139800492854706200) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288670369) (lf 10738393120) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135039063399416036) (lf 7674737328758622568468) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391797))) (node (node (node (lf 10134610055) (lf 1409163) (lf 10134610055) (lf 10134610055)) (node (lf 103365905588364) (lf 1116987276863143976) (lf 103365905588364) (lf 103365905588364)) (node (lf 14430134419) (lf 8190993954647226564616) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 140750105870396) (lf 2023655) (lf 2023655))) (node (node (lf 83418980732527781374738436) (lf 1080987065200279648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 9445372553860781031436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099733975230)) (node (node (lf 2214830093) (lf 102266661453876) (lf 2214830093) (lf 2214830093)) (node (lf 103915996946589) (lf 1112497969007476748) (lf 103915996946589) (lf 103915996946589)) (node (lf 8121016421) (lf 8191075022739054264334) (lf 8121016421) (lf 8121016421)) (lf 3244301)) (node (node (lf 53330676293657) (lf 9298239960631389061144) (lf 53330676293657) (lf 53330676293657)) (node (lf 15302557896) (lf 1112497972228702268) (lf 15302557896) (lf 15302557896)) (node (lf 139654084772014) (lf 8707854076080038838292) (lf 139654084772014) (lf 139654084772014)) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 711652313336627224) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745419407) (lf 8486403086197690269736) (lf 11745419407) (lf 11745419407)) (node (lf 122609976631447) (lf 7674566185375712411656) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114816747) (lf 8707854103567829532742) (lf 17114816747) (lf 17114816747))) (node (node (lf 5838675991) (lf 123155503644696) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 9372062987713613070400) (lf 8120705081) (lf 8120705081)) (node (lf 1144036915530088606) (lf 8191075021639542636556) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926889525313)) (node (node (lf 51129237020685) (lf 131954281152576) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341883) (lf 891811142040076302) (lf 8523341883) (lf 8523341883)) (node (lf 8121098281) (lf 9445624756539425865742) (lf 8121098281) (lf 8121098281)) (lf 3490073)) (node (node (lf 1008894837821505688) (lf 837764099160358940) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 117661167575174) (lf 1112511167039520838) (lf 117661167575174) (lf 117661167575174)) (node (lf 16175177905) (lf 7674737335355692335136) (lf 16175177905) (lf 16175177905)) (lf 3490133)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 8265105201110486532124) (lf 11745419399) (lf 11745419399)) (node (lf 1794187) (lf 14899634270) (lf 1794187) (lf 1794187)) (node (lf 2056403) (lf 9445795903220870905888) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 900806796221415454) (lf 1171471) (lf 1171471)) (node (lf 1080969475564880040) (lf 1080962878159061044) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725718556701) (lf 8117459179931387346952) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 8707863122861712195676) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330428900450345582600) (lf 11544100904) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004373065261234) (lf 1112466082901360648) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890896033) (lf 114358605185036) (lf 123709890896033) (lf 123709890896033)) (lf 141303956250849)) (node (node (lf 2214846479) (lf 138553901154406) (lf 2214846479) (lf 2214846479)) (node (lf 70922862469153) (lf 16577101844) (lf 70922862469153) (lf 70922862469153)) (node (lf 1639378441600868458) (lf 7305703368091958116372) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 864785697058848798) (lf 101166412513416) (lf 101166412513416)) (node (lf 132506252353737) (lf 76974940848136) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114357) (lf 8707854091473201627184) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161191059) (lf 139649520590974) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 1144031964640034902) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1135030266232520916) (lf 8707863076682223829000) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872510601273245884)) (node (node (lf 6107144211) (lf 12081004596) (lf 6107144211) (lf 6107144211)) (node (lf 11658900734477227950108) (lf 999897532694511624) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876069) (lf 7305577264003856629774) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 999903581619609750) (lf 8486258962213521129496) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 7121298999747529801888) (lf 1153057305031344160) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175161575) (lf 8707754996888236507156) (lf 16175161575) (lf 16175161575)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 12483387450) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961356) (lf 9150368779262130241576) (lf 129754989961356) (lf 129754989961356)) (node (lf 1531287650685304852) (lf 6493920521460625080328) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140754200477940) (lf 8707863105269526151228) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 99516339658901) (lf 1117024658312331376) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564823) (lf 9298059838636526469184) (lf 1564823) (lf 1564823)) (node (lf 123710025195679) (lf 7305577262904345001996) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841377)) (node (node (lf 4093878293) (lf 131953475846196) (lf 4093878293) (lf 4093878293)) (node (lf 7084401006900703232156) (lf 12013633548) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7584145481) (lf 7674638246268285353998) (lf 7584145481) (lf 7584145481)) (lf 3162383)) (node (node (lf 10625756967207516225560) (lf 7895918118056491204636) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15302557828) (lf 16577429564) (lf 15302557828) (lf 15302557828)) (node (lf 8657969261) (lf 9445795896623801139220) (lf 8657969261) (lf 8657969261)) (lf 3342663))) (node (node (node (lf 900803497552822404) (lf 1008889888743620632) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622121) (lf 8855446054063609479208) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108003719927611542) (lf 8707583853505326350344) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846119099) (lf 120960238452816) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671562903) (lf 86871887822876) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 9150620998433449492552) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 7674638245168773726220) (lf 53332690051105) (lf 53332690051105)) (lf 70926620958785)) (node (node (lf 103914654638229) (lf 126457259802696) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575611) (lf 9529876494) (lf 12953575611) (lf 12953575611)) (node (lf 13282160192310947151912) (lf 8707800029585975410702) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3277083)) (node (node (lf 1008911880453062808) (lf 1080958479038808092) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5436416071) (lf 13960110160) (lf 5436416071) (lf 5436416071)) (node (lf 141303419347153) (lf 8707755003485306273824) (lf 141303419347153) (lf 141303419347153)) (lf 3277149))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 160535408967720) (lf 8855247889082935050268) (lf 160535408967720) (lf 160535408967720)) (node (lf 13490512009) (lf 999913478498795600) (lf 13490512009) (lf 13490512009)) (node (lf 1007733) (lf 8707800039481580060704) (lf 1007733) (lf 1007733))) (node (node (lf 1155211) (lf 837755301926486044) (lf 1155211) (lf 1155211)) (node (lf 1369155862660497448) (lf 8855464068462118993960) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 778331) (lf 8117360100739585015816) (lf 778331) (lf 778331)) (node (lf 70926889492541) (lf 8707854109065387671632) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671546503) (lf 116558702215196) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 9298276029010826690656) (lf 16711688377) (lf 16711688377)) (node (lf 53332555735073) (lf 103363488743436) (lf 53332555735073) (lf 53332555735073)) (lf 141304359002337)) (node (node (lf 103914386137229) (lf 126458870415456) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 999897533097164814) (lf 12819325087) (lf 12819325087)) (node (lf 1007723) (lf 140747018862606) (lf 1007723) (lf 1007723)) (lf 3178785))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 9150611967044938924060) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465167) (lf 16577822828) (lf 5436465167) (lf 5436465167)) (node (lf 9224480056518695862450) (lf 8117459201921619902512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961593105864873598982) (lf 94569275416616) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1532083) (lf 954868685662224448) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441811996) (lf 8117504215927661133832) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653501)) (node (node (lf 101715631349909) (lf 109962437656616) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222026781) (lf 806241099449761800) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 120955675049996) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482770506747171569856)) (node (node (lf 6375858207) (lf 139654620758136) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 1112518860265586708) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127639781) (lf 8707655917696434176020) (lf 139104127639781) (lf 139104127639781)) (lf 3326251))) (node (node (node (lf 1543626759) (lf 85771235647516) (lf 1543626759) (lf 1543626759)) (node (lf 19999309870) (lf 810742502201393192) (lf 19999309870) (lf 19999309870)) (node (lf 131956429430984) (lf 5903597689503081414664) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443547829) (lf 8191246184813662093372) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004465171) (lf 1008911878976176192) (lf 29139004465171) (lf 29139004465171)) (node (lf 466967) (lf 1135039059036438640) (lf 466967) (lf 466967)) (node (lf 1826911) (lf 6936615359831718608908) (lf 1826911) (lf 1826911)) (lf 17249067259)) (node (node (lf 1270046982769180690) (lf 15033794656) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 103916399599773) (lf 639588120886624268) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443613413) (lf 8707529813608332689422) (lf 16443613413) (lf 16443613413)) (lf 3211529)) (node (node (lf 35736342749213) (lf 8855301930079440338968) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602263833815416992) (lf 11811577904) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114734767) (lf 8707800032884510294036) (lf 17114734767) (lf 17114734767)) (lf 3277117))) (node (node (node (lf 9740061028098481635332) (lf 15033524320) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719375) (lf 8265006128515753967656) (lf 3288719375) (lf 3288719375)) (node (lf 14832803989) (lf 8117233999950018412552) (lf 14832803989) (lf 14832803989)) (node (lf 8523849851) (lf 8707800060372300988486) (lf 8523849851) (lf 8523849851))) (node (node (lf 7822122132367603810436) (lf 85772107743256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361316282518) (lf 9371954901322555981888) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122610245099679) (lf 9445399575458545303564) (lf 122610245099679) (lf 122610245099679)) (lf 70927023743073)) (node (node (lf 18143888187405) (lf 131953878499386) (lf 18143888187405) (lf 18143888187405)) (node (lf 9298023808193998979228) (lf 1112511163147206668) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121098341) (lf 103363622961166) (lf 8121098341) (lf 8121098341)) (lf 3326223)) (node (node (lf 123705863954585) (lf 7084306414808068325404) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217785703672605851654) (lf 1153057306910392380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722499121) (lf 8191147090228696973344) (lf 62129722499121) (lf 62129722499121)) (lf 3342667)))) (node (node (node (node (lf 1161964988953313284) (lf 3514795) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 3154452519) (lf 8486367050803601473564) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 1062963873282097232) (lf 745551) (lf 745551)) (node (lf 2007267) (lf 129753110380576) (lf 2007267) (lf 2007267))) (node (node (lf 17985282052) (lf 1008892087766876188) (lf 17985282052) (lf 17985282052)) (node (lf 132503030849709) (lf 9150666016837537234984) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967070931) (lf 103363220307976) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 9445795929609149972560) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 11544018974) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 9150621013826612281444) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212113) (lf 9445579719443640451084) (lf 123710025212113) (lf 123710025212113)) (lf 141304358772929)) (node (node (lf 846764701413179532) (lf 139653010145376) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 17114325151) (lf 806241100255068180) (lf 17114325151) (lf 17114325151)) (node (lf 1925347) (lf 9445795893325266255886) (lf 1925347) (lf 1925347)) (lf 3326241))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 335881) (lf 9372026939125384740892) (lf 335881) (lf 335881)) (node (lf 1712209) (lf 1153057309192093790) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 8117504237917893689392) (lf 8121131061) (lf 8121131061))) (node (node (lf 95668115988618) (lf 105564660129856) (lf 95668115988618) (lf 95668115988618)) (node (lf 4094107701) (lf 1080969475228827712) (lf 4094107701) (lf 4094107701)) (node (lf 139103053766869) (lf 120955406614536) (lf 139103053766869) (lf 139103053766869)) (lf 139104664395965)) (node (node (lf 720660063086346376) (lf 125355600674856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570860061) (lf 1112497968739041288) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 8191345237617185357836) (lf 15504023779) (lf 15504023779)) (lf 3162371)) (node (node (lf 105014166282383) (lf 774704908015468568) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557105825) (lf 936836691409895456) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057823917) (lf 8191201126827155750932) (lf 132507057823917) (lf 132507057823917)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 954857690277511208) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698586323) (lf 7674485120582419595272) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 120958896275516) (lf 974935) (lf 974935))) (node (node (lf 46732801187861) (lf 1144019867797536832) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515687) (lf 8264979113515059462196) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 8117206980551277395980) (lf 69825498701855) (lf 69825498701855)) (lf 17114816735)) (node (node (lf 1270064576834289682) (lf 16912842876) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 106115557073053) (lf 846775145632071692) (lf 106115557073053) (lf 106115557073053)) (node (lf 15503777959) (lf 7674566188674247294990) (lf 15503777959) (lf 15503777959)) (lf 3326217)) (node (node (lf 35736342732825) (lf 8855473066865280729112) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369674953) (lf 1112511165563125808) (lf 15369674953) (lf 15369674953)) (node (lf 17114652847) (lf 129752305074196) (lf 17114652847) (lf 17114652847)) (lf 3408193))) (node (node (node (lf 9740205152083657170950) (lf 16912572540) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 105015240155279) (lf 9298023796645367906344) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 6493974564656153624584) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 129755660517446) (lf 16980599019) (lf 16980599019))) (node (node (lf 7822230220957885309060) (lf 98966247473176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639541) (lf 9298239982621621616704) (lf 8120639541) (lf 8120639541)) (node (lf 1008928926708973726) (lf 7674566187574735667212) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889590881)) (node (node (lf 51129505521677) (lf 123158187999296) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592287) (lf 806232303759261710) (lf 4362592287) (lf 4362592287)) (node (lf 8120999977) (lf 8117459183229922230286) (lf 8120999977) (lf 8120999977)) (lf 3277077)) (node (node (lf 123708011454621) (lf 8855193845887406506012) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520135) (lf 16577511494) (lf 127007083520135) (lf 127007083520135)) (node (lf 70926083956785) (lf 8191201133424225517600) (lf 70926083956785) (lf 70926083956785)) (lf 3260753)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 8486403079600620503068) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 1153035862407045200) (lf 876635) (lf 876635)) (node (lf 2023651) (lf 9445723845626832846880) (lf 2023651) (lf 2023651))) (node (node (lf 85771370446980) (lf 810734803673841694) (lf 85771370446980) (lf 85771370446980)) (node (lf 8855301943827497320616) (lf 1008901985586118702) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725987057749) (lf 9445579717244617195528) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768189) (lf 129757271130206) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10330320810210796666888) (lf 123155906297886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001528627387) (lf 9372063014101892137072) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025113761) (lf 8191246158425383026700) (lf 123710025113761) (lf 123710025113761)) (lf 141304224686305)) (node (node (lf 990895282651824268) (lf 138553766936676) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738221944865) (lf 936847138716516372) (lf 35738221944865) (lf 35738221944865)) (node (lf 68727060930661) (lf 87970862596116) (lf 68727060930661) (lf 68727060930661)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 828759099802173576) (lf 9150341752166807830558) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1513271052884099144) (lf 6493884492663606050824) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16980582645) (lf 129754184122416) (lf 16980582645) (lf 16980582645))) (node (node (lf 188435) (lf 131952939196528) (lf 188435) (lf 188435)) (node (lf 103916265447573) (lf 1080980470345105492) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890928797) (lf 8191345235418162102280) (lf 123709890928797) (lf 123709890928797)) (lf 9445872513900345000124)) (node (node (lf 828750302635262088) (lf 138549740404776) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570810909) (lf 16577003528) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 5903624714399380570126) (lf 15504007331) (lf 15504007331)) (lf 3260675)) (node (node (lf 122608365592719) (lf 9150287705672744402968) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197695665) (lf 990890335050367008) (lf 141300197695665) (lf 141300197695665)) (node (lf 1080994218402152620) (lf 108861583835156) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3424565))) (node (node (node (lf 11208351879) (lf 11678081070) (lf 11208351879) (lf 11208351879)) (node (lf 129754989985965) (lf 1135001675372658728) (lf 129754989985965) (lf 129754989985965)) (node (lf 14698569875) (lf 8707502788712033533960) (lf 14698569875) (lf 14698569875)) (node (lf 2023639) (lf 8191345264005464424508) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371454885892) (lf 1117015862219309152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466535) (lf 9298167918430513791028) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 5903624713299868942348) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2105473)) (node (node (lf 4093911069) (lf 105565196386356) (lf 4093911069) (lf 4093911069)) (node (lf 139100905971885) (lf 936847138179645452) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040457) (lf 8707583856803861233678) (lf 6913040457) (lf 6913040457)) (lf 3260685)) (node (node (lf 10625612834976808796184) (lf 6198817663272125448220) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 14228717700) (lf 12616958003) (lf 14228717700) (lf 14228717700)) (node (lf 139654084739246) (lf 9445723839029763080212) (lf 139654084739246) (lf 139654084739246)) (lf 3162439))) (node (node (node (lf 92919001325701) (lf 94568201674776) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819226767) (lf 8855337967672552390696) (lf 12819226767) (lf 12819226767)) (node (lf 122609976533143) (lf 87970057289736) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816731) (lf 8707863110767084290118) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080563219) (lf 126454038577176) (lf 2080563219) (lf 2080563219)) (node (lf 3825541145) (lf 8855464086054305038408) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 8707583855704349605900) (lf 1843297) (lf 1843297)) (lf 70926889394241)) (node (node (lf 51131384569877) (lf 136352327729216) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228243487) (lf 1112497969141694478) (lf 4228243487) (lf 4228243487)) (node (lf 7583899689) (lf 114358739402766) (lf 7583899689) (lf 7583899689)) (lf 3162395)) (node (node (lf 8265006124671624773784) (lf 864785696924631068) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 126457260597382) (lf 1062958375723958342) (lf 126457260597382) (lf 126457260597382)) (node (lf 17248952529) (lf 108862389141536) (lf 17248952529) (lf 17248952529)) (lf 3490135)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 9371909845535072895004) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 16577708126) (lf 1925259) (lf 1925259)) (node (lf 2056371) (lf 7305757426680649449520) (lf 2056371) (lf 2056371))) (node (node (lf 1215997190170861574) (lf 1008893187278503966) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1080969475564863656) (lf 1135006073687605300) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839492374438441861204) (lf 8191246156226359771144) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719085) (lf 9445732885811436437596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88520954929301) (lf 95668786282536) (lf 88520954929301) (lf 88520954929301)) (node (lf 137451571470514) (lf 806222407751811080) (lf 137451571470514) (lf 137451571470514)) (node (lf 141302345474209) (lf 8117504218126684389388) (lf 141302345474209) (lf 141302345474209)) (lf 141303956119745)) (node (node (lf 6375612447) (lf 136355548954736) (lf 6375612447) (lf 6375612447)) (node (lf 96718788228421268288241712) (lf 990873288056397844) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639378441399517284) (lf 7674638249566820237332) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 828759099802173576) (lf 963864888861179934) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 131956429430984) (lf 8117197971152999383048) (lf 131956429430984) (lf 131956429430984)) (node (lf 16980549861) (lf 8707863098672456384560) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 837768491234181172) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925874) (lf 1135030262943416416) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1008927827197329564) (lf 9445732839631948070920) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2089087)) (node (node (lf 6107389981) (lf 12483657786) (lf 6107389981) (lf 6107389981)) (node (lf 11658900736126696718364) (lf 1062947927477813256) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7315693667) (lf 7674512145478718750734) (lf 7315693667) (lf 7315693667)) (lf 3514795)) (node (node (lf 999903581619609742) (lf 8855193843688383250456) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9445602264933595545776) (lf 846775148047990832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114734827) (lf 9445624759837960749076) (lf 17114734827) (lf 17114734827)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 12482797626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877965025420) (lf 7084360464600666636328) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14832804051) (lf 6936642379230459625480) (lf 14832804051) (lf 14832804051)) (node (lf 1153058410315284664) (lf 9445795918614033694780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525703317) (lf 1135039056821846128) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023615) (lf 9298122889031309770816) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 7674512144379207122956) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841345)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (node (lf 9298023808194401697964) (lf 9396215820) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584145449) (lf 96766553096206) (lf 7584145449) (lf 7584145449)) (lf 3211535)) (node (node (lf 10625756967207516209176) (lf 8264852999531353325596) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630279) (lf 990895284127760444) (lf 1630279) (lf 1630279)) (node (lf 7584194641) (lf 7305703374689027883040) (lf 7584194641) (lf 7584194641)) (lf 3162443))) (node (node (node (lf 900812293645844612) (lf 711654512359882780) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62125695688745) (lf 9150593959243499175976) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 9445453616455050592264) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372081034554964132026) (lf 122059750096976) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10268893319) (lf 92369446043676) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 9150666034429723279432) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 96766418878476) (lf 70925010329681) (lf 70925010329681)) (lf 70926084087873)) (node (node (lf 121506840682645) (lf 131954818023496) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 12013649934) (lf 12953575599) (lf 12953575599)) (node (lf 13282196226605524254760) (lf 9445669792535699652622) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3293467)) (node (node (lf 15235080355) (lf 1116987276057837596) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 13959618640) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303419347121) (lf 9445624766435030515744) (lf 141303419347121) (lf 141303419347121)) (lf 3293533))))) (node (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (node (lf 160535408869380) (lf 9297996768450533867548) (lf 160535408869380) (lf 160535408869380)) (node (lf 114912455614601) (lf 999913474472263760) (lf 114912455614601) (lf 114912455614601)) (node (lf 111830139851395718072385586) (lf 9445669802431304302624) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171595) (lf 864776899690758172) (lf 1171595) (lf 1171595)) (node (lf 1369155863667154990) (lf 9150611973642008690728) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14967087323) (lf 8191147077034557440008) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 9445723872015111913552) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14429708439) (lf 131951865233436) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 9372063005305799114848) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 8117414146134136815628) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002305)) (node (node (lf 121506572181645) (lf 131956428636256) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325179) (lf 1062947927880466446) (lf 17114325179) (lf 17114325179)) (node (lf 1941739) (lf 8707854072781503954958) (lf 1941739) (lf 1941739)) (lf 3211553))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 3288670217) (lf 8855473069064303984668) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 17181335680) (lf 6375989319) (lf 6375989319)) (node (lf 2007157) (lf 8191246178216592326704) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 95669055479854) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466531) (lf 963875884916981824) (lf 1466531) (lf 1466531)) (node (lf 123709890978005) (lf 8191291192222633558024) (lf 123709890978005) (lf 123709890978005)) (lf 141304224522429)) (node (node (lf 101715094446217) (lf 116559507521576) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311931) (lf 1112485874110955528) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005126304) (lf 122055186694156) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9482770506746634698944)) (node (node (lf 86441664369572614550765582) (lf 139654889193596) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 141300197744801) (lf 891811143248035872) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307900350637) (lf 7305757411287486660628) (lf 130307900350637) (lf 130307900350637)) (lf 3440943))) (node (node (node (lf 2617368583) (lf 10201686040) (lf 2617368583) (lf 2617368583)) (node (lf 163834346553390) (lf 837764099965665320) (lf 163834346553390) (lf 163834346553390)) (node (lf 5839167571) (lf 6493893499862860808200) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 8707755018878469062716) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 1080969473014235200) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123072213014) (lf 1135043457082949752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690034775) (lf 7305550241306580729868) (lf 53332690034775) (lf 53332690034775)) (lf 141304358985951)) (node (node (lf 1270064574955225106) (lf 15302230116) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 139100906021021) (lf 1112467182681440268) (lf 139100906021021) (lf 139100906021021)) (node (lf 134156258156770) (lf 9445399576558056931342) (lf 134156258156770) (lf 134156258156770)) (lf 3227913)) (node (node (lf 35736342749209) (lf 8486529178191163850776) (lf 35736342749209) (lf 35736342749209)) (node (lf 581699) (lf 12013928496) (lf 581699) (lf 581699)) (node (lf 17114685671) (lf 9445669795834234535956) (lf 17114685671) (lf 17114685671)) (lf 3309885))) (node (node (node (lf 9740205143286557491204) (lf 15436177510) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142112670088899641358) (lf 8412580081105698816040) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206549) (lf 8191020976244990836744) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615675) (lf 9445669823322025230406) (lf 8389615675) (lf 8389615675))) (node (node (lf 7822230220957885309074) (lf 86871619387416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 9150611986836148224064) (lf 1515577) (lf 1515577)) (node (lf 140202699612319) (lf 6493974566855176880140) (lf 140202699612319) (lf 140202699612319)) (lf 70927023743041)) (node (node (lf 33537319477269) (lf 138550948364346) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 1062947927746248716) (lf 1564735) (lf 1564735)) (node (lf 7584129097) (lf 8117414147233648443406) (lf 7584129097) (lf 7584129097)) (lf 3178773)) (node (node (lf 123708011454623) (lf 7379454319987958022172) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768159698950) (lf 936857586157355078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8657969233) (lf 7305757417884556427296) (lf 8657969233) (lf 8657969233)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 8855301932278463594524) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 1062963869255565392) (lf 876623) (lf 876623)) (node (lf 2007251) (lf 140748226822176) (lf 2007251) (lf 2007251))) (node (node (lf 17985404941) (lf 1116978478823964700) (lf 17985404941) (lf 17985404941)) (node (lf 106114751766697) (lf 9298275998224501112872) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 8117414143935113560072) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 122060555403356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13745439023113) (lf 98966650126366) (lf 13745439023113) (lf 13745439023113)) (node (lf 499771) (lf 9150666049822886068324) (lf 499771) (lf 499771)) (node (lf 141302345490653) (lf 7674737324360576057356) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751857)) (node (node (lf 990879889489035404) (lf 126459138850916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581121) (lf 846775146168942612) (lf 1581121) (lf 1581121)) (node (lf 2056427) (lf 6936696429023057936404) (lf 2056427) (lf 2056427)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 3288670217) (lf 9372062967922403770396) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192783) (lf 5239505895649074839560) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 8707800048277673082928) (lf 8389566565) (lf 8389566565))) (node (node (lf 783713206178758790) (lf 116559776407636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094074901) (lf 1116998272247857216) (lf 4094074901) (lf 4094074901)) (node (lf 121510733455517) (lf 122054918258696) (lf 121510733455517) (lf 121510733455517)) (lf 139104127525053)) (node (node (lf 828750302635278484) (lf 126455112319016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738221977629) (lf 936847137911209992) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 9445723834631716569100) (lf 15772459235) (lf 15772459235)) (lf 3195139)) (node (node (lf 122606352326799) (lf 6641530511643681980440) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197728433) (lf 1112503467907874848) (lf 141300197728433) (lf 141300197728433)) (node (lf 139104396091565) (lf 8707709960891962720276) (lf 139104396091565) (lf 139104396091565)) (lf 3260721))) (node (node (node (lf 11208302727) (lf 11275427880) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 1008900885806055464) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 78074452492296) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 122058407919676) (lf 2040055) (lf 2040055))) (node (node (lf 46732801122309) (lf 1008922874092453972) (lf 46732801122309) (lf 46732801122309)) (node (lf 1515671) (lf 9297996781644673400884) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 8190993956846249820172) (lf 69825364418591) (lf 69825364418591)) (lf 17114816703)) (node (node (lf 1286173) (lf 17047060606) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 1112492471449255948) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108012517094375590) (lf 87970459942926) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178765)) (node (node (lf 53328528777241) (lf 9150620972045170425880) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295834757) (lf 1062947930162167856) (lf 14295834757) (lf 14295834757)) (node (lf 139654084772070) (lf 140747421515796) (lf 139654084772070) (lf 139654084772070)) (lf 3440961))) (node (node (node (lf 9740205152083657170948) (lf 17046790270) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819243183) (lf 9371810772940340330536) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 6936696422425988169736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 140750776959046) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 9372026958916594040896) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479582) (lf 87970325725196) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889590849)) (node (node (lf 51131384602653) (lf 125357211287616) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523358271) (lf 1112477078420455438) (lf 8523358271) (lf 8523358271)) (node (lf 6778593321) (lf 8191246159524894654478) (lf 6778593321) (lf 6778593321)) (lf 3375385)) (node (node (lf 123708011454617) (lf 9150341751067296202780) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044231) (lf 990900781685899334) (lf 127008023044231) (lf 127008023044231)) (node (lf 17248952557) (lf 8707709967489032486944) (lf 17248952557) (lf 17248952557)) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 8855337961075482624028) (lf 11745419427) (lf 11745419427)) (node (lf 1486246157188972610) (lf 1153057308252569680) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2023635) (lf 8707863089876363362336) (lf 2023635) (lf 2023635))) (node (node (lf 94567463469188) (lf 837756401438113822) (lf 94567463469188) (lf 94567463469188)) (node (lf 1080961229026328744) (lf 837768498280611892) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332555767837) (lf 7674737322161552801800) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 140752387571806) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345598996) (lf 131951999451166) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 104466222637234) (lf 9372081028500401651824) (lf 104466222637234) (lf 104466222637234)) (node (lf 141302345490593) (lf 8707754992490189996044) (lf 141302345490593) (lf 141302345490593)) (lf 141304224686273)) (node (node (lf 8117414157133615890572) (lf 131956831289446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 70922862567473) (lf 1112503467102568468) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314408036) (lf 8117288049742616723476) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309861))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 101166882300070) (lf 9297915704756752678942) (lf 101166882300070) (lf 101166882300070)) (node (lf 1513271053890756686) (lf 7305541231908302716936) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114405) (lf 140749300564016) (lf 16712114405) (lf 16712114405))) (node (node (lf 679955) (lf 136350985707640) (lf 679955) (lf 679955)) (node (lf 134702591025301) (lf 1008923975818674262) (lf 134702591025301) (lf 134702591025301)) (node (lf 139103322218653) (lf 8707854069482969071624) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513899808129212)) (node (node (lf 3959676957) (lf 139649252048936) (lf 3959676957) (lf 3959676957)) (node (lf 11658630518499585720348) (lf 990890333439754248) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15772442787) (lf 6493920524759159963662) (lf 15772442787) (lf 15772442787)) (lf 3293443)) (node (node (lf 855771900802154638) (lf 774711505085333528) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 141300197695649) (lf 1062947929088426016) (lf 141300197695649) (lf 141300197695649)) (node (lf 1135039063399415980) (lf 8117459186528457113620) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3506485))) (node (node (node (lf 13355835527) (lf 12080734260) (lf 13355835527) (lf 13355835527)) (node (lf 129754184654988) (lf 6862972514117985091624) (lf 129754184654988) (lf 129754184654988)) (node (lf 981902380739747986) (lf 9445372551661757775880) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2039929) (lf 8707854098070271393852) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 1135030260728823904) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466519) (lf 8265006138411358617658) (lf 1466519) (lf 1466519)) (node (lf 123710025195735) (lf 6493920523659648335884) (lf 123710025195735) (lf 123710025195735)) (lf 70927023841401)) (node (node (lf 6241394717) (lf 123157382692916) (lf 6241394717) (lf 6241394717)) (node (lf 139100905971869) (lf 1112503466565697548) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040425) (lf 9445453619753585475598) (lf 6913040425) (lf 6913040425)) (lf 3293453)) (node (node (lf 10625756950164884652056) (lf 774706007795548188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15302459524) (lf 12617932860) (lf 15302459524) (lf 15302459524)) (node (lf 139653682086062) (lf 8707863083279293595668) (lf 139653682086062) (lf 139653682086062)) (lf 3211591))) (node (node (node (lf 110512261243017) (lf 864774700667502616) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 9150485872852442087464) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1108007568553951430) (lf 8117288043145546956808) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114816699) (lf 9445732873716808532038) (lf 17114816699) (lf 17114816699))) (node (node (lf 5838725143) (lf 131951596797976) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 9150611991234194735176) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 9445453618654073847820) (lf 53332690051153) (lf 53332690051153)) (lf 70926621089889)) (node (node (lf 51131384569869) (lf 138551351017536) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341871) (lf 936847138313863182) (lf 8523341871) (lf 8523341871)) (node (lf 8120770601) (lf 8117504219226196017166) (lf 8120770601) (lf 8120770601)) (lf 3195163)) (node (node (lf 1008911880453079196) (lf 900814493943660572) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126458200121478) (lf 1153030368271532102) (lf 126458200121478) (lf 126458200121478)) (node (lf 17248952497) (lf 8117459193125526880288) (lf 17248952497) (lf 17248952497)) (lf 3178845)))) (node (node (node (node (lf 729663413244969092) (lf 3391859) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15503515783) (lf 9371954881531346681884) (lf 15503515783) (lf 15503515783)) (node (lf 15705260170) (lf 15838576691) (lf 15705260170) (lf 15705260170)) (node (lf 1859795) (lf 103365904662576) (lf 1859795) (lf 1859795))) (node (node (lf 1216014782356905990) (lf 1116979578335592478) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 434227) (lf 864793394579767354) (lf 434227) (lf 434227)) (node (lf 12839366271999406669852) (lf 8707754990291166740488) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719069) (lf 9445795937305731367006) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84122774184073) (lf 98967321215016) (lf 84122774184073) (lf 84122774184073)) (node (lf 137451705688242) (lf 806225706286743560) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345375905) (lf 8191291194421656813580) (lf 141302345375905) (lf 141302345375905)) (lf 141303419248833)) (node (node (lf 52229017165839) (lf 138554572243056) (lf 52229017165839) (lf 52229017165839)) (node (lf 96718788228421268288241696) (lf 990890334245060628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441600868452) (lf 96766955749396) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244331))) (node (node (node (lf 1543577607) (lf 3211649) (lf 1543577607) (lf 1543577607)) (node (lf 101166882300040) (lf 1008900885134966814) (lf 101166882300040) (lf 101166882300040)) (node (lf 15034097864) (lf 8190984947447971807240) (lf 15034097864) (lf 15034097864)) (node (lf 16980549845) (lf 7674737350748855124028) (lf 16980549845) (lf 16980549845))) (node (node (lf 945853788350218387) (lf 1080966174479351866) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 1144037462198173792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135030266232520860) (lf 9445795890026731372552) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 14093889002893577470014)) (node (node (lf 3959676947) (lf 12886310976) (lf 3959676947) (lf 3959676947)) (node (lf 106115557187765) (lf 1153019920025387016) (lf 106115557187765) (lf 106115557187765)) (node (lf 7852630117) (lf 81373390077966) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 999903581552427150) (lf 1080958478770372632) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9445602264933595545760) (lf 1112497971423395888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175161519) (lf 114359142055956) (lf 16175161519) (lf 16175161519)) (lf 3506487))) (node (node (node (lf 1122313) (lf 12886040640) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8264952085320225423400) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 7305577260705321746440) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315284664) (lf 114362497499206) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117110136316053) (lf 1135043454868357240) (lf 117110136316053) (lf 117110136316053)) (node (lf 1368215) (lf 8855446067257749012544) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 81373255860236) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808625)) (node (node (lf 4093878285) (lf 105565599039546) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401697948) (lf 16577036300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121016393) (lf 8117360104038119899150) (lf 8121016393) (lf 8121016393)) (lf 3244303)) (node (node (lf 88521357631641) (lf 9371657643955939688476) (lf 88521357631641) (lf 88521357631641)) (node (lf 47834058006599) (lf 990895280101228604) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194609) (lf 7674638256163890004000) (lf 7584194609) (lf 7584194609)) (lf 3195211))) (node (node (node (lf 7379454317793297612932) (lf 94568470110236) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446959) (lf 9298167911833444024360) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 7305703361494888349704) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 129756331606096) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 11544002588) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 9150666047623862812768) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 8117360102938608271372) (lf 53332689952801) (lf 53332689952801)) (lf 116061638510497148122693696)) (node (node (lf 103914654638221) (lf 136352864600136) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 9530433550) (lf 12953575583) (lf 12953575583)) (node (lf 1925227) (lf 120955809267726) (lf 1925227) (lf 1925227)) (lf 3326235)) (node (node (lf 124256760676515) (lf 1135001674567352348) (lf 124256760676515) (lf 124256760676515)) (node (lf 4899528713) (lf 16577593424) (lf 4899528713) (lf 4899528713)) (node (lf 132507057660081) (lf 114359947362336) (lf 132507057660081) (lf 132507057660081)) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p34745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e5a43bc08706fe041c0db48299052231444e887a905320a47b988769053074c4144f799ef6217a78bcf1710ca3de47d28f9b1f52211a7cdcf971f4a3de478b81c11f4e3e6a7cbc1c1010e06e47cb4fa9838207244258f9d06fe0eec1a688529f4f0c0c7d180dd025d3e9678b867f19ff106c42484bf19fd3e8e00e8011002a03fc78d4f9b9e2e219433f841b0976218c24a8e309ef33c5c0e0886510be1bd47bd8f7903a607447ce8847109203ec7cd812e9e2f3c5c7cfc0870336357278bcf17109533fe0428cfe9e2f3c5c0e0841d010e3d947cf885f06fe1c7c0db82df1f4309dc2e94f9f83823c5c7c3885e9f3b021c7cac2cf059606da7c3c0871f0d3c5e0e08f951c6e1b7478b8f6510dd3c5e78b884a9f2b1b5478b8f9503820214043884b1eca06e4262886f0c9619947ce836f0d82211c41b81cd05e220e442487cb03260c841ce4f9d8382021c04280fb036e0b2c0978f9b109233fe0a9815719fd3e6e04380fb036e0d9c0dc84c510de3e2432586650d821f2c7ccc839106d3c5e7ca838f038202140cc836d1e2e1b547bb81c50326063c19080c101b6037442b886305d218cc15987b907393c5e71b86dd0dde066478b8f769f2b3e547cc850f1c6e3ddc36e86ef1e2f21bc43586511e2d3e667ca8f9790963586043819d033635827cac1c1010e3d940dc850f1c6e1b744374f939eaa23227c8c4850346051a7c7c1ed07813e3605981469f17022c00181469f13021c07d80db036e215c1c2837f10b63a8442f4f8786fe0f0c16781b69f0b051c7c1cebb0e9d3e060838f7f889611ea7bec011003607ec1a580e2906b0e2413b82df036d1f4e3ec88210ebd1f463e887d310693dee0e0801d002200540438f79037213a41c681b71e3621940e988469ef3212c0e588649eef212c0e388468f6b209c3da4f7581960aca7b9c1cb10e522760e381d311393dc61088277059608da7a5cf4b11753dbe25b81c5909207144254f6d810e021467981a319850d0e1a18f3c9eb7217c43586e310dd3d2e45686e3116d3c8610a854e91a70e2c2e848c79e42234c46d86fb118d3c867a58f210dee2312790c6f90df6234a2d5c63d0b55236646c8f209e4719041604781858e3c8c3c048d99eb6236239ec6eb11690ace14f82b2838b071442f41198e7a04627b5c2a306960be432082be91bb237437786eb118d237646e86f911953da643686ef10bd3d9e16682769ecb021c27081b89ec70be41de4f618b5e1ada46cc8cd0df623627afc7cf104e20927aec63d0d6920a60e488988e7b1cf441442c385460b0a7adc6e10dc623121bdc2a506f53d6633586b29eaf0a8c17c82be8b5716ac35947b38f66208a7aacf5511ae1bbc4624f558dda1bec4654f5391661bb445c41bd871a06da0dcc1b905b606f27a8c82d0f0d3d1e1c68f469e9f05846d5473f8e7e1f423b8c8270ee10dee1bd83169e8f021c0838f468cbb193c31d82ff0cb91f36296854e8f731f343d9c8330f651d063a087b9058d3b2e08b82c71d961dba7a6c64505813d2e46486fd11a93d260b081531b2d1dce0428c5902a630c239ec73d0ee53d1e27481be9d530a9475442bd85460af2160c2a30581238646f88e10dba2322754c6771d513d1637a88de9e8716042cd4f4182fa07ea3b6c0ff02611aee40e876c85770a8c15d46b78d76182c35b4f3f93ca29741948a609e7b0a94338831c9e77195407f844b08f13ce632786371e393cde31e86b91e6b18642a34f33854a0c5a78ac64f1e6529be31f86b887430dac1d082c71d961f2a1e2c64f1e2904d6305861b08d504b609a82cf02590f061e282cb078129ae5378a650dc229aa799c3090c721982581cae516061be45834f3185960b6411d4f2f95d62c4c36e8b149e5b060401b80949e570c1c11e4f2982f22046042803501290e961da83a505c91ce639c88109e4f00d40c380949e4b0c1433147a7806e0f5a133c267058e1e9c791c8270f79025e0428037012d3c8647088d50dd2232278fc6550b7a107c22884e30cea11e416d86d2847f1b2428985d3083213aa11cc239059a08fa78ec3090cc13c6e07d80f909da3c6620d801e9e2f0c2c3314f1586161982789c08701553c4628a84f09e1f18dc32d4f0d80563c2e0468f09850a3c1e3a8882d0f553c1604380a9015601f403d810707120c1c7554f0387fe3b62780c085012d3bfe415879a9dfb04446e74efb82ee1a2c0478ef989423bde3aa8ef5903a1fea779c19b1de30124214809e9ddf161c0ff8219042e1742776c027045a01a2775c7390f453ba62c3841e9dcf048c0714ee58bfe110a3cbc8050f2d3b8e24686249dc317c42c385b49dbf3adc1224edd905a1e7276dc75b0f1d3ade75b879c8e6700ac3994ed9808601a276bc6350cbd3b5603e807b1da70c1c11b47939066207a399c2070f261ccc3a9808c8fab20ac3ea4ed180d23b3e3c8882d0e893b362c085989d9720e43dc4ec98f3620ac3a74ec780920282762c5f108813ab61c6866b1d593b0e0508ec1881e091275fc74f0eb720ac3ad4ebd82420b9275dc82b0ee93ae63bb8eb7905a1d7275ac819100a1d5a759c7531d6320843c94eaf8a821662237c44708dd3ab632884e10e0a1b4a755c653042a0b92754c387063d3a9e18181e9025d3a967528b110ad22a2a752c5510aae2a32751c0ff08f13a8617483230739) (ReplayFast.packedGroup 6 0x204a80ecfdd18e2204c025882b0f36403c7894feb82be3e2a3d7c7af203a05541ca840f2066166c73990111fd61eac81ac82d0ff140ce1ca9031902e20743e29029861e0ce280ecfe5033210347ee8df71026058c7dd47af9fca40a40cc840f081a40742cd8fdd072a055480887ab0f5e20b440e87770f861e240a3833d03aa02c405982ab021a36ec0c3803501c5407636484870a1e13ac4098815105620b43d5901d205f1dd432a848703660664206830f029a0524059814f1b2212f4816c45f08f540a602f8fdb105a1eac814901d1bf540a602f8fdb105a1eac7fb8ceb203b0e548084fe5884a3f946b55017844201e27fcc53b07b53fae206901c9fcb3fe4211840f010e3fac7228e491c8e2f4c7f2859b200e205c721881d0ff6405c6f385172051405e206850502ae12827f5c0871ff2108c7f58ffb202e32745968ca10a2e1b24814c4ef09e21234054805308f5405e7f580870846405c8148fe32057205441687ab015a097c1178284a02f108c7fc9017085a09e435b8603133d40a67f59027810e145c05480530d9213bc812c4f120471234810c65508f5407e1878966a03708bc03450179fda404c8038e751fee3452809ce791fee34627f6c0871fc2003c0544feb884a3fe4211840f081a3fac0448ff11fda401464f90090b36406c64d4fed9f0e37d480b840f072a3fb4809859a9fdb39cc2828feca0270e54809501d8a0a3ffa7f6cfed1ce5406e282816f2033205c77a84a0a02f3fe48038e6ea02b166c809c815105a1eac808c2270515403e207825f201b0c3c123500b890e13ba7f5c0871bf20e547f9882d0f563faa804cc9d1942401e24386c9200d37e6211840f1bfa37e47e186c91bee121c803c50f09dd40166a58ceb1fe231c27fcc4251ff235aa800c5112001400e2128d6aa003060424384ef097a12fc366863f0d653fc60428ff09fff05bc2504ff99ff202142078e6d0b36205441687ab015a097c14383971c813fe62078e6d0b3620644028757084a3fe46638ffd1ac53fe62078e6d0b36206440287571ff23fec61b8c8b1ffb057c0474ffb810e3fc27fcce6d1a223fde0118fd09feb021c7f9882d0f560a1c145825f015e012c1138c9e9fe7021c7ed8ff1809602a27f7c16b011d3fb67238163084a35c4043840d09421ff440287b11fd70a1c12f80ac9fd3166c7364fe7896e25da7f2c6c91c913f8e207859b1ce93f860438fdf830202527eec40f0b3637ea7edc751102a103c2cd8c9f1a2e3f66011808c9faf10e47eac28b1fa73de43f74fd1881e3eb27e7c6550ca213ca7e6c4f5097d3f2e32a865109d53f26045874f0ea220ac41687750e8a051c00380689f8f140c7374fc5804601a27e1cdfb1f5233aa7e0c1531eaa02cc7c2477b903a1dea3c0c5f70ba503d60a4814b01ea1e040d34fbf811e3ef63a78fbb90561dd47dcc30f02913ede36484ee9f6b00cc03f4fb380a210141fa4fb184ee175a7d7c2291e193e2e4098819105620143ba87571f153eb67cd808c9f531a2c7d44fab807203927d4c1771f4f166c7d2ceb5011d3e8e47087fc874f0e9c1db82e49f3f0aa4153801e9f373ad42cd4f979d1e14147054f93825201ea7c4c4251b013e1e2118e6a9e17008c1178f0a9ef71cac2e287249ef320143d84f738fe21ffc219840d093d3dbe75583f49ed300e423283d49eab00a40b2808a9e8b01f403d8307025d3c960d481ad05c93c5e282843891c700a40488eb50b312386402881891bf106427645bd8b7a107a46ec10308f11b4e32886d291b70a8c06d82fd057d0c5e1528316919b17d422148cb91c2236c46586d71199236e37186ef11c5232646e88c911be1bcc46d48d59f263d547a288d49daf339c0b08de2837f0b3c16581be91433da4435489f91322284377889e9d43144425f47e58fca105a6b0c08d19ff10cc462c7590f921fc218bc385062d197e327865e914722ac09b8892913b00f4046875300d21d1e410874690f7193c792483d8346212a41ac30f10b5198e32786628f73094c429473f860201e20decf1710da1cfc0de81c106a21ee41e0473f9f3e06f40e088350e7e1ee63dc81bd03821c1c1b38f96906b33fc3dccf1710da3e7c0de81c10e321cfe7c3884a86cf106c277887709d506f678b81bd10d907164168814837b06f40e081c51f3a20d43dc81c1010e106c0dc84eb020e06dc1c28367098a3e74432885f10de216c0e881d30c9619a442488470d8204bc41e873f1f111ee636a87b911b120d678b886d038a07041a38f9d037a107441a8e370e2a174a41ac6d51eb61ee63278ed6868f021c41a41c5837a071442f8e371e2e106c1a38d6109e621bc37186551eee21ac7cd886c868f228c45086e3113e193c7cd8f76838b06f420d887b10be3ddc36a8f17038202147cb884b038a21b4287836d031e064c1a387110182037406d832110b621ac431885705e618ac75087b9056506f644e8f1703823de47b281bd10da1c1446241bd83823de47b28f17037a1c142898d61114122767bc81c11eca3ddc42f41bd838206f47b2889c918b07047b7852a837b1af40e088c51ee638dc28385010382021c0e581d107321bec7198e311c3e3e8c7bd812f031206f443e4f7b86163e7444f48c59ef623127cdc30b1dad3dce7b98f9f11313dce04380fb1f0e06dc1c688cc913b3e7c425487b89de)) (q (ReplayFast.packedGroup 6 0x37e46758dfd1ffa143c364874f09d620ac817507787823fce12c893e9f6f3e1c72f4f598b8a352e12c8aac89a31344720483f816603423d7c487200e3d64277479d8a3610fa268c4d11ad610ac735879d0f5e1454221879d107e1ebc6a585f50d6e253413c82549a97021413c8c9f8302412a3d7c7af1cbd326e28b8fb6907f1e7426887af1a9620fc64d842b1fe6327a83ac6d109dd327e13c8259193e214c4a4894d127e1b5435b851b128a21ec4a586e1129e19ac2de8381090e1b4a7f9c7af09a2352c41f8c9b08560e5c64f4fe39cea3ea47384fdb8a363f46204843e993f09e412c8853129225342fa8e770d6e0994243905d1271326e2078d71198e3f447d480291ada411c69d483f89a23f6c41687ab19361ebc268879d1a963fcc215883f0a2a0e5c7f14c9ba0ea0a1a61bc40f186e327c7d48c9aa0eb09947f9507384b23ccc55050718bea41be36485d2a0db17d4835c25913f5419e2fa86c9200e1c9c27787290cde419631a86b89fe735c46638ff71895352e687815f1fe51e763ce81551a953f7631f86249a9713446a58fdd102620ac3cd9064a0a700bc04a479da0a613443ce82651ad51e761ca840f050e1eac416879d0489414e26887af1be6352c7ee8815102e20b440e87ab0ff6414c6fe839720cd41a60868064a0cf0994143506584ca3922831c775202541868098ebb1025417e7248e3f0b351f0e41687c2a0bb16fc20f505b86060eea82cc30f1c920ce43cd882b0f81415e27c84a0a09f1cfc0fd500d88ca03927f5c30107793e2e2068f8a9c93103c8064e3f9dfe204a268c4d11c81369e3bf859b0f92206a268cda7010e09e482787af1b4e13442078e3f033239247948feb0b3636ec809877510561ea481b8e7920ab147c4664feb89a2369c3d78e3f033239247948815105a1eac7f59037810e1b541cb828704be02ac0078fe1012a1adc0f089769fd7204c41587751fd6404e2068f8c9fd73fac6de8ff58a3e110a7f5c5f51b793926207840d207e399271fcda709a2021c207840d1fe202a4056800f04be02540bc8e3f0b3636ec059900f0f460c3c402877d029538fe40a882d0f560a141178c989b4f13443d78e491c8e340c71f8ff71fa2322c010802900963fd46d34fe9824601ea724c4d10f5e39247f58fe89feb048c204807a9fd7021c207816302be345c689859b0a36204c40a8443105620b42fa879b0f563464807839701560a2c0258ff49fd3057c6874e49881e10347248199206e166c7df8d169c9313443d78ff304f23fa47fd8e49072e146c7f1c4430bea404c6504fbb84b22522724c259129225342fa86b6907f39d468a8ff719391bfe09282e50c4611ea268c0870f5e09e42078fbb1fd63f8c7228e471bce38fc2cd8815102e20b440e8787107e1fec82790551c920e6c28086ff09a2076282ac40d0bea110c27a85190942390a7f1cfeb010e09e47f1904f829e412e12a80989fc73fac3d78fbb209e41540cc8e5f072a021c207840d206e3f8c2cd904b03b21e1c41687770ff2051c25080b31ce63c9c6dd5055a09e0e54828c087207340e4056504f9fba204c41587750f36413c0cc9050a0a710342fa844309ea14642508df6a0a310347dc504f810e413680780ac9fd7103c7f58e471a063fdc2cd8c8b1026012c4158f130f36097c1224feb8f5e3fac0aa840f1be637ec6758fc302e23fdc6fb8d9118e2411e2048f689fd73eec3d7840f1fd60e547f481991fe6411c7f1859b1a2e023c3a8882d0f0e0764825c4f50a02233473c5047872a205441687ab050e0a2c12f90472093012c7894ff3881e39947d38d0e9fd3021c2078ff3105a1eac143828b04be02bc0258fe9208f20644028757011e3fd61138c369fd3166c7fa4fbb9fd23eec0a790471bce20440a88da6a08f3eec0a78fe9102205540ad8d90a08b05546f94fbb881e3eec723859b102a20b43d5881310561dd47f487af1c7e379c0438279081a401472483c1073625dc14386b704be3c9c0568da703323e32802c51311993eee80281b51f760e5413c8f33061e257c4b289670e2e0f02815c45909453eee8028199081a3eec7ee5005a00a0e5404380ad04be0a1c3d5882d0f8640a2802cfe90112026c0438fdd20564012821c51308853fa67f490411bce054c681504182be05546754fe99a22103c0478757100a20647f4503d903a1f127f5cfdd1f4a33aa3acc7c90eb11ebe3d790029fcb043403347af9fca0664211840d0f5e06bc7228fe3102620ac3ba903d1fd6345281ec087081a0c3c0a4816302b639c47938db88f5f021c7f281990846103c3d78e451c8e379c0d9859b1026205440b882b105a20743ba87870ff6410464590431a0600bc81e814f0129410e20681531f154106207859b102e20743fd8815105a1fa43d58787102620ac3ba8bd3084639147fb8d03207a055c0a88e431b4e407472485090736410281ecbd30846391420681470166369c81e8e43203a3924284839b03b14076364901ca07b103428284a0a03b121c0c3850f097a40b427547af9f0e3f940cc901d0f5e37d40aa903ca083076c145806308711e2640e8788a07b103c206903d207f3eec2cd503d872a39e428481d90f1640ee40287b1202140767f28199203a05541ca8087081e40dc2cd8c9f009602ac81cc25f201e0a1c3cd882b0f5140de2068fbb9f76) (q (ReplayFast.packedGroup 6 0x283c505841f07c216ec5064ae9810a108425b8e810d0a2bb456e841f07c216ec574509b872a121c13c83c1010a3f3c84d8a0f083e16f42df858f09e602bc029847b0c1e112c35984c0a1370e5484d8e80a14310846ff509d89a23d6421384210a1e39f27f7c4f50852108413c909d0a1e0f047f78cc91af635346be816b072a240c84dc6851fcd3fbe27a909d0a1e108484d8395214a34840b590a11fdd429621084f5213a143c84d8395090e09e420790a703324294342859b102a20b43c390b382aa3462853c3c11f6e021c12c905d1559427621484270842347c6bc8e0302d60e5484e90a18eae1d44402882d0f621e1c14381d91f9b097c0cc8fb69eb313442148421081e3f347ac8d7b1a9a42846be50a3897a18fc3d74f59884e10842078f591d163a2470190a18d0a0e5c8534f599eb210848518e05072a121c20690a103320554857867f061e42c619c81491d761f02857c421182230340429084a143021427790a12157172c20f50a3890e3d6420790ab182e166c40b881d0f8a428a60bc085084219fc3428c17215b304c84250ab890e10842078e070d0a0e5c2cd8817103a1f142109029029e056c25e84651b253d662148421081e42ac7ac8cc91af635346be86851f363fba855c4270842103c7458e890d0a3e6c84e4f598842121c84d83951eb242a66908fef0eae20143d8828704be3edc0cc8fbc9eb30e54210840f1eb206648528685214f166c40b881d0f8a055481450a59f7a348a7acc39504f23edc27783c11eb1426e2078e051c0e33b4342859b1032201484bc7571ff93f362688429084e10847e68c111d1235ec7029007072a06640d981551f7a348480e8fe31b8a19fc809877510561f048144fbd82aa10347de8fee9f9b134421484270842103c7e6859b102620ac3ba909b212e2de46bc8d4d090e1b2480384eb0332041c80e8d3d02ce404a84bd097081e166c40b881d0f8a204c4158775213e428e0aa83952051428604280aca13f10845d79007033206cc80e8d9302b6404a84dc40f1f9a166c40c88050eae134484d909d884e108468f8fef1c05426e268840f1f9a166c409882b0eea108420690070332426c0aa8fb883ab10347f781552026051c19e81d519ba02c4155810d01cd426e676815f1f1542662138e7c9f9b19fc2688429084e108484c8b791af2121c7e6509989a219fc7f19097884e108473e508d8d9242323a4c81d0e91425607d8f4492d325cc21d8968a127127c848d0350fd1423e40a882d0fd142363938721060a0eec0da827509de10642e94fe3a00e06cc7f144d189a2390261bc7450ed320b43b4406f80de00040364b75821a07e2268ce6d09a22dd461b508b85b60eea5bacb751cd9421684284baa113118c22e8df896eb2dd4268868521121464737508989a22dd434284430bea39ba843c7550f120772842c4632107117468b5081897641fe8038f818d9213ac32a8f80a0fb13ac32a903b820e11ea81cc22f1f9140be410876aa05b1de4804c0b302953e1e24384bb205e12fa750c08f20761d5a18cc2a506312dd65ba8e5e993f021464f4dfd8222404c0ea8ca18eea20ac3c24b7589a22dd47368c378d1639a25bacc37010a09e464f8b74992f121c7504b7596ea3e1a5fcc04b005e01f23c6c7c90f192dd621284d10cfe121c5fc8d7116ea1a148164bf9986e134433f840d192e06640d98bf90d0a37ec28481551a321e1c41687771f712fe624380851fc637f45fb8bf9072a05546508dbd030e1304233845f1a2f37e420f4ca1a0261dd441587a90f0a0a2c0ea8221021a044468b8ca09fc7121c28786c909763dfe2758e638caa3dfa6fcc58f0b1a189268bc04b005e01e264bc4d1186e325c3428e6c992f401c6fe8395010a40e261bc4d1192e345c8048425084637e47318fe3035e3fec61b8023011a1d5c3a88805105a1e8c3a28087201e02bc01d840120353f8e2078fe2a0f706bc64d50099cca1a2c7304df989a2325c68b840d084a37e41ca816b1fde1d5c3a7880510561ec43ba828704be398c7db8fc383323ee27dbc0870159398e6b8868b1ad9345e68b868b1a2537e62078fc31bed34661ca81d8992f13446fc8d191f0e39946878e630856325c6b44e499c920c3c6d9c7a10ef6052264bc6851cce147433f840f2012057c7fe87570e9e1d44402882b105a20643d887a30eea1d142cc8fb70a76325c0cc90131b66418e0be8fe588ca130a64bc0870a3a2f9c5f48ffb015e325c007803b00aa014c01183db07ae0e9c25783f91fca07d2804c67f081a12fc25d814f02fa11648044d198cfe10342438511097e12ec0a7817d08b234646879009a01236ca68cc487084a34646b88cc71a761a140478d730e9e326c415819920c534662068d190d0a345c6dd9009811e00a4059874f0ea620ac41087750ed641e268cc1af1ff6121c262840d1a32402404780230e9e1d4c41588210eea1dac8038dbd016641e60a5832b01a93ede207825f050e0c9c1234d19993634626fccfb71cbe37e47365041833207626fcc425090e134433f86851bf22dd4816cd730a1e3f3680386c909763e042754df9a082121c268867f010e37e481683951fde1d5c3a88805105a1ec43c3828704be02b40cc81d909ea3f3425d902f88ca0632816c48716a6346428790070d9212fc25d81b309d640b40c64df9890e) (ReplayFast.packedGroup 6 0x284607a850d090e0894268842904f2401c27783c114220e545d48cd1011e1d5c40287b1181f08a41454ba984f22ea2508c2790782355470d8397175116ae2838ae2844b03d411285ab14212aae4bb8aa98d0a1a2c6c44a11872a20a613c8c030782064c48145ab844a0e5407a84d10852103c41481990b56284438786851f7a334a508c50d090e103c36484eb0caa041c23d844b097619fc50845ab905203d42868487044a0e5413c808703662eec1e08d4b1816096420f858f0b761acc2d58aab0c6a2aa42a98aae9817121c25f84bb031a117c603902109d5301e04385bc97771434466482981ea14342438225072a13442148279081e401c27684ef1f9e0f045d488291423166c40c88050eae023c66548298cfe12fc0c684bb097e03744148a109753021c5d44a118896119c23d82d71a2d089607a84d1085209e42078225180e2eec0cc819320da0f0435b8ae91422166c1cb8f8b19ed301e2078cc31f5235425ddc2791ff6300c2078bbb18ee3ea46194c038bea064c8354bbb84f20f0435b8ae91fee33dc1cb8bb984b22ac2574c6850d163852112c0f509a210a4207822515d2330c7d38b6f0a1a121c33f86850976355c36485f50e421c9c31c83050cc12ba60cc850d15d12eb6025905d01552ba6207840d207e021c243867f0d0a3f8c5dd8ae8844b14342438429081e401c2778fcf175a330c1128d56975b103c7fd8bad1866089463e4bad810e09e41e08ae91fee33dc1cb8ba984b216f45564ae98cfe1a145dc908494631a2c517cf8b0b3503d6268842101ea392a407c1af204d0e4e23d86cd09d503d62688429084203d46ba41d5a00e400207ac1d509a2109c210827901ea203c1c981af193e058c741480f83aa03d42688427084209e4207840d072606640d78e89193e3a0c345903e8727075407a808709a2109c2108fed015a097c407840f1d120e4c741480f901e4142516ca2f1d0a1a1c5164a2f8d0a1a2c8138e86901f021c0ea80ad04ea13442108397145a3ccc12f8279081e203c82f4a2d810e02a40298c111d1a145c364907b09e22836246847a901f0c9c12a893c87271a2c82f40f583aa1344213842101ea06640d78d1f02be10347df40f589a2109c2108ffb01ea1e8c1c9815f18711e8e0af880e87270e4c3d1815f1a3d1e8e5169007141a1e8a516c15f1a41283620786852029207e0fb81f306060ef23d1c15f1a450e4e7fd8397072630e46538cab02ee401c652439386660e5c3d18393101e3fdc0bb8e84901f058c68e47a39a3e3fdc7444393a00e348c7fb8e8c81eb3fec2688421084e103c07a8c39194e32a41c98fa919490e4e7fd840f200e32ac112c6851f4d03d626880f508420e4c26881d501ea089420790150842103c3458d1d011e195e3ab8805061e1e8c12442258842109c1128ea11a3d08962108511090e401c7e7822507273a846904225881e405421080870cfe1a1485640f583aa3fec2688421010e103c40f80f5187232947d48ca881eb13440ea808708423fec40f8427081e283426881d5010e10847fd881f07220e4c1cb838f038210a4213840d145a195c6058c0f1a42008c047874f0ea220ac416830f0eea1d1407a82251e05195e0ea84d10842103c206859b102a205c416881d0e8a203c3fd8ff71a3a128c22c8d230a2e1b2483d848f0cae1ae431e822f1e0600841ed46578e4a195c11783ff1e0615f40108ff8945b1084517868b145a3482517c4211a3a28b6011808f141f1d444168745106d207e1cb84270842207c65390071955207e1c88393072e0e3c2138421141e347c7448e8b1fee008c28e808f064e1d3c3a8882b105a1dd43a28421084e301c6018043038210a420680f5029608940598065103e370a507c3970842144424390071f9e3a346918c131fee19fc8424a0b8896189240fc10d02fa07d20eac4d103aa207a41cd0190b3520de1178f02903f10847254809903e181a0eac4d1084e10842078a0b03aa3a0c7448e030d1605bc4044825861e1b0e20690b083ab13440ea84211cfd075650584d10d860752404d0330b351b0e0aa8395081e1b0c387d0310b351b0e3458627884239ea0eaca0b09a21084207840d1c021a2c2cd8813102a205c415882d103a1dd43a287c50ff607540cc81631f7107562688421141638040b1902909a210841cb8e070d920e441c98bad141638040ea8427081a128c250845909ea13bc2478a0f0a16202c40488271072209441b86c3146228b438786b9145e189c32c4a0f88420e441c984291a9a3fc4639804317522eb4213840d032200d4187833b01ea052c15582250162000c83480e8941b3a0c68f8fa91d11075650584d10852108420781d5199235dc7d48d7a83ab13442108a0b141a0e5485484d10842282c5068ae9072a103c2068a0f0332064c7ac868b0b36204c40a8817103220ac416881d100a1dd43c387c50ff61d5c81581d49eb33ef468e4a0f89a210845058a0d15d20e5413c8259141e3d641e086b715621a143458e869eb3064c4fa871f13f51e0e4068782941f09e42108a0d1f6e096413a8ae9072a064c5074ae982d605bc68e4a0f93ea275c4fc83bb03920c0c4d64a0d881e38147008fa919d9282e7ac909d0a5213442108e7f09a210a42108d7509a242840aa84d11eb23fbc84e8279078242841ca8487010a108484d84df15d2)))) (q (q (ReplayFast.packedGroup 6 0x145424390a3192d1dae28a840f081a121c0be86ff19a6330434280b30b36204c4158775061e052a37fc40f081a023c3ab874f0ea62014415882110321dd43b5859b0cfe1a1425d8d4708b202cc0149078860b089407a84d1084e09e4182814f03e64154387876d0dfe057c69846ff8dfe053c043879b0156005c007805502be2d8c5b28f2502b6338c092900c8f37097c0af840f1a661a1482f476d829e021c0568275103e146c37fc15f02c634b20f9c0870a2a06bc7fd80ad015207cc0fb837d00aa014c181881f08861c2c78886550dfe1db2182c0f5044a13445558ae9084e2af4207830520aa1ec42cd8813102a20ac41687750f361eac82a8f29010e403c0568199206e28c2556c6750da528c68098dd8860b109c55e808704f230b40258ffb015606640d6825920aa1adc55685c514621a1418281e313fd28c62078e9d146234ca556c25920e627ec56281e1064e2ab261fc68b0b3530b62138abd185a32bc2138d27081e3fdc7d486851d3930b62fa82791f752af613c851b193e1e7422185f5157a34c474f839716de102465d4b6f804608bc563c08d1e0e0a2a55ec79d0812146c22185f50f3a0fe413c8c9f081e2af40cc8ac7187e32f43428a2e958f2b1c565c3970d0a2092563c40d1a66008c81c4abd84f2327c04380ad1542097c13a85c504b2207c258830516de32f2182c279072e1a145588acb157a0ef43708305158d2dbe7858d3295bb008c7e44aab81ea0894549c087151f14540d780ad0152014c2218a110b8a12348108f1092e32a3c53f86e1152525ae12c89490a2a021c0d780ad04ea401440f83e10152014c02a800f002e171478881950caa398c37f81f91ec603a21f0c087035e14542438a11088508961f0822509a2109c13c896b029e25c40b5816f0e1e34b24b8c14f1c2205dc3878cf292d7089426884271d2a03d42688427044a0f844b884f512d525c67058279119a0f0435b839519a20e546a58e9c92d7355c74747b18d0a1a2c74e478b809600c403c45ab8d9609d42e943e189a2109c11283e1029e09e438785ab02d6349a2d5c4d1044a16aa1f0c22501ea1344214842707c2360421382790a320f044b5870f030e12dc2558e9509ea109c4b88b6f1542066455590490f6220143c58d189557021c82e4aa1810e2a824b8c0871c3230b41cb868503322a84576496b884e3a542138519081e3a5c342859b103220143ab808f1a4d0f8611284d10852109c6c084d1084e03d4112827915ba1c3c0c384430bea0f045558e95033217d4043842704f230b41ca83e1209202ac4b5805500a606ec165823d045e248a1f0c4270bea0664616839504ea170c0dd810707c125ae3d888050efa404c63343e192e20f844b54c2d881e366470c90130d0a369a555c279088617d41e0870f010e109c056825f04ea16fc2e18f33083e12242588aab1822385a555c42715560e54213891312da25c44bb81c907c21a14477896b185a3a8a555ce19072e1a1482c43858782240a18dc2a5070a0c6a3d8c395081e20643d8859b0d0a2aaa574c4271d292b7626880f5044a16ac1ca8279088617d483b4aaba02232f22d5c4271c15089607a84d1085209e4112814f0b561434361870f810a412a2d5c14f04f216ac3878aab15ba059c0b788111a812b76555814f1aa205d44088d3495572aac0b5816f19992aae6a8817719851c3e0a7808720961b0e0aa816302be33c22d5c14f090e12fc25e863f0f5e3e0435986130c361b34387447b8d9a3dfa112c4d108521b0c112847b1b0613d42148d571afd11ee11286c301ea1344214827915d20e5423d83c10d6e2aac6c68d870d0e16aa555c6b704f20f041ca8aaa88f72b7423d837d1ece0eea23dcadd0bea1b24838823f0832163c32a84ef06fe041c1dd83050e4211ec35c4add8bea1b2456e864f0e512ba611284d10852353a56ec5f50d92419c39387290c6a1ae430d848f0e1f40ec27542258d8603d41128279200a0f043878add036a35545744d57881e1034345883895d340145744adda00a09e41e08085015a09d46aa8ae895b71a1c74843df95da417421d84d715b60f7c56e4b6f872a25ca574ce0d09ea103c2068ae90b36205c40e87fb09423822387c27901ea08945b7870f200a0f040da8d559e6630426a5c68512ed3346345897698230e54187895e96df110c0428b6e8e1f03d411286c3200a1adc3878e0d072e09e480283c115d225da5b7c0ad142202a42e2848d00a64084278470fa00a0214207840d1c2a386c345859b102620ac3ba879b1f864132361c70f01ea14342438225010a110c5b785bd09d6041c0cc83950d852eee30c858f0a9e175a23dc60f08f51b0e18786c30cfe398c25d4b6f810a16f4277470f977603d411284d10852103c6aa8b6f1aae0e5c342870e96df2dbc2868487081e401c364819909d6041c731901d097634d433f90610b35302e4bc896d0dc225d25ddc225010a121c07a850d088609e482e80ab001e2ea612a8f00942302b42e284ee9053103434386938a0e1282112c693044a03d45088395105203d2550d05d01592846709827918060f0435b8e1b072e1a1c5dc469384f203d43498bbb07820e5413c8ff28d2728440cc80f50a1a0894268842904f235540da81b30d260f0470d83971a96302c33f88248d272edc7f185f50d260c6c12c830f1541) (ReplayFast.packedGroup 6 0x11f632a847c9207021479348e382b202cc7c28090819f122c067426984d20b9241cc40b07ad20962c088e2903f09c42e847c582461f1240cc04d103120761d1826f0535206602782e48f8b1f140724815810a3f7a407c4870a2213b23e2c01700f11ec6042818120a51e6e011879a8e9b1f243a6479b8eea020a3c9c0851e591dd63f48751844a022a3a4c3fb0869020e1fe84348103020400780828e2718f435946278a32110a056c0431f8901b6056806d1c95181e16386070f261eea036c06d0842179472343df881a3922055c08700aa09cc05541f3889a1242067c4890c4902b603680ad019e4264056806d1cbe033e21084230bca39d2056c06d03e606bc1ef80cf0842189c35b8a2d010e02b413a8f33203d189e0f983e1835e021c05684870a2242ac27743df901e07ce03681f3019e10841ef815500da07cc067842107be0e5413c83c10c4e0f843a483df04f20f041ca848712063f9c38984ee87c310841ef839504f20f041f087498d6e25da1f0c3df072a0f84389c1991049189e03681f3019e10841ef82790782189c21087c50f62121c1ca808712f2107c36c858f18260c3c18e895e8c4f10843e287b1090e0f7c1ca827907820f842708ff30cfe305c85743e1890e021c85580ac83e707cc1f0870f00da0f840f9862703321d4427a8713072a103418781490eea20ac3c281d88e271d24389475180da1764313819904f2423433f8713881a209413f8e488c4f1c4c03685d907c207cc13c881509ea1e6c1ca8e5f0ea2189a3cdcdf30e921e6a40ac0870152003c00b80ad04ea1b2484684ef091e02543fc8a6f03220eec18182f901d11c4e0f982790e250f86036842107c11c4e12c819311fd10be0aa815f19d907ce803827900da1764287908d03e606d4217881504aa1c4a40ac40f04fe0e54187909f048e1fee775877c885f3ccc13c8259085d1c4e49f83bb0e260c044a58573123510be187893c83e710bc287806d0bb209e4803908d033219fc82281f2885f143c036842f200e06d4799830f12c11fe639390650e511f16343868b1d191ec674285e31d0d1e6e3cd86268eef20b43bb4627881a189c25087fd100a1f1c814479b88421db61ca8dfe8ea31084313868b1cfd1d26702868b1c011c3e0b181551c011bfe18083ba89a33d443fc447b8e921fea1f0c5e51cd90f7e70285e31c0d07ce6f983951049033e0678e650bda39e2067c5e30bca399a036c0cf09a210a46b280cf01ea1344213827900da053c0f98e5b0e1e34241ef83e102c239521f0c14f20aa0f840ac8dac87c3146c13c83e119223fec09181ad03f63fac3c543e19fee19fc7f243df884e054c6f641f380da053c06780f504f207cc387814f03aa121c28684bd200a12fc221863f15421acc0d9847a83ab075467481571a0d07560a981611bd501b606784d100da07521c9c745044b20b43a841d5884e393a036c08701ea2a3c07a81d509a2033c1c9806d1ca21bfc21d84f504f240141e086b7010e08941f0804b1fe200bc824807d00f606d40d98273060e1db43cd839b0d060f7a3cdcbe317ca0b923b6cbdd17c20b921f0c76d07c2394a3b6cc8f1cb20ffc1cd896880db03d426880cf072609e480283c10d6e01b46f78e571cba0e6c283896c80db10fc6f4840904f20f040368c95191e0e6c283868315c501b61fc82790782103c0218e4d0eda166c4c58977102a074c4168745045e01b23b6c6831ca51bfe13c900507821bfc6f78e5d073625ca37fc443088213d411283f904f20f041828968844b103c206822487c30e6c3418976872703d40ea8087019e1344243850d07c23c9c2219005154206640d98c0709d6398c25d867f0f360e4c6f78c931cba36bc1cd8dfc8727103c2cd8813102a20ac41687750e8a1eac1c986ff0ed91e6e0438bac8edb404c62e46ffa02208bc1cd8f03004a36c21c9d0131b1d075607a827912d6075406780f504f20e4c6748d071a16300c1e086b71a1a0e6c3418bb88727033c1c98e50844b37ac11288388727103c0478757100a2064757433d804620da182c39b1ca508966f886831bd50756067822503aa3942112c487010e03d42868443142206cc13c83e1200a0f040678ce9169e34341cd905d0b7a02ac27580551cc62eec25d86b30c6a302a0eac0f50a1a0f842078f870cfe3e9a067c4d1060a033c21384291b01033e13c80cf029e1c3c067814f060a089407a84d1085207540b1815f1999075628a84870eda325c25e900503560e4a067c30509a210a46c180f509a210a411283050dfe1454221843f200a3ca420781d5033206ac19e859b102620ac3ba879b019e404c6a0479b810a121c0c084bd1cc616f4275433d955206043d841d5a00a10a420781d51552166c40b881d0f8a36141cb9028819f103c2148aa90b36205c40e87c50ff636141cb833d102a20b43a283f9081a128c2048c4f1a7e032c0678043045e01aa3b5c48709791bfe18284d10852360c3cd84d1085203d411283050ed6066437f881f1596334a40fc40f145e1ec633f8c9715511bfe0cc8279081e078437f8cd3072e1a142cd881310561dd48098cc102fa1adc5dc46ff881e28bc28a8aa9090e05f437f476b8a2a09e43b5881f05b60b743689075141a3c423b5c429199614543b58aa91fee3f44627479ba00a03d21c9c63f0d66184c30d83928edb)) (q (ReplayFast.packedGroup 6 0x238486ec7ef0869436e0118eb58b323ad404650d980461d2486bc8c50119391624187dc8eff02cc3bf4e1d8842108c6f38e1d1ac6391486ac1af11c5434e014808ca1a30a1405190cf8eb61ea2866c52d07e9432e28784bea1931d6c77850c78b0e174a862c645057942e611690b8a1871e5c10350c188161e9a85fc067217b0fe41ea50bb821a03a285cc0270a82400485bcecf040d42d629d87a6992b160464a437186e2099a0d9c1b3015142c62968624a15f123c246908ca15b16042cc88e10f7d42a610b81fea14f16043de50a58b021f72851c40b1ed142867f8909f8712412284ec4d308da0fca84dc581048920a602883f510520fca84cc6830a0e129284ac4bf097a18fc3368624a07702cc81d5027849e3c0270bc19f09f6409a20bc4171dea385a846c5430a8a1892809c03d202541ee012803d1fee1d143a187770eb6404a83cd09500f541de2ae8598a0e7066c5184d31878e01240cd872f1a6141b63bd800ca0d7086429a81fea0d310147b450678a761cca832c2e5024e1e2a830c10708f9417e31e854684d302a41348f12a0bb06cc0da82e484d30e24134505988a6408270bc4fb1c2d414e12f8f12a0a3121c25d504d8e8a089455e504b817611c422b5045833a12147e0503f859606ea81dc19d090a051a793c1651e4e3fda81cc05300aa0b927decfbd083d40de241819b028e40ce65081d6a063120c0cd8d33028d40a62c082491d92023a813d00f03ae40763c48760a033016c172500f8856403a809c19b2026027a80ac0b301a5403e0cf809ea01b0124214819b02a63afe04f8ebf0115119e354846709813dfe7bf8624a00308b47814ff9807a019a7fbc11100cd1f4e1f287d3013d3fce27c849c9d8709947614fef805e0252189ceeb0e6d0c4618883130c0d030e10180c30e613fb612780988d77022c35d87549fd7068c4044fc39f8628b27f3c42b0346028a7f2c0e30c8e03927f1c1af1ff53f7e0558f251ff53f2617d82bc9f871d747dfc22501193ef62c585890c493eee07180e50c8e0af27dcc64505853e9e05981591f213e361f2825f1f1715242e84f878cfe12727c2c0bb0c493c6e2158f1a9f030bfc32f4f7f8176115a076c2271e4202b2073c3e50fa628b2009c0ed0026039a7bec2271edf3f641c98fc49ecf150c2a283cd019e13042d2841e9ec70e4c0464f598b663d4635480cf083d3d26790833c9e5b06640ac8f8c9e3b3c740454f278726022a790c3931fb13c763a9874700cd3c6e0d1809e9e231d3c3ad8e5c9b6300cc6d84f0f846201e2783c6a30b6504a62f9858700a200cc2028db107aa01f41f9812902423cec7b786d104de174a782ce5d1d8f1d74112808e9d7b1cb474e4ea3849e025a750c5d90b653a763a780909cbb09945164e5b9d82210272cc7030d69395e12f82849cab3b241224e498152014c1724e47889611e270dc5870be616d270cc77b082d1dfe24287e50efe051a70bc481093d38560948ebc9c231d640454dfd8e621de40a24df18a8a16e431f83da9bdf18fc35a4ded8b7212e41ed4dd9806a03aa227c44f017d36c62028daf80a201ea6d6ceeb0489369e36484ea9b33238439b4d55816605740a3431b8cf60c6a6a5c101020a007a6a3c75b013d34ce3bd8761013d34c63ae809e814b3b7c0524d2d8d06178c2cf40c5818a080a68cc3f90a760f5a686c3d51a17190c2a340d5805a082c06a853b08b20f6a684c051003d33ce20c8c9a99a31a0c2f1859a96eb0e3c5ba4ccd8a76081a661c58104ca091239dc5810e761f9264acc950489330640c8078992b1e943f24c93806e0252648c4190b9d30b62b3856900d1305e3a7808e980f175c2788c038a9211b41f34be5890605225f1c4610c492f861dc85f705352eee0b9802901212ee601c83da975b14b42a34b658d921c9a5a7c12104612ba60198051080a01f2565c4810f792b162419008957b008c0454aab807211941ed4aa984e23c4a547c485101128c601e809e823b047409282e491c709c47db4841807a028233bc057015d091e1328246870f19dc1c383189067068c7c88831800e027a416c511201508c6118823305c920ae02b80a89053012c782482781fa3c6a410c613177520360bd8f7c901300a4471479b88421e6a3a4c4210e91020e2108082900b1b5432f47c982de20a2326c1591e9111be326846e8cb3192432c46c18c961b0235fc64b0d7d0f9e1e383e687cb0f1c1f243e3878e0f8a3ddc8270f751cee3e4873a8f4b1f243d247998f921e623bfc7c90efd1d963e487648fbb20b43ee472f905a1cba3c8c82d0f211fd640687f48fe720343f94801906620223f1c83310611f8640288408f8f20143e3473190421cc23ecc8210fb11ef641587bc8e5b20ac39647df9056200220bc7e1082d1f763ef84168f7f1f8c20b47bd8fba105a163c7bf058d1eee3de82c68e6b1eec163400d8e6a0032397c72f00191cee39d800c8e6f1cdc00647318e620032396c72d001928be04381b8945b10a47634a1180660f5a506c6531e41237622988dc8f9b194c3e6496b8c9e3c3a4b4c64f1e3902be04380ae863f0a9418f431d854a0c7204cc0850131024e04280928cc3193c330465b8c9e196a05fc2a9017d0afe15182be8a9f194c2a741ff854e07fa054c08701510256042809492c3195475144778caa11da23cc65508f1) (q (ReplayFast.packedGroup 6 0x448c3a442ef850a0bbc143520d82ee023a8f2c425007a08bc20091e48d5b1ab43125207890e481a905c05707e948261e281faa40f1434277519b8856466a902c2652407474c8678284a40337e489751ff84ca0a128fec505086d47ee241830f1f9947e618083c2a3cf010c1fe91e6a3ef145421f51e7a3ce020a8fac71703f51da605987690eee1f0c0688145038e0cda848d091094147ce138913ca20f441c0335001804e40028f8c40723df01441fa51ed900e1d9404f51eb80d630dc06851e9884a00f421a91e7a1d601a28f2c43521d63f128f1c483033605228f0c00f1e013c260178f0088273c2404744118822002c209814b061e477e3be91dd9dd609228edc17f0496024a0a5c30f02c6052a8ecc17b07620d928ebc0b9023e03a28eac161028d474e13280a0a3a313dc8e7c423086d0f6601983d8a39b067c8cc51cb80ae152c1fa51c98bd610e28a5c4292295471e2c3912f155a107a7c6c0490eb61f547c680a08f7f160418787bf1dd61d9a8e2c2510131470e1ca828aa383012c83c8ffaa37f120c0ab81469f9b3aec77f81491f9a090a8dec5e50b0210dc8ddd08f0b31459620183d2a13b12043ef875b09f6403c0cf803b2139452e3ea875b0092452c04f846d22c946e602183e4a36f099478551b58a1a10fa8d9c0cf097546c605481f900a601541d351af820e11e28d6c40307a946ae03d91a987e603fc7a24e11894238443ff515fa2be02428d3c63f08d5439e0d7882a88df121c28790e686e3457c04742c586e2092208dc5eb1e1503de07b846e822b046c1628114a34b0bb432c49c38046270a80cc0592031468e419874ea21704447064cff8bce10e2568c15f1065280e01b83da938700f4212910b00cd03361c083be81931fb421940c79406033406480c6938333fc04549b18bda10e2063c0c715a1033606689b0935f044415789ae819b270406689c2a343015c1f943bf86060efa8cfceff0485282601983da920b10a48a5490191ca24040658904940726c450180cb141146762128432a337068c5184a97896618fc3584a8b8316024a53bca9714ee27c419189f494ef2a5c1928329153129ce5458a770ab229ca8ccc03d220e01a254fc0b3005246140a54a9793e62a5c1978a9ea32f0abc5c64aa3a32e2ac454e83231545465e8cb8a9f06562a628cbc32706622a5a8c1c0df230503e607e80f9003d46560be8465007203aa6ecc2a3055237628c9c1830d4e130a8c8c229150920ce75d875b085620ca8c7c77b0fd9463611287e90869082e11482af0415462e2f791328ea33f9c7c8875d00061d428c4c103003d461e2a583f6a30b1dec3aa8090a307191c16051818d3e190c261409d807a02721d0c27b041a0e8257ac425086929c657a8a7095f710642f785b2944f15845134a8b8ae6157457d455b8ab615c42ba8a8aa2ff108421a517d97d60fec5fd517b8ca619442e75179804e45de01e8068a2eb100401e9134a2e7106c16b917180ba3e7a86ec28701ea3de486e516fa2de45c41ff8ca2a2e3397c8b7c3fb080232627c8cfe715ef3ae47c84af595ea2bdc2ba8567150d2bde57a8a8d0ade2c3a57ac5710aee15ac5424a7194e22bdc57a856d15f92bde2b4857315ed29c653a8a770aca29c28b6c5eb0e9145ae2fa843ca2d3179421b4d47807a351c3a75167887216641fc853b07b11e063648780a2cb066427651639062051a8b0c1731776457e77b849ea2bb120421187dca2b701241f2507b82a241ea8acc4f503ad455e08280fb00f5455603d807d04223b4a8a9c02f204d45460c5824b0131453e183823aa29b0eb414c514b80920f8a414c033080a20a2787ce151e1d35562418d54a293101c21f5147876207ea1d1c12300620e8c1d683b31f76206405c8f0ea28b231421b5013856a038a3b3c58104911afe02183e281a704440a880b301a61d9c3ad8ebb202519be00f8f9f042e0b92336c66d0cde107a1bbc3770d7d06b613a81ad1f6d450e79c8f1507b1450639487270c6a25a275ac02b0a823ad289fc51b088544f602b8f12a2771b741b7839e86db0db41cf48db8c82236a89cc36d1ebf1bbc17986591ebe0e7a89bc5e5010544d6212843521fe0282899c5870b6d44c633586d2a0af120482b512f890e107a896c02b011944ae000808aa25317cc2e85127881e1662892c5410e65448e87f8a2ca24313dc218511f8d9217523bac16d0eea43da88ec6c90e510e9602983a4882f16042408416a237143c6d35119806a061c0495117829e12827fbc0251fed44562348be2a227443c46290f6a22311b46d3510f804644360b6808aa21743ac219510983023fb2883cd470e8504f676e82250b021f74047813d0491127677a849ca20b06bc05451038b161624231845d0c4944061dc829ca1fb14140cd842521fa10ca87fc7650fe143f63f3875b146143ee05984830e7534c60598d30a1f3066c04f50f78a0a10ca876d0e321d943d62ee90f38b0215042cc820721e31e6440d50ef8bba43b601390010e9243ae3a687f0a1cb1b24278479b884243943cd50e980863c9e0118f26a1cf1a8c25d50e38e8a1d0c3c887d5040e15441f24e1d884a387286cc7570e9e1e5c3ea83e50aba15441034fbf8842008c86c8fbf00861d143eb90e2a1cb010c045874f0ea61f543a390e387ca157405650e18b0216648478748a1bf) (ReplayFast.packedGroup 6 0xaae20e808505f6094c12d82bd0522191432085b2827f211c17a8ea906f60d0c18b8f33070621bc42f886d1eee212c42a86dd01e20e8204ec1151092214c1a9809d02730c3c42d8f33063a0b2c30582bc813b021408a884910a60d4c12d82531086036c155841d0022005401580910eae1d3c3cb875b04060824110853b00f217cc64685b3007a19041a1872d057a216c09f82f9013a097c14d4115857e05848c1815f1c9a00ac15a801101b6006c0a78fe502b2054c423884310a60d541a4834110c6217c42d865f05e20da409c86d5073e1f3c04687710e9e045c08a803f0e59126e0a981611c110afe15f84650935218e42f886d10a621ac31483411ebe0da442d480d8022036c00d82f9083612fc4068fba867f0cfc1bd449b857e191c06d849b1eae209e1a48852893712540a7808703f607c425985110a3a06fc32f81591142373a15fc14f01b6106c008801b01ca13043208f6b057e12560a981591b290afe0a7841b098212f400d801101ca021c0f885110a3a3ab40df865f02b23d6c6e741cb892a235c24d88ce81b7072c8ab8085057e036c06f841b104e3414187816310b634941a184c0904f0afc42980df10c6072c8ab808506aa209c436849b1a491aee2fe86a50b6d072e15f80db1092057c0b086bb02c2072c15f80df104e04347048123195a008c01e8011011a1d4c3a390be904f072c15f80db01be0bf420d84bd098219041a182bd0d4e0d2c1aa865f115604dc4498ead03ca3d2c70746bb857e036c06f841b010e35946bf90290981072e042808722ae072c0a98cca8397455c0a981ca857300ac6b041cb8572455c0e582bf01b6037c20d80851a3610940aa81571a0a349425e84c109ea19fc35786a71a5234ac2f0858108661a06847859a85730afc06f80112179072e0e582bf01b6037c042801d0022005400d868122ae0ae4677882703ca3494431849720f10ae68ab868103960afc06d80df021a021c0af81610572048c41381e5195a35fc7268843087e008c01e83f900ce1d14429872f068204e442d42b9810e06e415c8e088d03072c04380fb038206dc15f80db07120e3406f81b905721a040a988488d0310740428087199634940ab888104ca33f42fc85d28573106c28684bc83970afc06d80df0836021404386810396332c0cd887d02aa055c6828d2522b213020e5c6810d76072c15f80db05fa021c0a988d110fa222c28685131afe361489c88910d0e359415c865f111e1bbc43f5139857e036c0438343110a0c3c90c8d648d031aec0e582bf01b6037c20d8085010e33bc340815f02c237a4704850d0982222c8ac46818d76072c15f80db05fa021c43e888b0a1a144c7048e0f2436224434386811bd20ae432f888f227221fe43f8349110d486e15f80db2435072e15f80db01be106c04284bd039633bc7048161111a125490dc343110a0c3c6f4921986aa21fa0e5c41b097a021404381cb199634940cd815710f9072e20d84bd010e054c468888d10fa35fc0e58507092a222c4438d850e0e13ba35dc2bf01be036c41380850d7634948ab81631a0a486442581f7026e0cfc42d5219857e021435d80df01b6209c692915702c6341415c808719960bf428f851503de34ac32f8d270346227c8acc3551125455e15f80db10911aee15f80df01b6209c15f80db0d75209e20d851b09791aee42488531096057c0b081371c9a0d0442d449987063cca15fc6bb09320afc41381e51092455c8c14827904e1aec24c82bf22b221248c1c15902c237228acc41b0a3612fc7b581f68d77126415f82fd025e03ec35d88d11b2a056442446bb8556043415f80870d7634fa468c153033621f224cc83d010a1262445c88b1a9e06746c0488b8346066c70542bf85fa02140438cdf19960afc445812f19de03ec0a8819b10fa0d4c449488b810a337c413888b029e0574692851b22ad222e42482bf107b0d4c42942bf810a337c17e82bf1a0a182c187815b063a221424cc18d03d612640ca482785fa0214413883d057e3414305830f063a216a41ec8d1010a209c66f82ab021a222c20d8f23029e05746929029192e12fc69381e5107940a61aa88529e47214c1a9884891a3021441382ab021a222c17e812f19de03ec0cd884a908b1abc2db48278556043444582fd08361aec6df8425104e053c0a9815f02c236546d48dc9225a1d5c3a78eeb0eb621146cf83ad11a2212c0f28f23097d23460cc81a31b9614440fb484584ca028c09b8242904f209c015808a904f0aac086888b0d760bf441388d1108a367a468c2fd0556043444586bb104e1d3c4198dcb044a1fa43ad87571dd636fc212841b04ca214c051819904860c3c64d8da91b9e19741a483550bd2235427a8436904f1d3c4198dcb0eaa1e24086801d002204bc6ca80ff104e066c8ac48458556043444586bb0e9e20cc6e587591b7e10944688dcd0b02214c814835506a6211464b87e509063722814cda911b70c3c81448d185fa214c12682ba911702140438d3f19961aee01480b302b21aec068449981b6106c17e8183057e236c32384ba892b125424b849911a1125644584951121455e20d82fd230612f283cc865003d049e1c4807b00fa455c83c812704220b9290bc6390789485616d8478a3db47b426948078eca201a909c34d0781484605190cf050d483e0b6808ea247))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc0b98d8ea2af37ac0b88d969d5713dc2818cbc8f17048c3c5429784e23aac0d685870be6174c14b82990c3a0ee43695147a1ae10d289dc65307ed44e61268844a24716cc20c84baa1f731844378ca6a197108c85fc4850f7902b63a987470e9e1f5421380ad0aae46e285ec485033a052283cc25f1dd6090a826c5d30d7a135281dc45906e140de12f8288a063012c458502989fe473a80ac2251fd13fae20c85b89fd31fa48e84f57a28a022a755c1af1f6d39267928e48852f09c42c38f571552174c14b82991f6e04141c683011d553f9635291309f7f0a5c14c83010475325e3578183192d3eee08f878a9f1b08843994877838221da105c02d04153af60158ebc9a6310a46984f8382ae40c27c0c157206d235e0b088d685571bbc1554f7b885647327bbc4851fd52a7e0ac8a9e8f37008c3cd414b8906052a7b5c5eb23c929ce0ab91e281a70094069455b8ab629ca7b2c2d522e53d7e30086269eb70ffc7df4f5784e244a211fc5f5047d3d4e01891d6911f10a48ad437386e6223a7a5c51d23252b160ae8ac49e8f00dc1ea48dd8caa2372791d0d715e9269e4d289790dde269a14ec3ad05391cb6396874300d13ace28a8ee49cb7101c2204d9987360a1a269c48109a522e620388b891a7234c2e74d47880e1e725bfc48716f7144425e4b5d880a28425acc40914212d3e28c843c86770a8414f81770d160cea46ac29f0056080a467c48b211908c621083fd23710136026807b169e01f2026c04f009a385411880809197094478048c9830a3fba461c4fb118312048b048bb8a1a110a45cc5ff088122c60188fe8915f47f4462920e915b17ac89148ab84aa025a451c02f00a2101c8d548a18fd2227e76e8cc291333ac43cf489784be2102449c39300dd12a6254841e9123108c27b84328d1f108c3474875807a403a437c151207521b60a89014900b009c40248638806110242fc6390cb5216e15f874290873ac43d6483d88ba129c68b48398bf21102413cf630679208e1e38481084e1ef2406c5d10baa0e342c784e10da5201611690f48fc700e441c40c9893e108c77a80c88fa300cc20283d48ee308b4200802723d11cf676782028e37089c01e80270d870e84034468f89fe10ca332c19f085613ec24091ec8cbb109487b4497806a024a1d0c7430eb61d1476e8ec2873f012c7fd8033081210fc0f2c1e500f50e0e2ee8748869717e41a4c409088104be0258aa881ff03fc09743438cce1a3a0eac6c303a90d067598206867f3b2484d42f38f2e1cda155c2f30c520c9c333839f0fa21a320f3c30f1a9107462c08d990b3107360c18890839718b48d2413f8c6a196a09cc6650d8104de1c1831e81df0e0c2e940db884a351c55e409d805a43ea023c047064204e2023c047010a027441e8d04808f2124042809d027e072c023834b1ed634140aa816319de20346924047839604fc042809d01b6011c0aa81fb19dd011e1a18085013a036c682835510ea22cc45688ab05e20744023813706d234ac1cf88930d4e1f3c3e58d250ee23e640ae8497022e22bc07780f311623d1c22588bb08f2131444741cb827e027406d808503960aac68281e706aa33bc43a81cd11590aae09f8085013a036c008801b02b6058c66f82ab1a49079e1a18085013a34141aa88ab026e224c75681e71a561a9438a851f1a5222d42ee8d1a83cf1b5432e8f4a839704fc042809d01b6004400d834b1ed6341407281630966349209fc085013a021c665813f03961b5432e834102aa058c1878cef1a4a325c69381a311420cfc0f388968683072c36a865d027e021404e8087199634141a08cef0336209c4658f65113d0d06042809d1a0a04fc1a0833f0692079c451434183961b5432e88a08397072c09f8085013a34ac39e871b074234143f181c110c5072e09f8085013a036c0e58d2b0742341439e87e30a3a34940ae8847010a02740e58d2b0a2e349c28e8d250906070442f8085010e027466581a31a0a34ac5ac8b5d05e210ac27a886d10a6218c1a0870910b621bc1b4913b0f9e1dc4022811701e647b23f1c085013a021c66580db19de055c0cd8d25119e28bc44c81cd10e51cf6042809d1a560e8468280db067e1c741a483b1117221d445b88ab19de0bdc314866702ae196434787e310450e860aa816319de147469241cb810a027436a865d11920cfc0e583491a0a0c3c45f88c10dd6230a0e5c8b90e7a22da09fc085013a106c25f8d2502ba058c0ab81cb19be34146778647056a0e844028d2b0cba04fc4214805810a027420d84bf1a4a058c682815719de036c8a343a1813a02145bd88051a560ec404285ef0bee095c1d08f7b114d2016402813f11a92dee0428087013a332c1328cfd075a17dc695865d11a922367598208910f18a47af413f86920d2c09f4877810e06e420d850f111a12fc0e98877110d235e24191d51f06023a43bc0870372106c43b87190e0e13aa467c41b0d4e432a448c6a7097d223e33486c09103008c01e904d00d121fe17d8f4c90871b5432e88c68f7718ec1d040478daa1bd437d88b9116e19047c04045808a011c3dd46458e9e1d6c3ab8eeb1cb50e8617f866086f70bfc31d82bc857f10a47c642ab8966039209fcf53116d04562fc913e813b036c043809d16f62dfc08a8d65061e214c42d82ab027e213a08ac1151e45) (ReplayFast.packedGroup 6 0xd45188b370a0a055c24190c90f0a1fdc0eb849f021a11649334a319832002e212819b14621d6c3f3875d206a00f4282815709063e0c8fe84a10016164c3ee52e58656246223dc2d305ae06dc5ad915108f534c60168d3088f74b940cd82a5122105165d888ed178e11ec5ad814516f924362329266828b054c16982d7036e10940cd890d049a023c3a7875b1d76027c003814525cb0c3c5eb490d83362432864c75b1d7620c278ed0c90e9d11ee4768bb108f62f1a51cc30f147111ee8a98b330802454c1278085006e02647cf814f00763c74206842508462c745c285870be644bc8998b830cfe3bb4282847b09413c768a98b3316fa093c04c9073006e02147cf803b0ebe1d6c3a387e71fee197460c8187173123b65d88bc7025e4ba44768b33025e0b5c1648087054e0aa478e8057003e00e409592e105aa0b2411d822d11d14b860888b989e3b3c7497083fd17d53c760978b33010e4b9401c8f9f00762fac5ad80eb884200e415182a90046444c97880e901d604340a78f1ca5e3119460c52e597d64b8402192f116c62d247fb82710e861d1c3ea87eb25ca08c404185e10a92176488f8b68a5e343a45cc48ed91da2f1c554800f04e244f45e380970496409c5cc890325e22f5a979c54707b54bc660c8beb18424bbe208848308421efa476cbc704e244f409782c905ae0304095809704960a8c976811111da0abc2168bd108160ff447852ed854a0a8c59492eb855e0c3c4a952e9978e0b5c16984c50376238a973c035204d4b965a88b6704621524971c2710b0e44a2970c12f1665270601489c0a5bf04444784d09854e0aa46844dd9830e376296ec13301c5024e1288092a5b702cc7c144a582de129296cc40108694b5e116806ea5ab39f427d8e7aa5a711fc20f52d18fd2089489652cf878e488a0c4c1891ed23d9e7b38aaa86070c0c09952cd806a48a2965c53b2181050e3b381430e5d4b261258096a58f324c962c0972587092c0c852c188b23d1a891c6a32245233e24488ce9d7b02cc75e52bf819e143c25d872708ba1b1c31252bd8906055c34944a58d161292320c64105854aee29d8aaa94470fec8dd439f873e288a95cc159012220243ab84151b5946ee2c085410bba46ec21852b7810e012c95ac0331f3d4ace24184110f7d4ac6649803100f603747a352af83322a3a956c56904054aae2b38575040d288e0198409024d281651189ed0402281230dc61b0d654aa61578208911b05c4157888d012148a61259228a4ff1fec0a24ba5974a2e8c17250658bce49fa7ddc4b10b713d3e0af8f4e95fb3eec83246ad89be11e234dc69b0d592be68a2808c88bf117c05d80e494eb156c57e8af90ac229d2953c15f02b23172952c1492547105412452a18aa2223a94fc03d1fed4a761cc8338a5370d4c0744831833620c48df466f80a2101c1f940d18cde086c17240618406001c03080d0a533066c0514f7f80a2101c4584ecb8a1239ba17ac2f5007a3b2a755ceab196a13f465c446788ce130434b8f7ea52f1e441014b7b890e05f45bd529582f60eb40fd52938d0e415a948c41909811f1601887c49d97088c050809f01e20dd476551078856441a3b5c50d0ed54a3e1c085d29a7305940b58d38a51709ac94552678552499a946c1991de14a2e13782e4a51308b41035287861e1d9a942c5e124b94a0e35e8c0b0dc61ba44c4432d865a394a940c491083d49fe27e84309c33121470c8fa6a033406423a83f6a20f00f4883527d8ca2175293dc1591a7949e628191588f8b05f43e252778c9e19443944e559caa0232565c42b159549d619f808c9e83048c7a0527382c22202365c26f0d961752938c30f02be467c74e526f8a3245aa936c16d0d271a0c3494127809641240938ffaa0a314348284893844e224c896411f8312047a935c30f233d49a612f909a817302e40dd44c382fa130a85fc427217d14061cd81dc83b714041cd81daa4cf0a8c0744d998bc63662932c56d1445498e33f8f42a2ff435c8bf5261864e0a1a92fc183098549762848438a4b714442439074a4b30c3c3438966a4af06bc0574fa39f46167a92ad08f0861494e345859ea4a31a2c0b184a0a243108c890524fa11e167a1dec37d077920fe0aa8111055e20fa85ec3971c0d32860aa90bd19424892926c1111b7d492e34f9200a3f7058c8fd52498a0a38c2923c41f248b19e418e5243833a121426a52418a9a0fda91fc155217b0c3c85e523d9c121a2c6f4523b8296394281bc199038e40dc33b52398a920fd291bcf171d2148d6366867ca467061c26052318b9a0fda85dc0b1217548be24287be9c73141471c42bb85f60d4c15d522d83160952915c4351fa73f4c1425229830a024a08fc031023e02e4072522781f60b92865d0cb0fcd48960ce90b28f67062425e41cb8f66072a911c4830f7d48864708ecca43f38fc84d521d89fe3e5a90dc42309fe10c290cc1b504ea19da8f6c8e10b023b347758797040e09f412251d5890647528f2c25f2279478e2c0820723af43c42ce44d183ba134425250c390de430c3be51d582ae127a8e7c275036a02ba8e6c1c50f5546ae1ca830f050e46968cf87a8a3270dfc1dd517387360a2a8adc507073207620d9c053036545662418161094109a620c85b680ab0154134426d84da3eda8abc6530caa015c1fb4d8fa2ae)) (q (ReplayFast.packedGroup 6 0xb542a792e281b700845c38ea316860a9c154802b011a1d4c3aa82250e8e3bd43f480db16e220d400f803b06c601445b9842107f643643a44835854a20d21b1cb1d00761c0206dc00d054a0a8c1b1402181b600845be4363849a0eb41b1835d170619fc3529279171124e6113891c86ef14ec9444295875a0d6a010c03306ee24e414a8b3d007a008404688418ea61d1c380429580660084420825f04ca0a5244ec24d22990a5614a8b25080208b444e429585aa0b2411d800d049a0eb42f98294908300cc0108841011a19145c88b24908300cc2128021001a0a94151824d075a0d6c0a7808b0e9e1d6c4208b32927300dc5ad4377806e2d6c06d8b7d004202343a9874706ee00f4380c4011dd90dde06d8039006600dc0108b19163a2c7c59482af011a1d5c3cb888d040615bc2b48f2281b700cc06d8b3d0b0e004420f847f006e00cc58c800f00722c7c5548b2510120664057825f17210d8e15282a30d5e060c1b140db8072036c5cc42018d4a094a06dcc21001e00dc06d803305aa0b2455482351696089c1bb905304010dde1518253169a0abc5224201806e161c2f582270042080477f8245081e0a147bc87ef25b108063d4878f050a081c2ec85ed0a7608045b4412b854a0a8c97540eb844e2f1a06dc40100ea008404682250fd2003c0068bc70bd6046c21a825f0846495c60d4075801e2aa2006c2d505a60b2416b80db04f201d4006808706ee2edc95b8b3d01d63e7c01c8235174a04ac1138b2281d701d41bb800d256e2cf45db8b370076015c5fa83fd21d203ac5d1463184ae25221bbc0db166e44b411287e90c620ddc89b8b3286ef0ddc006868da27a2faa318d2b700190dde59b912d0eae3bac934400d96fa036c132800d01b609e403a82d505a609dc12b893883bb021c89740759a62161c0ee85ef00ea036c2c8893f064234c45da81dd0daa1a942f78701166e2ec415282a312ca256c4a8899f0cce18c4346912d105e08947cc87e906ee40a44d086c917091c06132895083bb2cdc49f8bb101b609e416982c9054a0a8c1e187010d5e0d7c0a7808f0e9e1d6c0ee8aaf171210941329298955f1c045da8bb1166e036c13c82d305920f0c15282a3127e1abc1af814f011e08943f4902903ba30ac24387e18b0e1426043841e83bb2cdc04782250fd21d543c487571ef22ed46988bb101b614241cd8439086e0a2c0ec81dd07f210941108199021a018c7db808116391c0606d827905a60b241e18bb5176218448678757044a3de43f487010cbe309c284839b23920a2c2bb856f155e16b4573470197de2ec45da90cf044a1fa496084250b0e34c406d861d05a6174c35e86d30e0230a45c48f171f6e015c1fc84e907e51c0611287e90eae1f847bc850907361c048e4857705152fbe5d88b37176a433c11287e92582108421287550f1234c406d8bf717de2dcc284839b02da41047db52c1886e47f42848c2880eb0b4c16b8fb70ba61b240dd407180ea01c400f50cfa25a2cda698cb37225a2ed406d825f0eae3de45eec22905092ed62f580da972317ac7d74b8ba19e0a0a49fc0db04f20034129893e96d700f48e9493f97ae036c5d8827905a60b241dd8395127d2cde0068b5a84031a942d940a580963e7a006c201001a232410087dd001a012c426809704a2036c01d8b37176a2e2c0168b9116d616042108265033602925dac2d505a60b2416b8ba517ea34c45c34b8b81b61f74025884d00762e2c5b98425174f09948e98b9f9d6e426a5c5c0db0fba012c01d8541084247b43b191d316f92cde3ee800d00962134100809704a2036c5ee8b8b176e2e9c5b6802d1cba47b43b1400d8402003459b92c117692cde06d82790402003416482d5046a2e7c59b92c18316324a5cfc0db05ae0b2410092c10256089c64988e9031604445cf4b23822223a2006c20125820b2416a80db04f208d404b82510fba0b4c0068b23176e089c01385e523ce2e9c02b827724522db2960c03705920b5c15182a9030a4b72006c00d1925071e2f291e6801b0b5c164812b01b60b5413c82350402025c3ee803b069a4b0458f802d045202cc491885111d2071c006877b1aa94b0611392e111d14aa601292678bd608bc8f34dd987fa3fda100c20101b6299e13c88aa92ab25544af832b12ed080606d8bb104f20b4c16483bb05aa08045338b29046a089c6ec8b7104ee48a6132891c9bb3009c11387dd00ae2f442f591e694cf1f74426804b17a222b45b8420181b60e5406d827905aa0b24151823714ce248c100895494cf17ac1148a69149216b453348ad84ca22b25eec53b0f4e1f7406d86210c220b54164884d00e6153c3308229146324cc2a9892e91db11946ec431386561d9a0a2c3130ecd036e5e388ed1762051406d484d810a21323eec085006e3e7a06dc0db16f911ee01184010bba451a06dc47b02a6023c06d842503361d3c3ad809f00760b4c16b81b70066212c7cf40db833611ec0a980db1665128601692a888f711ec5ad82d305ae06dc3ee84a0909b00bc68447dd82a203040cd92c511f5034e83d80d30b270fe496044a1984202140cd84250c3a184415382a505460aa4518802f109a2444487801f0076027c3ae875b0fce12845cf92290d724b945ee44a1a06a10942828157090647f43ee8593094128c65188b9f00162c7a518c19b084a) (q (ReplayFast.packedGroup 6 0x1cb2118c8df1a0a0f8c11887db0e9a43f41f1875f1cb9237e1fe8fd90e9e4bfc93a43e387fa1d1c8bc92988463010c1fe842107c611b411885490ebe1fac5168ef1010610cc12f81990bb213d42658e4f11be174294cc3fd0842010c3ec83e3253234147ec92ff88da0ff4210874f044a1d6c3f48ef1010610cc0cc85d909ea132c72788df057d4a663a390fd8842010c1e38e1f006e43f46f488151e523a8c7268da9013a394287ec3fd085a010c1ee805f1fee36a485190fd1c993b6601382271db1497e019840500a201fa92dc16d02ca36aa819c19d20651b6635e86d8a43b1b8c92f50bf878e42fa8f5c1c1243945d62ee917485570da4155479b88021e6a075c17f01d50e7e95b839ea09712348254829a56e20a2895c1b124b5416608392988207040c82c4bab801a2eaa606c0211819437621690dc86230a84188476982ce1da284ec02523d5425620c90948ce719cc20f4edb9cba3b6c97f4f91816605747c84665a13a19943a7912aa61f190c235530d8eb63bca985c0490d92039e2e985cf04be152407353098a2a110a983c42b0eb61ef4004900ea60b02ac0d68e48a06721bc27f8151022240ca981c5131c9d459e1b88757044a116447087e922cd3b0e0008ec29f27012c7c98fde9e471fa479187e6a037009c80d53018a96040297fc6c3044e0fe485a8206a2f3089c8bc4ff9886a43ac7fc52fd804e42dc8bb43a5955202ac1d241c7844e071a97dc61f0a8d4be64698276a5ef173c4698aaca5eb147c8b552f18bd245ca035c06b1d9e4a22976c61f0c1a11aa975c96b10be2ee2974c46525cb00e48d652c5896a3d1a960c00f1e254a6626f8e46a4f30b2c13b494985460bec79241e59ff6012c0f24595929225342ca894683e3048c0bd81f09df305cc77c8bbaa4eb1f544825221a4421d5a0fcc37d071207e2936c9a70db31b647978b1724d91b6636f86e70db22bc258bc6f90dc62c5a936c6df0dae2bb258bc6ef162d497e36b86e115c5495e16b862308f12e2e1328b8b23a5385e0b48e16a48f00f403482f51ff148c602b83f50882479e2e18f12a32f0ea40fd518b96ba101402890cd176d119e0678466a2ff14ec501514d940602642d884c09f0f280c2d984591f0d44de84687a697c309c45f050cf806628441ea8643216314bc2a350898bae17443648602a0ff099493a506d8b1601443e88b852083112c1f94f8d84a22a2a791c7770eb620c23d9c50d0f653b9e20491f696f711945bd4d99881246d2408c18510210ebe1d787269a6317e44314cd19e6e29bc1ed4b658a2e2d92615c48d091e106436485ef231616d42e7869d216130a629d8bb8984f02147a38bf7a11244ba5f7c2510d4a462a5e8d20f0eae1d544708ef519a210549364bcb8a2645aa5dec26519a247346cc4bb796ba342c3e84bb589c648c25d2c5f108852e8e0b08abc971f0c7433d924695e70c3c8cf87c1066d14d610c85350a9d1f1623287c481fb03f45798ae10dce2c1a579c6e50dfa2bca07ec6f90dee1b7c57240fb81f603f40544b8d9a0e057466c45898b123a4c27b8e8097134a0c4c6458989f213f473d444f9d2e39f42818e8e8203162429c40d78202035c2274b85a11a2d725b8c48720fd2da6789838901512d8626c841e969b1a8c8c54b4982f23fba59bc16101151406283850088a7114c08180be84ff24c4491827f12391e963d28248965300ac7914b1f9dfe1d9a09ec225011a001409e4ae78332326a557c02112ff17740158eb5081e451a4bdc777028d2596187802d016610448368ac48d87089c361495b80623b9a361c03d0d8524e6357925e908308b41148b24906b05fc8e242a78b0e44ba14ac23700f103ae15282a304960a52010c0211841036e86c917e8043036c0108b33007a10041168f6f106a03aa11ac03d054d06061168f6e81d72ccc01e82d5059208d40758181054f21047ec418185aa026c16982771696099449c40eb9666009c01e800d00e61c0411687450eee1e440758099030205e40bf8bcb171a2ef4059814a81d709441018bbd1e52465a039c03d07421c02010c0db084a008407583f900e60a9c01591470bd62f1a153c2d5059208dc00682a70bd608a420286110592198431082d50a9e24c449789330aa624b42d6809716b501ce7518b5b0c220b2407586610c420b54202854f07f2036c212802b00e6451c4a889990aba24ca4a8c5590ae624ba039c02b07f201cc95a886712b621aa075c0db0042188430882d50592284429d80eb106a00ac4a888611a12153c4bd866112fe256e2ac8f2292a310b48be80511f1a01f2075ca11001a0b54164823701d60a9c11485eb16b63c0449fc5ad12610a9e5a588cb1e52256a075c02b011a1d5c3cb8bc70056284429d8229040d036e06d8b7d00420a9c1548087256e007c01d8c21127e2ccc20080eb1edd24fe95b82a70552021c00f805700760034151895116322d445a583fd004e089c1e3842100d21d143a187470faa1fac1f1846d127e2d248ca8b611122479c2198b630bda13d40d784f10d922da24a8c2c905aa08d400682a511963ca44ad8965044e2544490830f17a125461e383fd12a125969768b1e92b72ef40958b8c92a3009c152892100d21d141878b8f127f02cc397436388d6280a06dc02101b60d8c61048359d462d6a1b1c2a70552021c00f80570c42) (ReplayFast.packedGroup 6 0x2cac59d83c721960e0a5f8c0231eb610045f88423228d3d3e4138e19181a17645aa8f2f8b023ad270cc5910be600845e048278bb238642c885f100422d5495b8b3d00463cbc02b882717cd3cbe2c8802116aa3a968298f0a925f24cc49785531259386695b82c905aa09e411e822904ae246a6f2c621176d2e0e7f78fd108124b125b9c84d16e610844268b73078e1ec45c18f2906c614ec24190ac86c718443118362813b0f1c214809c967b008459785f1167934be0bf8c92977b16b404b4b9f880648c250cc02721f9228621288a10869259e649809702fe09524aec95d0646259a50bc265173e39724f3c26516ed050e76e81432149277e2a28f2e92a32544499457793be26722b8c57113de28642ba8a2a8ae315dc4f3857113d915de2bb8573142d284e6f28a131bc516862d090b0971b0b6411b4b118dae24da4a7c6d7129d20be326882f19c205446784ac98cea3b8a30bc61708d5250e2c08bbc905f055c0ae8cd48c531c7c301437386fe0df450a43439286253449e89450c520d0c4a7882f09920dca36dc4251ff118a637686db15910d0e4a6893d129618a41a14b0f891202fa586c42b1c3101561708054951b08b461a4a89951205840ae8ce4951334bc0ac8dd49443337c0ae8d24930327ac4c08a2493d728844f4855313d528862b0856d1441285602580ae86e73e641b949dd942a27724c5c8fd131615dc2b78a24942713ec27b8dde9317262c5094a29a3d63822513c1631c3d16261bf81ba889f16242274a1f80b649024edc9db02b23d3a4edc9db1719158e2178e4a81ef133c07b455f8c9e1944390455b8ac629d42ad855f0aee2a2250eca1d143e27ac2ac89ec943f15cc5134a1d93de28ac2ae8a2894370dfc0db4a15942a157c2bb89ea942b279c2b08a1493bf15844cb495192a224c24ccc55d1331158e53a855b1622158c54649dd943227bc2b18a2893b7276c0ad816319c1276e0b88f4e9317279c2b68a18930328a42ab89ee8fdb26047528b0f13162c32266c7ed099a286c2678a1e899b13342658a1c8fdb27744ed84c913bd08c66b28e4104623232109c3e92041083e109820e8b271dec75d87ed0fee44842c9849e85e70bcc1035313880646b425a843e8b971064279c5cb09e5415e3419056a467163c20f4fdd8bb217742f38e511ca63ba42c386c9091a123c85785cf07b616cc2a58fdca29b121c0428187155611948a684bd2466143c3368712a20f067c883531188522414985846d0832369a97fc587015609c497187cd1f6e174c75685b281cf012421480e6a52f196c4b586350b65421e887816d210d4a2621288a122d1083e107801ea5032f2c71b523d8be210f27c5c40319313a7e41580a900a611f274dc027252e1eaa668c02700c925de114822d190904166688977020a1a2c3428f29006a409c9668903247a17e474d88031d1d3a6e8218e9290070c3c91f874d8ff61d9a082c035204e240c04a814f12ee334479492cd1e0248f43a68803020a3a426c5ceb70485041618780850d0e120c74d81490efa1de477587d9048609242fc825f0afe11041fc81051b163e2c447410588863edc20f8f13020a136c0dd85ab1d3d3a6e0cc819b11c6362a401ce9b100606640cd92810d0e362c7db882b051a39e48218e749b17362c4d18d8ca50339cc4158d869d37120c6988e7290070c3c04281490efa3bac121824904be15fc4018e9b083e17e42e984d90885200e34385f91d2a410c74c474d99a200d4813890312ee3ca4966923d247e1ddc401877d1dd612140ce830f0e9a3a4474c84fb2502092435e840f09a94a0630082430492097c2bf85d2a47b48f47064cd199a200d481392cd12ee240c94088630c021d347295281a04e3944720874d0b02394c30090431c9e42fc3c78a831e6b0d2c6464cd1806a409c96685411ca12eb62348a029617182c79a4ad58a6207fa543cad506462b8a542c61f0c321242541c0272511268e30090428e3b1c74292499b83fe187c30c85372501262e2ae8a86930326044c58a850aa62a224c5c56d0ac22c2a4c0c5730ab21594541497792ee240c9668035204e02143368cd091bb02e400f43ef91ba007c1f7810908f925de4c589a3130225dc4cf8bad126a15942ac8995133614b410a84030a9d2eb64bb899f131615cc4d149779316268c966808512ee2e3c4b349819316268c4c08440931700d4813898b126a3c5479c8a029317262c4ca85690bf2267a4c5c637175a4bac4cd86010aba267a4bbc0351e020a4c4bb8601259a260421d898b0df64a661878e52930300d47808291126a15dc4c04497830a125a93ac1a323313b6e0138edaa2f31e9440d50fd840e3ef68788ecc9e5f42bc7de465d884a3c8c32e4eb9845a220258bc5d30b9e08742a745a5883e18f433685a50d652b6e01c908d07ad2afe2048ec495773e9c55bceb923352a761578e52953305cc4e04a57a296106415f4a418a1a10f204ec049013928fe13a80ae892f094424b4a3d97ca1fec1214335966e05848d1433386662ac419a8a9886670ccc1978a9c91bf0a8c17d82e4914f06746f4474d8e9a39443418e4c8e9b1a1456d436986d60da452b427d916a229413e88a68e5b1cb455b8a3f099e2afa396c72d147a1324520472d8996133455d46d981fa1b647978b1715dd1a3e34790ff201d0f8e1e3804307fa)))) (q (q (ReplayFast.packedGroup 6 0x394208dc401099e10942108d651c82051c70f913d04be046a0a3c4cf084239042128d650846393c2068e4d011243541388de90cee443c0b6850503321d3c3aa875903263aec3c48f73028e3f040eb8459016236a40868faa899f39340118089222637a45a884f50a06394c5aa8e1f17461d3c2678ebb1b5206546aa81990f352d562f591468f370ee40fb44cf8ea61d1c3a7875b16aa393c8898de900462f645ea80c1099e35940d7882b0f352d460118b5108651e6e72081610f352d56011889116a31fa41128b36969736a409692de968713944154b3d9c96066477890ff07052cee57b919a965704d45014b25845e10048f44b1da336068c24280b312f725ec3ae4acf88b2296a557c48d083d29d65b481ba94d7016c2a683f494bb17c42e94a5ba12610c252cc63f102f1134235449d890234b434184f9093a205a521c581187d28c62ee8770932b12d425784b92109263e2c385f32271258e0158f63200120f6231883c92b32d642968bb6921b06ec1c685d511f320ec2e948f58a26136c406841f107714cc2a747f58bfe3b94138913d25fd1dbe021885b00d118ee2818cfe899f1094923445b8bb210e2223c4db10550e062f7906e86f30e0455642ff8712489a107c4470196116a09cc033041e3ed208bc1d306de1ba408b86c11f321dba07bc4cf06f203dc09c87f510750b0631d82ff05810426084918890cf11648bf47f9812e48b4649473b83164712346c17b06bd18861dc8b648c3b04440598f8080bb2f1c02e86118c222fec30880eb155e1cec8be4611814a0d2211dc6c90ff104ae33f902a80bb2f1c30e80a50c42184416a82c90cc21a34431854f00ba0fe411d855a80bb0b5416b80a510c60174310854f0c220b24330812b1f3e21a4433855910d5060601e81808d1b03ac5fd80210c471774797461d978e0294310861d05aa0b4c164862304e21a3486a913d0a9e1754369823b17c11a3647a82710d1923d613880a50c420b541ee854f0ba215fc2ea800d01d62ccc5fd8c191762110c8878fb709c21d3c4118c1a8c472f1c30882c90cc22ccc052862105aa0b5c8f9854f17d60ffc0958623227e04cc5d8890d25c223e447b855911e9188e5998beb07fe02943118bfa907f00345fd4623881600842ee897c8257188416a854f0c220b2433080a5047629d4205840905aa0b241e8823b12c503ae4ac8b5b0c22188c01b80eb1d46041404a812b0f3e12d4235479f814a110a095c6210c224bca075c61d0c220a94151812b1d4603ac3c98f29181a392c60086b9172a1a2c157830f159d04ae01b8bab025604bc04b8b2f204e02541258c0d029e392c471802703320c3c3b3879f0f4240bc3bd883f17ca2e544818c00825704ac5f383c70fba0b5416b805d16ee454c2148097181a092c7258b7717560b4c16b82a5054606dc0cd9223061e30045218903055e2e52095c0a5131e025c12588631802392c481812b1729263e01b8f010496093c30e84930c221ae405282a510c6392c4208c0c8e7700842c88de482831cec0a187310eba1e7c04f81410ecd25c68d1808c92c70294310861105aa0b24201866112b7153c3f649598042164400686210c222c745ad4947a4d244f236eca6b12e21b7437786f5160d24be201920a904f0a8c154895a8cbf16047d4456184ae0d72148c2a5054629741958a60814b188430882d50592029414885910be617c42f78021167a08f45e0865f045215842a78be720021d143c88a31150515861488827177a0a442f88591004202942f98bc1045217bc16486110cbe0b5411e8b3d0ac2015c78985c3125d15860138bc105aa0b4c5bb89e704ee251a148c0a50c220b541648561181a2cf42fc85f5179e08f432f829117ea18443108547181a2e7c0138bcf045e0b541698277170e09944a3c6c314b215ac52d4561814a209c2b085f9128e003459787dd0076188430885470f4e009c1168541040e0fe47684947859218442b085f70cbe209c310861d01d61acc2a38541054a0a8c4ac8963128e26544c982930656263c4b74b1d8c46151c50187931e5211aa420c68b203d158605282c905aa08f431086110a8e21042b0498f8dde394a2b0c54112590d8e20187a68523188416a83dd0a9e0b24308865f047a0a44114892e852318443108546814b029414885f9178d0a4605288271c320d8c0528e19181a188416a8827109a153c30882c9178217dc32f854705210d8e00686210c22151c1b142918a820a444c743638f623ca41b14291928e264c1488561125d0296052809b04f20b5416982c9046e09dc1149228814b209c2ec86210c222c7405285f1165502960178085014a2dda58ec00d00424adc5b94827904e2df458e85d9164a2d6a58ecb3b163a386460685d916862d544028b1896873cbc6064b3b963a38645ad8b1d00662fec3108611155e0fe42a383d6963b17c458e86210c222cae2a38b58964b09947d74b1d8be2209c2ec8b25163a2d9c59e91b7170d2c762a08b2b16322c74766881310361d6c77f87591d860232595cb2b168648847ec4b2b845e099476691cd05092c962fc85f10bb22caa413c5d9104e2c942fc85f116572f3c7978b4a964b4adc4138e19181a3d3c595880516492cae00685d90c42187416a82d30bee09c486a913d0da6153c2eb857f16562c645a88b63078e432c0414b2b97e2) (q (ReplayFast.packedGroup 6 0x3b1a7e1cb5902623e42763cec71de53b5e0a98ed69f6b342c1eb4fb18bba100478b4fab87621caa3b7c0230edd3d060b68f409f4f0b3c8454f9d99623d8670681111b99396670f81631b411c3e3878e4a971b0c045c68cd88c6b19ac31a8e588e0f0d647b040cd8e0e0332149c71705253e0617d90c48ca3193c3288722911b0b3c16f823c904f00b444643a3904e0e8a0f2c2d71f01049e0f281269f3307948e04323865e0c8a310c5f70c411aee12686ba839b143c0e64f7585d63dd2564c65115913e2e2048f8a83cb079421f47b3890e1eca7cac0ad1c3d3e4620482fe86f31c341bc44e588a21392758c0252185030e75880c280c310a49854001800201827c0c2cf20313d56127918a96e3143c5b847f382de456a3dbc7f30f6d3d3e1be928e85270a4c1e04f41833e3afa79ac42917813c8e18792a49e1f191c1614ee58ca60b7417086511f612f3e2828bce821b088408680789da3089c1f1465982fe025217bc0870233123c91940f381e60bdc08c86589d8747ac96a4eb780661234508930f07a9281e66e815d1a390c8e1918331140d0cce19988fe8c37183c30d4e198a223d0252ec58714b933862fd8ff497ab108c8324a9198a22aa464247cf8bce38da3daca9117aa05ac0b7816719c11b065ec87cd0b9d18161178f7a873b23d41eb42e98dce0ba41ce87cf0f961ed47cc82b30c0a1b02299c54f0a66379636885d29b1f03a4072837a9a0f0a3c040430780a2087c2a74211860e0842674c4b91bdd30063168c009523363c5ea8cd502ea33c2338c6710d71192e16582cd05920b441678f0e8c93192c3248a9097ab33a492d8bd51a0d33a66c78ce89b4f38d46c1812f19613426202854e99ff0dfc1be8fb68d5b041c3564131a5da342a07cc4b914dd01c618380f900e204c20f4c1e920b53366180828f077530fe8c6808e9803072c1594bfb9c4a05746cd4bf5807a10949024bf1845e4662510d18314412fae81c80ae86f313641bc4bdb9f2a464a5ecc5cf043a174a5eac16902de336229ac535003d201e40384d4979f109479184369783099483f85810002091475b91d2976f09947c84bab833e43424f8c32b13e10bfe01983d48423084417f4af9884a2be2580caff16021bbc56f4b87a28a44b25b9c7d108ba118c5ae8051080a00cc20d848b16963424866862496cf25ac42f83da96c70ec45b24b5184ca3c325a5c6550ca60fc2467c8cf1fd52cf684685b2961310044bf4b078b023eb2572cb0716121bbc5724af58be644ca50dc0cf2105275e1ae8aa31c3d039694d80e491eb42bc77448d1890e143c84048af882a165a450c4810d063fca443c5e5114121de20092d68f370b64165823c8f13275c18b89f289cb13948d7436b86d6221a276c5870be24a5a0e6c4870399131e3418fa320ad08c601680b30281051e01680b305e5032627b8481019102b626380ad1c96046c64682311a0a454c7288541028e02140978d65084a462c8678e410b020f1c2cc881325a61ef2263c0ad1c96046c64682311a0a454c7288541028e04bc6b2842507f2462c720858123760f1c59e859909ea204c3ea87bd120a11fc263846d09da393a118c0ad1c96046c646812f011208c2056cf35015a34147518d311ca242e472040ad8bf211041a58c8d00460fe42018e4100861e247288581015a35942148fd90e9e1d4c3ea874707ca01a42ae855721b502b63c48e510bf20d2c64684031c82160402183f90046021c13880ab08863edc47a8e4f084e3f641128757015a1d143eb88e100d241dc1f24789880639041fc834b191a008c2fc87f50b0e3594116876e8d874b443a4466584ca3f0a118cd051aca08c472085938056012421290d700560fec21a90d9011908c608d8c8d080a00cc0288d0517ae08c46f4812900fa394411091248463046c646840523de152c02883f31a0a35945ed8bd7038208c47268f6914221f446d4864308b2112c0148f5502ca37e4067874f0ea6107c75d902f031a3e9c43688d11c9e21dc08384e914364164729865b11b108c608d8c8d080a01441f9846d1a0a1094249816d0cca393c457811b191a101402883f308ea07040198d0517b62f5c2ec85e70bba394c72886c920da174c7ee819325163e7446841478bd6177470f91531ca1046e0a38e4d046237a42828401004e08b408d8d65233a43ac8bb411b900a394408d8d05006e164c8138e1e8b2708b42c98401028e39341188de90a0a17ac8e487e90fde1fac3bb8f790e8e3bb40378007206e46fa2c9c401028e39341188de90a0a390421084330fd6133e3a390008463046c68282311c3e3a8c4028e508463051c726811b1a0a324c2418f291b5200940a785eb24ce2c947208d6521ce20ac727819909ee164c6aa41478236341404b8bd717b6046c68281471ca2009c1188de9080202141278e1f0d8635943f082a709161224727908d20662aac6d441478bba051c1bbc7e9038a15047664147828e17741188de90802046c682808517b62f5c90d92850872393c72984f5090e369c8428471249508c608d87931a09051e08d8d05006e017c1188fe11bd239041fe842d08163da45a5411b8236008c7ec87570f2e051c2ec85e70bba394c72886a30b0e0ddc2d941479fb208943f4875711c2100408d8bdb17ae4b6421c8af5084613d46b28e4f010e121c153908524c6) (ReplayFast.packedGroup 6 0x44d46bf4db38e8a1e44541457d9ef21fbc8b642b38a0a0aca102cdb3040a0bb640882551e110816210842d07ba1f8c29d82051e5218bc88f90f685671774252420587ba3ca4317916d0fde1ce47bc87e90f2203040e5c5eb0452470c102857d051618b417682b30736072a6d9d135084210b41ee8591092e00848c68f290c5e141487b87e90fe240d43c8878d233a387c6ae90ff02de161c7f890490fc237ac05585ef033209d48bd847f1f0e076457e853b066236ca8ced135231a17ac21083dd1e5218bc87b87ef1ef2141424b8229238604346b2518d87ba3ca4317842121ee1fa481a8505085a0f748ea914588b22faa876c043004e1c0411690eca26b44d41bbc5dd06ee0e0a89ad145226a10b41ee8f290c5e46347f787e3196e14ec8c9c22d25f946360a78185231339448c1c19b1de61d743bb8edd1e4545fe92491baa2fb17742f58e3aa28b00d48139135228a0f745a4862f22fa108421a930d0fcd45f62f58e30a28b44d421683dd047225dc3f1853b012e16b48a2915b8bd624c28a2d2fd190944d61ee8f29223544962ee90e0a23f1fa43f581c50e8e400464485dd1d99446e32e862ea1c708b4871410d9fde053c0864dd989ee3602247c48f083d22be0218025022222bc6ec51178bee447a87fc52b078242c44b650f5825e332a086c7f10f1a1fbc7bc810c986f04bc6bf48af986e21b2252c8af10ce1292457c68b115e3ffa7e7c2e305ba06dc7e750f18222337a76fc1111a7d166e042859a9cbb3b7c72e50df8eee3b7495250db8b0e3c1a86bc1b9122937f61878dfca1a309e43fc50b587f242d2865c12f0ff1071e01381c6a18713fc65050b1860a38dc1cc8e1ea1370dcc66c49b19362406a826c1992099424e12f9048a11f429c3fb4dfb9bf647f2086c02f009641247f8825f03320a1408681d69dbf099476f508b84e240da7ffc68b1ffd420e22c91d497c7280c5d68be2a03f093c80f5081800e052a182c395060941fe017804b22aa41224d8d0eb136141de352858715aa16ca7f3d01d0fe53b8e8bd8ee3083d37ae3f08fef08fe445a441c2af110518be3178df48fcb17cc7f3462f9bd61f94097862f19de164c6a7506d8b02378a7f3c24d0d3244ca06dc02b07f6108406d808c9bd737847f38dea980f066412f8c06a0cb19b4248505989b6139c394502b8fd207147664fe78bd61b0a71fc581213638fc6f1494187ae25042d6897c9d5f0e34709c4e70ce537ee8478a429bef094c2da4deb8c5e33ba6f3c8990ecd378e2ee8eae9bbb1e5c95684a08f3316043cc4d9184be1e02638c2190a9d18be3178c711bea00dc81391511c1a02b46c5c30f0ece3bac3f7838295ef2bdc78d4c9584ca3252317c7e5005e18bc212809718e2409c1258d8b1bee37ec9598de69b171f94638862f1b2238246ee84250bba0fec6c54ddd98e240ac04b40f18706150407887e89b2f43c42504c719b2e31c46ee4db3844208126cbc62f115a37826c8c02f204e38326c5d0df148534ce0248421240932561878d8b1fcd18be3178d4e98e318bc6388df498ef20cc3f34c71915a353a51ec5871479316634385032122467251ec5ef00c11fee6998be48c5f18bc3fd812f18e22aa41e3800f0076409c63d8a3d18ee240c8a88c5918de0c3c059802d028928f631787fb025e2aa4007902718f631c497792c918dd1fee3f287fb052a1fe23fdc7e52092097c7f88199006e28f440888cb0ff6365c6f147fb8906383464a8d911aaa1fec84d4c95878e108464a4d979c26365c016822921e928f604b82550fca324c0a78ff10332412412f87e108fe36cc6f4830f147936ce6f5830f1b65415e3f08489091642348604295a142012c0178ff10156021415381bb059e03ec14a4db39b66090a81cc67b06391f0e2a090ac84f70c3c3f487e70f221f0c8cf820304f60cda3f2c62f18e91e668eb84a08d031e643f2462f9bea43bc31740838bc21a143408082a06f194c93e502b849602b280fd1e115512a2e1258a8a8c5f18bc6fa8f5b19dd2c760ad8b1ca033132c35f462f8c5e3a8c7064f678816309a5f5c40b1e8d200682e8bea8e6b121c88d462f8c5e3782333c397051518be2cc8df48b373da40c38f66858b1604162909a8b33009c933453d8eee052a224c14b02350dd670d808704e24b8c47a87cd05be0b3416c8fea862743ac44842098d16166c6ab925481e316040e287911dba16741898208813f00f4212802723d21b6c21a9135044608ac3f487e7038a3b743ad809f01e20dd439a85810ece166c2cc86670c5e14f440083c90e5e11248524c1d83323552363c60f092112fe2f5863b072e3f5210ac2150f990ed627a86c70d46150c2c880210bfa157c2a280cf097e053c25d9103011e1d5c3cb845d211a44e4232853b015a30741da83b90cc21caa1dac3b50d8a1c9a60ec4a11b291b1e27a85fd0d46157c2c8802109fe307423786430a86117495f8625076a1b1c3308720983b14ec35185fd183a150c2a280cf097611948818dcb2272209c7274ff98bce4972686cd0d14213f060d1842b02c23afa7c1c11b1919282e3218a0a9db3120c7e043d988b20f6210fc04908523e0c001900c8433086410f801e8ce72ab433986d287fb0ff476c4ff3880247222b6c9910ada26727f5c1bb17d515be2ab856f111d3f762fa916b0b9e1c242ad4ec782a6))) (q (ReplayFast.packedGroup 6 0xa9c82b8b2720662f32115c0b3016e00dc0418f8d1c3e0554042907b15ee08aa130c42d07ba430429d8b39188d08ee04183dd0f2618ba118c0b7224908ae1538c868283062c7f740b78282017c1ee80b70c5e10b4860853b255237aa0a1c93f012d05061ee80b70c5e09e404181430ff20f7405b862f040a020c11581c7006e3e3404282a70bd60504727422b9a7e003413c8295085a0f7459090568397161c7dd87e0838f13fc0e3886e828308a411540b78f26020e102842107ba072c041862f016e4b1c0a0823122fe38ea118c205223d05061bb814107ba020c2f580b70c5e072c2be81430bd6361c114822b1ace2fbc6c48ff907363f52115c02d23860abc18787690f55050e779875b0fce45b20a0c0b70106072c102911f1ba503c63f38ff8816f08140e58083016e03c405992c7190a25dc01283e281e34b1c6d040b7816e17ac21683dd0b3102de1ee808304f2072c4bb862f085a02dc078802d01663b4465b8bef19723fe43f48791212503c61028c651ba640043a38bef0fd63fe46ea40b787ba020c13c81cb12ee00343178205085a064404c82550f5a4302041c22b005a02dc0418c9302fe072c21083c70166050c718812f01e2359c024814081e300b4078422b816e324c0bf81cb040a362c6d541c7a31e472205bc0b7005a020c649817f03960f1c05981c722a604bc7288d8704470c3c0248260838f072c7188143816e324c0bf81cb1c9a00b4649814f055e09ec8b640b7839642da041c037016e071c13c91db0286020a0a2c1190475050e0e58263008600b421083c70166050c118814507c61cdc3a282a1061e08ac1118eeb00ce2f7c08782c484c700b41e38c8f01660c3c0a2803b00922a42041c1c7006e476c05b81cb040a10841e38c651b56010c01385810f7e050c041847f090a1f5c6ea8dd10d7e145c88841c7816e072c0e38cad1a5e098a0e3c2051b42071c63240b7806e072c10283c7016e476c8138e51196e374c0218025056302cc18782618e621cdc20a91dc816f072c05b8e91006e072c10283c70126098415880370126098e012804301660f1c76882628563323c62882af005a0c3c3f081ad08fe3ccc398895300760b0c882860f0c161242130c03701260984012804901660f1c76d82638e6e387c775830f25461cc2130cc850706323a05bc037040a2e745d08da118ca374c0498dab061e009c11383fd1da21d143a180b5016e1e4476e919f040609241318261055a0ac42c285830c0d0e0e01683c70092397420a8730839708140e592c70a7a072c01b91db08420f1c6ee8c89025e324c0a7803723b608140428421078e394418783831ca2120c6a28c7718b2375c6ed85171cb304641dc85f70475322672c803723b609e42108c889cb3324c0a7803723b6081421083c71ca20c3c72c838381662b141c1877d0ef21fa43cb902f086a035615784a10ad2035272cc42121da31a26eed223015932269598f948a7b3a8c0e5438389061ddc852923a839743840e5853d070610841ee8e5912ce18ba1c1c02d0166120c21083c722fa0e0c644453d8842072c87083dd0a7a39646ee862e9cb343dc32e87e90eee35540cc8ff11ab9377601680370166120c1e380931c3e1cc40a5830f00921df46ae9079209114f61ee8ddd0a7a18ba6eecbc7010a10841e3850521ee1fa43f590350eee39143a391d510de15fc8008459190e2c9c72c453d806e02cc21080931c3e377421a853d0fd1377601b80931c3e0abc01680b3029637743be517d845a0f8a89ac5050c5d438687081caa23706447f750e1a2da1fa43bb83c70842391456287ef1ef217ac1148240a1274b2c1034e59940642bc20f424184820a126d2c0430e61368e0168730812705fc0494383a14a1fa41c14599a59643820e5c20508420f742cc862f0a0a368c0e58fef1e12064412891bb1b49072e1ee8421039618ba6d1c42121ee1fac3a382051b46400462d4da38842072e87b87e9206a14148ea8459140614ec21090f70fde1ce47bc87e90f22072a2cccda3040a367c2cc916d0fde3de42f582051a7e2f768498bdc8b3308142cc8c5b1a6e4004697874323f6387a2ccc20522da1f9c3f587471cb234bc2cc91fb18b939661fe8c429b470f7488d809b040a22b46498d2f029e387c63b8da325de396263bcc77112144961028d9ea23f00bc465902d83220252398c15b01660c3c398902c95ef012457b50ff89ee38ca85bc2051b91396624182051b4a34dc41a8e1f1cb2316451e8e36840b240c1024f8782aa460a6f5c3fd0e8a1d2c3c88f790e72072a6d9c19b061e05549524c37854e38ca159d1fb0e8508161fd9135040a0acc61b9135040a0acc01a842d07ba1f8c29d9027224a3e1a159c42107ba36cc8a9812f259a3ca4317850521ee1fa415991bb1ca10ace0e290350566360a6d9c3dd1e5218bc9668db3015a108487b91fb0fcd36ce96692e708420f74794862f21ee1fac3a387e9038a40d46d982b3015936ce8008c54840b37ac6d982051c6217ac2bec2290afa424c1424db3840a36cc8be842d07ba1f8c29d90e11f0f2ce465b4db3885a0f743f1853b040a25dc794800d0c5e125c3d68c851673010c6d987008f5b14ec04287ad1672323c0218701004e42da59cc5eb23851eb63d68f790e8e1fbc8e484ff1672010c3804b39967223d465a4deb840a) (q (ReplayFast.packedGroup 6 0xf961ee80970b0e020c72585450b621b04161838707ca24d2525c22d04523202502ca030b6618fc456c66d0d69210e3f0839f07ba025c2d690c087cb247c1958920828f161c0438083078e0f741288bef07ca45ec2da91330a761b04467866d0da623d43ee8b9500ba00ec114814687cb17641288f0907ba08e46978bef07ca08b41ff840b14950f9604183dd115a31846558c73045200b41cd828b1086424a1cfc087009641247f8802f1fde09cc0c88fe303520d564cd801f08aa02fa063c9c115223b8412985870be22a442d986a50d5645ec1cf87e104720f7406393090156196c52b87ec818f17c42c3917b073e2a442d986ab0d4a3b841aa8359140a0d3c11c83dd14d2031c52e85cf04be15245908043004a0ffc4b48f030e8a1d0c76e87d51d820f92590cc3d02d230ca502c239140a25a44f489ed0aca196c4f74a05986a281462040c7810e161c2f8917b073e1f8406382d90da2295c46940c78d4a1aac2c38fe5155e04b423580c719fa33bc1cd8d2a94d3335c1148cd519ca17a41cd8a689523161c2f8917b073e1f841ee86c1119e2b3c5484635a26627ec4f086350ae627f2567cce126122ab2548c239105e063c61d896911f922fe12988be940b17a45024a57950a153a51ecfe3092127060418d1a92fb020c1ee80ea92f700d47804969844e2a321bacea3199503ae0758097025e09c414b8d210bf202ac7df4297a5c60a5c3298374927f4bb450148bf917e3fea467c2d90f9a234a45fc5f11dc2161c5d286c11d5a44ca456cc811e1233ea14cc5f11dc2161c5d286c122662d847f2421183ee07ec1088298904317ac64242638832098a3dfc5e5187d1da60bb8e1e8e9305644e0468f890e1cd428786a70caa4212344c5870bde173a2ccc6cd104114fe344853f0b2d162e2f790da891f452c3a1883684f717bc13d43778e8e20da078c48324a1036e2c5848e8107166407890010e860ddc1fd84210e8e1fac013822d01b6020c8f484330bb213d452b8d268b3303c4800874306ee10841fd87470fd61664219437786ee03c480083fb08421d0c3ea91b90a9243bc06d80831a524b8c665437781e2009c06d808324ce33f2078c0db010630ec078837701b60fec041868f0b0e1efc3a485f31a4e28f469582bf0ed11efe1bb85870d1e03c41fd88910fce1d6c3ea8a2d111e097c2a491290e931a3c06d8083115a33f2347c0f106ee036c1fd808308420f7434790f50b2200845af8ccb1a4e33f404387e11fc617ac47a847f0c5e28242828157159d1a3e87a88910fce1f7c3f78f79090213dc262858709261644010842d16be332c67e804b0bd608a434785ef1a56148436191730c5d1b0e0438fdf059624ac339830906022e22347c28504be413405740f181b6020c0788c3a84f71a8c86d851d0f7d03c61bb86c30e920f7413d862f0bb201241fd868f01e109ee06d80831a4a020c06d87490bce17641bb8591004209ec5af8d2b115f1a8c86d83b90a3a15142a1872b12d2033c1e280810faf0f3425d427b8bd6036c13d47498d861d241bb40f18b0e036c1fd80831a4e28f469582bf01e11d263a480db010634942f9886901b6020c1538d270be60fec4be804901b6020c3eb84390fce1d6c78d47d796be164401084f509fa34ac35190db0f7f15142a183cd23651d2604180db19fa08a469946c381b6020c87a80db01061b0c2f58cfc8d87036c04187490fde3de46658bdd19f90dde06d808306ee34a22c9c30f117d036e7ad85930f7e1b0c1fd897f08421cdc6d3802b0b0e451c04685e70e9e1f5c75d86bb015a420406d47bf8b260f7421083fb00561b0c3ba862f0e6e00ac6418d5d1fc643fc6b046c38d861efc2c985838b0635fa3dfc6c308420fec39b8e308d871efc1fd84210d86164c457480f8be6203a457c5f30056451c6b085e70fae203e1da90da8faf36140978cb28d871efc21083fb0e6e00ac1ee86c30c5e06f41538d6109fe38ca361c3fb12fe008421087370d8617642f38e370d46436c28e85450a86157c06784bb0e43117484686c50e421c9c1db86608f7f164c21083fb0e6e25fc6d344678a8a150c23347ad8d9e17523b4c7e70c751cde0158b548d7f233c260460792f63bc22ccc75b0faa406477843a382fa0e8c70c45858a06178457c4583825e32b217ac75b05e915f60ac8ebc8a7b161c6fb43fda2ba3fa21f1c69d0b650f66024875b0faa0284778825f03321744601880e870705dc94943818b0e0e02162c02b0bda140c57c42a199e641ba13dc08319f9098e024875b0faa02846038ef0847714ec1ec42319e2244b2041c3fb010508ae24084f721224742102c111004a441a041c377010502de2438fcb17ed020e05b8083047608ac118820500be00bc5458e511f0e369a130c7771dba36ca102c083047608c4102826102a208ac21683c707ba098c8a288ae84c702cc62a8aa911c6454401d8199005a37f4728426182a202cc779907b15ee1d7c3ad8cbb0fb21f9c4828ff908da1cd465f4205846208ac11d8083040a0984634802f025e3fbc5458d45029e4622130c20504c235148a890011ca2238c3a28155061e066486f42619de6133c3af42319d4608ae05b8e35006e08ec0e080b7010602147c68e1f02aa08c41158261052a3572130c0b315ee30da115c231016e020c11d802107ba08ac1308085085a) (ReplayFast.packedGroup 6 0x1d3c3ad8a2d04be227472587d50eae1e5c01480748adf00c414b8049078e193475e8083043e364a14bc0830e123a8c68d416382c60c3c0d187fa80eb0abc250856f040500c62c880310e7a01d40418963189901d638485f30b2200c404182971c9605dc062805d0b0e0f743f0847f011e1d5477a82150b6619fc251845900ea0f6a10ac5f304e2431c2c3917b0fc24b8c04388f5119e08543e68aad05be0b345f08fea8e7b1c24041812f1ae91cae2c38df10b6a16e42f788ac852f031402e808307ba1c2412682971ae90dd62d683748e13020c0628e2a8d87020c71540eb8bde24c2062c6c3018a03ac79482290106125c72580490852020c3b68b8a81d70314363802d01d51b1e0418dbe8d87031411889c08ccf44541ed420b8f22082a062c0831aea03142c8803101061b0c1ee80830b2200c406287e1010e022413c858706ea28242da85b3089a094c352866d147a1b1c7438e010c2717a43334375a56e012c01987e1010e150c3098eef06e91b1e6ff920f0eae3de411492f11d011b0e3618f4919491b0e3f0847f0b0e0f7404182791e9244b43ab87970056292c11c8089040e14ec3f185b50b663184129867f06b20d3c35281731df227b44f286fd1955184e2c387e1256e45ec3608675215e1242062c0c507f217bc05285d90b2200c404183dd22de00cc6ba8bff1d023e4c36340c5810635d42c880310106031401985ef0bb23a044a08587010e107c02580330bde02943848fe3089e148454280ab128a115468485ad0c2626144c185570d851c262ec86c79bfe199e015839b04522b1a062c3dd01061f8423f8279149617bc2ec83c70cce16b43f180c501063d246558c61005644b47d78173158e1d5412f8ef50d8e11648b086f509451b1e96083da8ccf09e40418a4b0c6b08e448d40c5994a3704015900100861d1439782250f22031455e44d9a1523c6222ac49113360dd622a801e86370afc3a1900118750c1636686c50a4902ee05d849084e72a1420f40eb8452012421491d304ca1d743af87910fb2081c90185672541031e97c85d0806300c46c1803106ea031c042858700620f7414c85f1083e03ac69793091fea281436088cf155903ae6bf8d5d05320c1424b8d4f07ba09cc6b280eb1b0109ce2c3808504e6107a182c299157e08e401b8587010a107c1ee8f6508fe0f1c1828251032218d418d8d37188e136470f4635878e31446a084d91acd15de01387308637161c042841f157e11fc1e38229063634d46a48c4509b300b46d2431b8636055c0968edf13550cde8d385b28637310c624802d02d20abc1ca82030f2a40f41878336860b161c2f8917b010a3b8404c91330d8223d44678fe503210ace33686c70d6909ce5d285f10b0e401426c84ed060a0f04360827312e50a660418d74818f332c018c0830062031c14c8d29020a3a149668e51020a020c0978ca90566400214cc1471a5109ce4ba856512dd051e40880351751031e01880c704e2051c2fc8f131f6e003c6948f01012a110c12581e30321051e09780831a4237146548025012e092c72882af045a1cf480040c78062031c694814704e634bc11c8cb11b9a08b4096910b11d109ce04b8e5104e641540d686b71e663a4414c8e3506360094159883687cb17a4333431ba4b232fa14cd2591bb509ce706812d1ca2373471a83951962044411788ef11d233fc66c4147881241fa063c0831cfd00c60638031025e1fd44be824f0173020c1ee8c39045a400401387450f22081c29d87e28063161c1ee8031092e3ca43f081470be202ac5d280b9047209cc8028a850a9e173c38489510aee15cc4cc42918452387a139cba50be2161c0438a050a4a2d8436040b9806a021c7fd804b2142136c4cd80b91e31051e01884970fc23ca42c3808307ba09cc11c8a4b0fc6051c2f786c10d9219d4248846117d5051e72585870782051c52485ad0b62233c536829107c9051e0a38e4a84e7125c3f08f29006a161c043804b1e1241247f890a11f3e09cc14c85ef22f62bf411b8cd9059e0c2482c81ba85331f8424b8ff106364124043803500963e7c850808307ba4bac14c83e58fc2161c043917b140a1b0447a8aac8533125c79483c10a56392c2e28dff182242c46058e3680630f744e0803100720a6412989c107ba00c401c829904721f842c385f122f60f9435285b30a8a150c36086750c6a210c3958cfc908700e41ea8fdd222a0b543e6472b8cea00e41e688430e5619841e282c91f0a363a421c23907ba1c2405587cd0452254231ac7e106f22e921f2c9c107ba00c411c85f125d60f9431a8a8d125918d611c822912590f962c385f122f6021c1ee86c1119e19cc5ad88f4853308e43f085870be20f7477091331be2150c36088cf159e2d6c5648fe503aa064c31a40318fc2161c2f8917b010e00c47fd804b088622fc0558b691f3e136c57e829919c241dc46e4299810e19cc2e78a851419051e85890bd1bbd03ae27d8ca0818f031c80f83dd0fea04bc0418c3919ba0094800822d0e8a1e4410182af01d6093472540c78b0e0f7406387e1028e17c452b87e10532324c2c385f10d82233c5678190853317c42c3808704a23b844678298828f051c42183e494b33b3c66843e58fc20e7c11c80830b0e292c1f28a57940629642d949e993da27a42b289ee925b24c449685651265)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c6b084f5097616c449d82af015902f605e8307080a01443e88b5d07e629ac2a2844b08d6195c09182c9046e497a397ca6b0d133cec92f8237059e11e232bcb5d0fa2101402883f30a862d2c50588b102690c1e183864b8062397a1bace670bd22d42183c031017a3444711830707f2284419bc53b04521cca183d0030e6d07c63f485eb23a239aa085c4051b622ba45358ed2817b00c430880bd0252397a05ec611006204a473486110be6161c018917b0252070405e810b02460c1c1fc8337049a0eb494a8e1b15ea07c475686c0866f09e46888337081e387432b912c866f09e47ca802b1ac2140c7378d9124e1042e2f98587006609ac00a864b066e09343f2889d1be2042c70d4337832a276c424426b8b0e45ec20f88f5066d02f630885f30b0e00c48bd812904f202f41358374817b18442c386bb017a1484227886484d7344418383f9225a08943f4826a860f048c2f9803314220f54026807b0a86445413783070f590dd66888f95225a1d5c11287970fd236d4250853b14220fe4135c8911cd508ce21184251add02f62f9824d0fca227414e8e1b04d608cc56a80bc86131f8402580a90156021c1ba8bb92492035c06e801f0a6a01e40ff899b046e0c24180861909ce136c3448e3719d242c4572921d15c108760258b69059e03ec11b8cc083f3145c2c385ef20de1b24344821d03f209da363c0ab035a021c7f1804b1ff64adc01981a906aa060c587801f03fe2b5430a8a091c92385441e91968747161c043841f1fc6012c7fd803303520d54587801f15aa282425687b1074511ce2c38c2b083d06ae0918aab08ca05f43e28f81002502f613780330179042e2a1826b04de17cc2c380c522f6006c00a928b211a38540d58473021502f6945908d103202f400f46c38532434a19bc48d066e0f6a2dcc2c30c8e151450445938d0e4244217456f8bde1a945b1442f8a06179c21843a384a616e21bbcb7b08bd0ac66178c49254e310c015809105333b2406a4187890605848af40d5861e4a8c54f40b9805a0ac2018c1870172093c80f9153010a17cc04183c70b0e00c48849139223244bc72580d5189a35e469e802700860e8a06ac0830092035414c875d0ebe1ddc3a390fb06ee0ffc7fb43a3890a1cc21bbd23f1b850a666398e03163a364a05cc1870b0e17cc05c91390061035677881a301063bcc70140b98062020c72581870be6161c14c912f22f6021c06a8377199202e41d18f8719d90dde2c3912f010e061c2f980831c96057c7b483f91aea0afc60b40d58b0e0a6489780870106392c0c385f306ee057c1ec912b1e6603521bbc3c719ba3324111c02d0166088a06ad12f0022021c0418e4b02be00ac04887570e9e1d4c3cb8377205e34f405980d50b250f660c6884886ef10a41ec42998106392c0c38377085e0a642b78d1f19da48fc3bd80b90ec204bc7798cc88adf0f740c3827900ba020c725856f042a35346bc802b230a48fa2b7c08300063b1c7014299830e09e402e83dd053208562f98271218e1f840438587042a162c2d98673095a0e341ed800f015d0dde0c383dd074209e402e808307ba0a641bb8b7908be428a1bbc0831a36020c725815f000639f214cc0831c960ddc0418e4b078e012414c80490106392c1e3815f00063af46e143a18be6021c13892e3015606b486387cd0b16471a001caf71066000c74e4377999235e469e848507410a6668f8cdd090a368a0c3c0310d8615bc04183dd030e2f1c67d8bc31ab60a5482b41878b0e15bc363872f010a44bc0418e7d07ba020c363856f0d861cbc14c87930e761e2411387e109160c747258377030e00d43ca82390e791e5615482a305ae0b2496e473d87ba0c3c4f18155175e415a1bbc3dd01061b1c2b786c30e5e161c042912f0e7a392c3c48043004e1f8423f83c70e62364c91f83770ef11e265988b2f20ad1cf61e38c4d1af2010c01384850e76240c72587311a791cbe04183c71872010c01388370e8a1cbc05c80b319b91b1e361856f010627046ba82958f620a52361c0831c5615bc0418587138202148978e7d01061cec64a8e4a8c9b094442240c3804e030a2b7c56f0c99184e29d858a8adf15bc01886130fc20f747fd81a9015606b4025808700664adc3618b0f003e07fc56a861514123c9470a8995107a413a361d2b71fc6117c3c582d1046d184e309864d8d86020c118c2311ae9184e0418dff0d86020c2b780310c2602243f0848b091211fc0438587107e2ffc3268033211a054c0ce8e4b04a60c3c6f687888c9b20fc5ff8189033a20246df46138fc2122c2448587010e44bc0418c05181242342c586131d15119e1298b4c88bf00cc091817d08be1194555847708cd15be0418e2b01063d2465143a1861e2a7a1cfcb97172a18920ecc1d917710a5e0d8907483b319b488a40c3844e474c1d080c30ebd031608c8ee28187030c03240938736141c0ec4075a23e00bc049839f0fc100c601880831cf500c6062808307ba00c402e8075052e193436385f30ade00ac024808307ba45bc7e08ca70e1308b493946c79902292c8b792728c9b03140188075052e1b0c02e864d07ba17cc01c858722f644b43a782bf07f22844467804c8c9b020c10f8dfe8adf1f8c2a180390b0e45ec36086cd222a102c1ea4075818a00c414b86c30ade020c2f986c71776) (ReplayFast.packedGroup 6 0x8b41848f6e862704a4184c03b15510ae602680311a22087401882351ad509ee01e8f6e843b00c464c41f1807a3d020ead16f09ee108c15c41298e0210041894075809604bc055821d0385013602688290c9601340188129025e0a5403a8f291e1209440ea81f12092097c09785eb045241fc14283f90f523de43f78f17105249ac72141f1905204bc14a8fef1e12094403a8f2903aa00bc18441d5905218ba0e1ca75015104a60948829009904a602681c3025200c40978d11010e00ac0ea912d0eae3de43178031172208a4978825f070239ba0eac2a70c5e16440108bbf1c4a3b5c019839d11ea141459b83f907b61d6422c8f72825300c402681c30c5e344409481d5225a08943f487570f2e3de401585eb04524bc48148e771ce233342c541d5a25a08940f841c3809a00c40258f1304be3fec0cc812f1fc6164401081c303aa2e447128e27177e117c5478d9a83ab00ac0258f1304be164401084931722012c789825f1ff606a40558fe3025e021c2c38bbf0066107c9388fdf08aa0d5470f866d0cf60ad41d4868c83873fec0d4804b1e2602ac0d68fe30b22008409780870b0e2d4c67c8fdf1c2a00cc20f807922aa252418083f90bd6070c689845f0d8e0e8a0e1cd15010e124c890845506aa1f9c336867b23f61a3468141bd80623442094c12f1c4503fe2f590152259013609481d5009a02145b98ee8809b03fc09481d503860134308856281ff09ec07f868903aa070c5bb83d9199103fe0ea827b054e1a2407f898f037a08a442782651ee2215207fc12903aa09ec028804d080a41a42dc83f3059203fc36745b98386392c0ea82a70d1204a4026906907b216e40c6888319b918464c7810a8acf20cc60b4261a33e1e3a0eac12903aa2134130437782ae066c21584fb0cae48920eac1c302520144019840503aa159c02e861113ce4ad48aa885483ab04a43e88051080a0fcc2258b4b14d62d7402681d503261b3c79d83770c2221244ef46cf9b6204a2344c04d038637fa32bc7870f0a1ddc3ad91628387070c2c8802102520986042802f04c210145a5839c84c3161c042841f22a601443e88405089a1cbc1f941c38b2200842b381290cae098434481c30b22008402683d90d9d09862c880210ace1a240e181290cae013413086cf9a922d74834853b104e34d2344cccb0387195c2c880210d9e070c34483d98252013415390690ace054c1ec468983861b3c130c04d0252195c0dc8591004241a42b38b7302a60634774888b10f9070e094865703860a9c3678591004201348348567031a34141878155033609820e1c5910042159c09481c307f247bc2a58b4b0cae1644010804d03721f448348463143616e466f8d0511160abc44a41c3809a04a432b81b90d9e1a2439080510fa210145b9845d07e63ba44b0889b038621e2390cb730e423ba2367c5910042195c3678129009a2d7483485670a7636544138de88e431014834818d11111b3e0268cee8caf164401085670cad1a262c880210acd195e094827b0b2200840268033080a2d2c0ea819310920e722b3c12900a21f445ae84050a860fcc5358b4b14161f946d883779da62ba21bacd6104fb2be42b385750e6509ee09480510fa210141f98f3b1b61098643e8317110904a60188e5f006235ac026812904c209ec3178031045209f4017825117de3e34765852b149e3dc41328a9484fb08a42f58b511a2109ee0188e2284c304a4026803104f635a47258e211be60e54114826504c20a0a13dc0311ad600c4094804d0c5e09ec042842506ea0a9c13e43759c4617ac1148375179e390a1bad1c304c309843d5427b806209ea183c265033e484213ece231cd617ac1148265175504a6026803122a609f44c78e5f0c5e3444015808d1ad604a4734427da2a60134018827d1ad2343c7258df30ac600ac04887570e9e3bac75d8db284fb00c48a9827b809a18bc688802b011a35ac3a78ebb0eae3bac6d98e4082531094864874e809b01343d88129109a195a0fcc4550922114450f41298062397c0fc8031009a1ec45a48d6b22a6388c7f7814f025217ac0428587083e11fc2c88021005e3c041358eb70b5a0fe450184591cd210947e38a5a825300c4094804c83f300c402691531fde021409485870a2e1b240fc841f0242077c81241298f622d248a98e231cd235ac6da8bb71cd502f62f587ce809b02f4026840500a21f447d98b7307e629ac5a5845d1dd204a43448c972256094c13d8277170a0b240528bc7046e09f213dc6970b0e094c89985c10cfa0c5c799882d242904a63088128809b02f40198031009a09ec7108d691a1e2f9c5f4822903560dd213dcbed1a221644010803303560c1c64b827a860f00cc2c8802103562d9c1bb8d110b7200ac04687571ef209ec153851104a622cc45488b7060e1bdc37d8c0f1c4509ee01582331cde023411287e90bce10dc27e8e6a8357162c2f7827b0a3a1a8c2a2872107a9013605e80310c22397c2f98587227206ac2dc80331a220134153851122f621944348857115e2d9c43586f7060f2a746de404d84662fb42f98587227206ac2dc80330be622bc5b38587227206ac0158db5060e11740268a110b660fe434b8ce91ac2451c0ac89090dee39ba026c5f300660f34846804d05b209bc36787cd0ba90c1e015803314120f542a2854307f2)) (q (ReplayFast.packedGroup 6 0x33c846846307a503fe00e80c501aa01344c791f301fe05361fc802b011a1d3c7b482b1254e20ca07fc98f0be60fe42c88021009a06f47278f691ffa0a64633401d818a03542c88021009a03fc0a6821503960a9c24388610f72325c7e7801d0bb22ca4627401d8d5e0a9c00d84870b0e007442283cd0a8a150c26081d5068a48d210ac42304f9072e6438c53084a1cda0a6c0ff0056031406a8591004201342f9898f037a05344c7808d0e9e313c419815f015906f62c3917b03570a9c243801d043a006c24c85450a86075434b9234829b314c21291471ac2179c4078cbc81ff031406a804d010e455c3f091f3054e11fc245848901fe108c2c880210e6e42342c58aab1c6e316c27e874881ff455c2c88021190e2e4412f8677211a0664555880918cd035606a81bd080203fc21180c501aa009c02681cb029a25a40d59275168d06ae21180270b2200840d5821509fa33f44d8803d199505360e580ff018a03542c385f322f6263c13c8423004e1644010822d035608545ea87e90fd61ddc3c88edd0e8e45dc3808b4516823314003803f00821214187814d034a080c12182ad04cd085693a8cd2835713142c585450a86033c7748011035606e4425819d1ed9072e02680c501aa03fc8ab8591004247cc3f0848b091225a4846858b017a33f46958bd50fde3de429340ff880203fc06a80c5009a072c11c8969109e0a9c680871b199d072e0138591004217cc4c7822d0396109401e802722ee1d143a187910eb6028412f821d1c9e080c97e82af0a762aac67141cb999e331400e821d061e14ec12f8261040d046e2f58b2481ff03540628087054e349a06ac40101fe031401880d5084609ec21180271fb235843a984ff09fa1d1c31783a1045a1ccc8bb853b0b1635ca06ac0ff018a013401880d50472046c116884f054e35bc7b58e26823716440108031010e1f84153847f091612245f98e27211a44b45c88f7d0fc61d3c12f803b1b723aec79680ae81ab03fc01380c50b2200840268031131e3f643ab87531dd61d1c08d822d0e6645dc29d8d630fc6035469d411b810e0a9c10a40ff818a03fc08d8401084609ea08dc401018a03fc026811b047208b442782a71f1209ea08dc087018a1644010858722ae03fc08d81cb07f20b168e5920b23421f84244848b058a42347ac42c58b86139433b41cb8846072a13dc22d004e451c39986130179072e3f084890916455c0138587228e17640e582358b661abc29e41cb8b220084846411b8802031407f8087054e08b40268239004e3f643998757044a14ec7bc87970fd2162c10180bd087213d408d8aab1d2e3fe47058e331b9624e40c1828b02b2217c37d89ee823703140268239010e0a9c72787e10916094c18e8a4703960ca44f040ffa3e603fc200822d04f608b42118027228e1ccc2f3853b0b16361207fc591004247cc4c785f3004e03fc10e825f24e2046a10ec01d054e006c2c3917b218e1744366854b0a8a075200ec2a7003a006c2c3917b0b661aa434b930103ab121c312847108ba115a07fc98f1c9e100489687530e8e1d5c3cb8027045a45dc36182072576350a075c7e705ea47a2062c04d018a32b410e8235018a07540758d7f043a03140ea913d04be2e4471840eba3e635fa062c21d009a031407580ff0472313c64182290bd60b1449883818bde32ca13ec737190503fe075821d009a0e8c1c084f701fe00ac13e40ff89ee03fa1c0c02b195e0f64282838087b31094015816109062cdc7ab8e110e9e179c33f875b1d7632cc418862118e90e062818c7519660e042b7825f24e232321d1c0eb018a013462740eb818a0874200822d074609ec116804d04720f642818d5d1b0a17ac07543d988aa35721d1c22d0802087413d821d018a00ac1d183d9166e140c3a787531d761d1c38080071bb236142b7844887b300ac046822d0eaa3bd42f985870e6614ec2d9867f22b10e8e1d185051a9d0e8e6a785f3045a1004015858702da1dd42068e110cfe419c2d943098e1a09fa07fc02b084a3582062c21d03aa0134062830923e603fc6414309818a13dc21183a30439031610e81d5009a03148f9913d04be2e4464140c583aa455c043821d0b2200842c383090a0647cc89e825f172238dc2f78e330d92173c2a588f507c60312189c16109062b72184c401043a075489e825f00563f646b083d90ead087669282b906120754200822d0626087444887ef1ef233f42f585279cae44f222dc527125508760ea830905720c4c8ab80870b22008422d850308be349c695821d08e5117e2828cee88b70c240ea82b9045a0c4c89e825f19fa17ac7e98ff28627021c2c385f304e20c4c33b85d3083e139c69343d9881e36b2184c2b906121004665822d004e109401e877122ee179c3a1875b0142097c69583811a4d0c2615c8401057222443f58747004e08b48bb8cca8573013461d41d583aa00c4734421d8ade094a0eac1d5037a013415c8309043a021c2c880210062100411683d90a0a140c317845b17221cdc7b7825f081a00ec057819902c22b7222dc0870b0e2efc7138e37083e15bc1298c2a87b300ac1ec8455a25a23147f943d98802164401080310b0e2efc713841f11ea11fc3f18bfb17463844112867f0fd2116c2d941d5837a01340ea43a989ee108c1d1c02b08023582184c21d0802) (q (ReplayFast.packedGroup 6 0x1342c38ee5006e23d41ce902d0472280c395826b08d64bb431c8041143e07fc1168a1f0bde16bc0e083f9010a3ba481c848d004e161c2c8803f02f209dc03484f10bae352c1f680bf1e3101a62ec81c10b820fdc01d80690e961d1c7bc87eb087202f41458921126a0aac49940bd9c6e140c718404187d60fa4271845309b2175a01fc5d9098a009c0428ee90b0e164427a84db16c2135c21c86490fd21fac3c8874700d201bc8bb803b007e010410183f7053e02f417585c31fae0da41638783034e28cc51b82ab146905e60d886d109e103fe00e80851dd20314068805b091a04642c88021009a161c4bd8ee5207242345f18bad0472152c07f81010bb217bc2d7801903fa4bac8c384e309ae175c12f827705960df415e822d03121b740bc8e531c6e3cfc14283231d3506261e08921126a248c49586f5064e394a095c473025500063cb902f0001016e02680c5003a016c2f78189045a021477482b3047240e4290844f14fe298c0de8491165616b452741bd8c1e0b0c52f832b1f05062602d85ef003a4bac2278521010a3ba4159804d018a03442c880210b0e3b940de9039047208b40c441bd950a19d45de8be28313298c5408a7f14fa1b5c94c40bd9c3e0abc69b405b809a007406280d1006e06242c380851dd2295c2a28239017a016c06383ed102e3d1a0c4c58722f60134062801d047202147748a8501a2164401081d90a8a45ec01b8a85010a02f402d80c707da3d1c88a86750cda19ec2e9827705960df433087230a42113c36c8e37044e4a6453140bd83f219d43368bd90ba609dc165837d0cc21c8c290844f0db238dc11380bd14f5034602680c5003a021477480570472455c2c880210b0e00dc0c490e7243223d42468a03037a09ac235812d0bde191c31c83c1061a070c1fb81e509c6114c06885d6838748648ab854d0b8620020dec01d010a16440109157031223d417b8ee900ae2f8c0d2cb43230d062600e803700ae021477481f9031206945de8b2a834b00740428ee900ae00dc0fc867b0cda19d4305804d018a08e48ab85910042161c5ec85d313360d5413a82cf1a96042498283bb0322148c33081a10e4e069436c84cd1d2d06961168a630dba0cb453f41a19f2e13dc5144189803a3ca401a808500ae02ac41581c31336352a095c5b51eba09a207fc54b0a7207f406340c59d460076062801d0c9503160e5812b003a0134062898f149608e407f898f0b0e3b940c482d305aa01744f38277123906264278ee90912122c15386af126a263c0158587211a06242c585b30bb206840ac927b16a236720d0c91b012223f43a7834d0956069449186f5125503fe015808d009a0074095802b018a263c52586af0b0e1d5c7bc87971c5603fc052821c81ff1f84244848b22ae263c84681bd0bb2149a062c02b025600740268e4b03420314525823901fe057c04887570e9e3de471583e508ce06966be88331d1503160d0801d1c9604ac026858704f217cc02e917b018a0694015822d189a329c0af8970834b00740958e4b0056057c04887570f2e392c10382030a760abc5558dbe8343007402691f3149601348f98239034904ae00e8d1b009a04ac11c801d1496161c01581a103aa090c6528c81189a058459b891b11fa1d5c1ac8797040e2d4429d8ea0848700ac1218d771c5a0994322808c848738ac7ec891b0eae1e5c0b088fd06b2090c2ec8b511ae9090e2c3827c83b307642d941d58256013411c801d14960696129891a834301340958239003a292c0d08ca502c20694640805704ce00ac04887570f2e09841218caa834b0074725802b009a058404887571ef232042c383e5195617bc2d581d48343007473d804d025608e400e8a4b034a38ac0d082678bb247947d741a19c560c84015808d0eae1e5c46a8f7900ae09ec1338299055a070475285e9182a0682156c45b09f613e470342438bd2090a14cc02b011a1d5c3cb85870d4a09f610a85b284f71f848ab80870b0e44f412f8f0b050617a41c7827b18264a5c47a85b30b6a0d640b089e884f71a9436484470e4d099e015808d0eae1e5c1308e8b0bd23a92130c5870d4a087666685b2834b00ac0468057034a08742ec8243a0a63eba10ec7570f2e161c12985b5042b14ec54141a5803a38aa0d0cfd90eae1e5c01592ab04063f643a987470eae3de41898fc5112606640d281a100820bac33b874104be1f2c7d782830bd20db20eac30f04a63ccc52341cb803a346a095c01d1a3600740268ca3003a08b401585870be647cc0e583f91cf605842418b370eae1d543cb8ef5199a04aa0e5c22d00563d8c8bb8d74825716cc09583d2837b161c11a41ab844e456a06ac031009a326200ec04d0062035400e8c98829b0e5c27e8fd681ff0a9c12988a4803b007406a82b8818b263c2f985870355007601580c501aa013400e80ff047206f40e5814d0d5e0fe47b484230b22008404682250fd207542ec85ef086e13f462b8f7718d507561fc8b4b0b0e16cc2a28543019e3ba4427857510d1072e043801d07f22d2c06285910042161c16241bd809a03fc00e83f9169629ac01580c501aa16440108587037a313c2128caf054e121c00a80110f720fd41f983d707aa1abc64b8f690a9611d450586cd0cfa0c5413b81b7218e402c2ec84f51eae05643b941bd96961f848e5848b0912) (ReplayFast.packedGroup 6 0x20c8c58e6a8627020c4bf8d1485eb36042128bc11a4d0bc611c822912610bae02b87a71e8e433468542e9884a2f0216cc03300a210146d8906923510a2e09a828a8597179431841a18bca148c0d08986858f3bac7bc8581058e09949308246858f3d0c132921e858b150411485df005643f215cc5450b650ac601382b085670c7405e42b1855e1214398830f02b640243be80010ef10ab68968ef7070509d611c8a4b126103f6159841e806303f401882750df61ba458a4275806203f457786e115d5080e13a8de483ab075410181591b6d069e15681a7133a1b844d042ad931a262436f898681df491407742ab89060dda149c29321950a7e0448ed6851f0a3c5c64299890e3ada14ac4c51d850a4e8a9829485171954505427d89da002202ac2d500a909ee2fb86ca84671084119426b869e0a4a134c6331ee9099e04285bd0bea17147578fb6822f0bc408b426186de0ba2121c08713290906004908882730b64299404f809e04e2107c633041d08764ac91f080ab0b7c02a420ba1ce2a4a101c16103a907f630686190d6907e616882e10479079678c845683b333e43b48e2483ab344c0ae8cda8397252c4a7894c818b3d3c06241c7834606746a641758de205d20e1cc0b25062e2437d89a4837b015c8f3920a8363284c27f8e38835725b44c386e71319069e37b86e5134906961658660831329dc725417993c227ec14089f481a303440bc86f90dce26920bcc99d0dc626820bac6f70dfa2bc2077c38701de3cca0b1cb0102c62c1437c8ae282c71bcc37886eb15c1053649a8b111265050e1c68672823702f408d412b8caa44ea08dce5302034a0c4d340ff937e2a6c5618ab90c5a03ca06ac0d5150e2b6206ac0d506620cac56b40d5959a0c9c56940d192e625d436f8978819324b42b685730ad2264a062cbd91f4102f64aa895d064e0cc44a9405b8f46392a026c38d0712174a020c9ff13e227ca01fc6c90a2e1ca2018c0fd16062bfc3718ade804327a4010857324c9008651585691449007638c870d0d822bea00cc8ed0b35002601f801d010a3ba481c804d018a0024525823900b6392a004c01d00121cec00c801d00121644010804d0062010405e8c8b165a31fc11485eb0192312c8ff90c10b361eac29d820b18bd0326026801900622cb400485910042415c00e40bd809a00c400e80090032010411c8085054e009c05e822d080203242f58143218103261198e2724ea356205ec04d0062007400480190082164401080bd01921e4c82b862f21862f4a064c01d0012013400c8591004200c45df9056817b0074004804d003202141538591004200c45f99056808302141539109203e093c57a862f0372446405e8c9d1896068c02040bd804e08b405e80c908023dea064d0331a7502f66dc80d31add006600e80090e76035400e8009009a164401080c901a202f411c82290031035600e8009009a03442c880210192320a05ec5910042032411c80851dd2455c2c880210912122c06a8085054e164401080c9190617ac1148ee92072455c07f89310bde040405e814d0f2631f2080ccbd061e1e4c1cb83c114c103fe2c880211c9e1e4c2cd8c6f038e3172068c01d00121cec026801d0b22008400480c9047203441168019803a021477485870012164401080c920723b94244848b054e00dc84683db0b16118c4ca883d095a033c0c485b30a96040400c918712c2139423c8f1f03ea0b3c1de85d681ab0fe489b40d1803a02147748587001240e48ab8057009a164401080c90472122424582a70f2600dc846859b07b6162c294899508c612b442f83c1019e0b0c2d9854b230e17642728f1f0cee097c11689810dba394c71b8f3f065e3a6c14240c9810a3ba415385870be6093c57a917b169a3d442a592f6817b0e5427f8fd6807f00fc00e407398b621bc6364069822200f470b4009803a002401fc251012d002601f800901a901066458f3d1471002600e8591004201a403980850232009c004803f009a00c405e831d008102f66b1811b1c3d01ce2c38085083e04642f9824f22f604aa034c009007e007402680311c8203140348e2500e635b2034c097047208cc03480bd019200f40b140c98b5a06ac6ac40bd846635bc713822d007a17ac9024069804e1f8c50187a708b20fe4034889101921fac11681750e8e45dc69d40699ade1c6c7134009803a1f8481c8031007e407c026800919160c3c0348c7e8013002400e87e12072407c02680408013007401b80090b22008401f8085009a00c45e9840b0739002600e901f0fc200fc0268031001231fc6459039061e01a611c82291241002600e803f009a00c4004405b861e2482004c7e1001240e480f8041861e08e4116892080131f8481c901f1c86393c70f822709ee108c11c8ff30bd604a43f487ef001239147bc8241124100fe020801d00b600fc062804d006e02142c880210b0e3b941ce83f900d225dc6478c5110423214132830f234a47fa034c239191a320c11485eb126212fc1c04041809a031400e80851dd2016c02b823921ce455c24681190b2200842c3803711ea0e7450180690c4a2f8c52b80410c72191c09685ef07ee0f0418681c280d3021477480570349016e02680c5047200fc64182290bd624c42f78eab0a4224aa01fc0ff003a021477480c501a2016c24685910042)))) (q (q (ReplayFast.packedGroup 6 0x1c5c0fb81bf0579011600480890662392c01f83a30bb20f9c6ba8e5f008a01cc73e43e7801239fa1f2c7b106590f8e22584ba87b30e9c39243c58e2a47d21d1c0090c0505de11490f280e71204214804902ee3bec04780730eae1d3c26588e10faa0f9c9298555120900fe004810b007d0c5620a8e54807f0c5401f836e862b00fc73f42ef9afe0ba4692420987f6344201fc967007d016e1048d57082a4244218403fa316016c01f83a080b738ac01fc05b1a3600fc2f18229005643ca123c5e10d06493c217405b807e17b4318405190263d0a01fc051007e0c547f1810b00b504ae9598d6480a300fc028810b0012020c21287b11cd2020c6978e41256639b202dc0831ad501460048051007e0c5471b83a1178e0bba028c03f062a0144606836f05de3a62028c03f062a014419682471a55014601f83151fc60ba46c28315007e0ba41c8805102563f8c5be805a8723020c7f18d6a86770ba46b642ef80a204ac02d424780a204ac5ad805a84771794345920d02ee3ea43ab8755081e10544708ef50f7e128c92983f9047500fe7158009007e1ec418a8fe3048e3a346be8e87021634bc73382971c95091e01f87b1062a39ec6978e4b1e52145c3d880851fc60bbc6bd8dc501660c3c0a5877d0d92051477580c50afe091a177cd2f1c96042c3d88fe3058f397c6ba842901fd0a5e21492ce807f002401f8e2a80b7145c202805b14d6048c70a8299052d00fe01f8d1a80b71b240288517080a497c1f98a6b228211d41d3403f9d0239fc01f831500b60ec45b286a71cf5016e18a8fe31aea392c84b805b1c95098e0af8e4a81e3023c3ab805b8bbe0b1a022ce5f1aea057c131403f862a1b2428b83a3008a0ec401f8b6522821a841e2925e808b39fc18a8fe31aea392c249831500b613140e0808f0eae1d3c3aa8f790f8e1d6c77a833b04ca2ff407885df0a163ea414382ef1016103c1c8804487473f8c1d18d7b1cca058478243a387463cd472f43a39fc635d21c6c12307b1098e3648517085201cc04781990e9e098c64d43319d0a38b47308d7708520cc21a2c0831cd10c56004804e838f10143e88b5d0a8a071c23540739e3a023a027c073009e38d20d8ce2f010638a2039c345062a013c1d183e3036238ac1d088291bc2240c2ee90290fd21ddc03990331b3d06c61a283e3009e0c541c681b1074220a42118c83080246ea1a2c3a307c6013c18a83451aba38ac6f0819f07ca240c0dc812d077a239a1f2c10b07410d160278d5d07c6148c18a804f068a37840d8819f21ad0d161f1804f062a377c71684fb0a460d121f1c96707450d6e616859c800b1604002808c826f0ec43c5804b02f602ac12b82371e260ad48ec835b0d2a04da1ecc17b03f50e8e02783a306290ef66f08c830222367a1d1c3a31c5633f4211847b19050e8e715918b0743020c711439787f6388a1c6c04f1c5508ae3fb80f083b3020c70f8e2503b21a2c1154389833a31121c3c3f9110d0d865688e408143095c7548360808b01140504381885612140aa865721650b5616b82d522e10df601e8ba685e31ec468d428f8bbe0a3a0f8c42b03e106860418e72809f0bc40d0804f06df020c736432f880232c2178d18b05e107c601181f085e3013c2f582f0859713dc74841a1809e0c541c0832f059606841be87b10c5e020c27f836e86fb1ec431785e5205213fc08641a1809e0df40d043838c12185a1c0c10b065d0df64b382ca86df4a246b54005800a0ff21b6c08306d713dc734432f85961fe4197435584ca38fa197c04f062a0cbc211854123790cbe40282fa865b020c68842cb8596013a194c3f91ed2318a17fc4ff18e90bee27b8cac84eb418474f41c780a24102040c51d03060ec40408f4b242e07ea027c04f1cfd05fe4c8899d0aa6265a027c5df009e09d2090c2af1b81013e2ef918b038e013c64987b102fe392c07a80ffa56639ea079c0331e8e4bb4686407780e2280a027c04f00ed020628e86a71f5501de12b85411581013e02781c7079a020403b80f2810301c423b808101e7095c1148a508103017c79c80f310fe03fc12e8e811e96020468d40f38182095c55a89bf15862ae431580f281033ce4110805f10fe03fc12e8e7b1b7e02040b983591201020619081c11d020ec47868973133e0dac4ce40718c1e4bea027ca1106da1834296804f00e20f142ad40718102013e1b6853106aa433c01981c7009e3da417d812100e22c3c20f42fb80660c54197832c809f0db401981c7009e048c97683d4809f00cc8a1836d0c3e0d5417f92ed0652036417d804f046d0ca6060847700be0ca21b6c0331a1903fe55a89bf1536032c07f435584ae22d2198c3551a39071e2ef8dff06da071c1b78903025a0cc447b4373878e109c24090ac838f177c0e34295809600dc9588bf900f63d1416f8ed283d30dcc0f441c786da071c18a428f8a8246420e3c0371926025c14a89030316392c0e3876d12e5071e1478fa70b123a9c48b80790096071a1bbc41f0b920fda1b7c315052b148c14a8986865b0cb468d436d858a346a1b4c48102da13ec1b8418986b606221aacbc11aed0d160dc81c712290cc69268ca2865f012c03d432d9aea10ac5e0400382c2000a194c25701fd0c8e27a88c0852b0a546ff43159c663a5473e85e5062a0bc2189c083193a100418943159cfa) (ReplayFast.packedGroup 6 0x1764708867f016a0fdc2e681f71c6e14ac0d341f7821e0eac0fb8726816b176419084c50d5a13a44ab898d04c2069c4b683ab1c6d028624987e9044a028414f8abc814302d4673400583c2100421680090926148c00287e70fbe028423683f70b8617340d3804e8143028471941ab885a00244b390e70355083631e8bb883f7387c5138cfd157a49ac3a741ab880210b400480050fd208947ec8cfc834f1b540d3887b035500160fd8891000a38f20fdd1d11c6507de415913d00ae021c26d86ad06ed07d60c7882f025a0ef447241e9827e1fb204fc0011aba07a42ee809f03d310b40048e34813f10045e28bc9013d07862828de0800b10b42ec85e1009d000600080050227020c64c405b8bba016a002c00123e6044c00241d58d1615043cc4113989e044c0ef85dd03a9044e21680091a5e044c2128c4e83bf10b40048cb0800b07640028c3b03c217740ef41e19e5e077e62a8c7b0a0a077a002c1d903c200120efc42500560dd2002c1df03b230ec62783ad1962001489681e90eae17dc5b288e124c507a60158585196500166588caf23a21fa4112800483bf07640ef81e18bba32c20efc1d9191a30ec32f8cb083b310b400441d5979e31d2089c113196106fe2828c74836332bc0d18388829713dc657411d83363b62046c6790119043e230904a801704748d84001800247cc0008271085a002400580870926043c19688e3258e02ac20587e31e8e1f34685858d0ba2175c20f85f71d5d04a60888db4821f0004005810f0c5e443c11287e91f61043e8f980f882171b241d740f98106035621681d88143108c27b84d28017002c402842d001234a44718aa9007643548f9842d0012021c24980971a5e3ca46498e51062e03ac0508e751bae0f1c05c40a191c607840f1814f08022aa401d91f3085a002421184f70902164c06a80a105762f82075c66d01f23cdc50140a19cf2376c1e38576801743548f9800b01123f6411287e908022244189400b810643548f9842d00120ea473a40018216002c216800900020284075810f007a04a474a40eb838203aa050c0a10001043e011803d084a05845d18ebf0e9e06643ad8897021d03ae60f8c231d32100401184250a06179c31d89c3153203aa000c42d001200045188d28821f17dc150410b800206fc5848cca8017000400581bf03aa1094216800902160cbc889410b885a0024694400b94620004665810b1a9d000601b800b1d463ca48ed8c93029e20147288001007a25946e640019a8a120c01280b302961044157877d0ef20004398400b8016075428281bf084a197483983f90eba3d1c81a9082801706c4087800b084a36549668113a5663e0a087c0250016109424184010bba45d436d91e9086a083408781130fd207143bb8ac517661604852853f07960f2418841b183be353c0d88d3f259a35920efcd4f0222048c7d841d9801239b20ebc0091ae1075621680091c1906fe21680091b0506c628285dd1f621fa481a81c5094904de1279027013200d40c84123a1d621da08bc481260d042e89682250fd21d5c47085dd0a82449c8fe40b58fe21e343f48777206a055c8ea91bf03ae116485d40a1884a11ea046c67b083d01b6025909b03d201e201fd2210119004e078806d002634bc19680131a5e00fc1d180090142462c05a806d010638a41cb897e81430ec405040b580da020c004803f0746004c69780330bb202d4025813704ae3c4c7fd81d511fe097c0ef9017082502d603680830012004c01f83a3076234bc2ec810b098a145c3648e6d1cd202d41c881d5084a023c3df874f07f23aec6da829915ce355205ac0c1024605ec0fa8199225a1d3c75d825702c2235c5f289ad140227e44fa80b50cd2045a0bec25f0a920902085c0831a5e08cc73682f506da2e1a036c17d1c560024036810b058a39920cac2290a8200b41228899040d01b6036817d802634bc68d40ffa14e3a72036ce2b002600fc1d183b11a5e002403680a183061a9c7a5851d08ca028412b872505820d92036c009007e0e8c009808904623f8c7fd819900da3a0c2418809026e370a036c3c7084e1214004803f0bb21f0c73f4013807e004c03683a301fe012c0438033014a3c4c7fd85bf0352107c587801f1ff606a405581ad0a3a07fc56a8615141238541d3824303f503fe28e812302fa0f1483140f58106344a036c03f00263f8c41485d9001222ac03681b101ea38aa036c0091156096403689db032a23fa036c013001200fc414806d00963c4c12f85d920621e2c07f83f9044248ac72540ff80260024414806d00963c4c12f81ad1e6600fc2ec8f29206209641fc80ff037e38fc69441bf987e24f419290dc81ff002407f8e7e802703c400983a1002638aa07ac08303b2389a078c0092315004e085801280e705647824013802601cc1f2803f0bb2002407a8073010639b47208083256639a2039c01305e2002473f82c71c9501163b2928c802700fc2ec800901ea0e8c022808300e6004c1b78e4101061764078817105d234ea078c0830066023c61f874f07f235ac1ea8b7106c239aa039c08300e6358c1748e5080e7020c736808304760cea022c03f074601140048e7f1c9600242ec80f504c6023c3ab88e101e235a41e380730cfe23449178d7880e717647a140138a3a048c5bd8aab08ca05f48c084c30026)) (q (ReplayFast.packedGroup 6 0x9ea000c42d000200248c580f900b6188c2168001000e004c317832d01421794041800d2092097c0378505021a3c5c1fc829480df3fbc734818b23563902006c0831ad6016c07c809b085a00040038013013a003404480d505b201bc08782ee80df0354000842d000e004c16c80f10bba01ba078c0071c6101be006806f013903560068083084a001c5e08e22801b016c04e832d001a141494480a0801b0034003809d0106388c04181232511003600380831c4639a4041842d0002001c009800d17da0e1c61340a18106001c711409d885a0004003801300b618ba003c05b0106001c06a40818bee020202dc001085a03c2003c623085a002402d92c91a52000421680092316000402d92c9000e0274050812f041203d40be8cc681eb10948dd409d800210b4004918b01ea016c96482090002016c964812f199610948dd805b075a000496484f51a220e3404e8cde81eb016c96480071a49016e0b6800701ea000404b842d00123d541b78001012e3d541a29135015a000404b8fef085a002402d83f90f4e3d1c0798b0b1e6e03740708d070565016e34580011fde053c02d417d8842288a07ac42d001234a4000800702da10b4004918b000204bc31780f502fa020c66384250bba37ea0bec0831a0505b621680090002462c041842d001239b40418001065a001c0978f291ad61094216800901e60fe404285dd02da15048dd824709ea0dac7378e591cd505b67218db70a823ef42504113878e36341118dda800f10b4004800123160004019800715160cb2003c001025e10b400481130c5e020c6888fef029e39b47208d6b084a160400341138106044a0a5cfb90586118c504412389fe39aa089c0010f623442087c5e500dd02d68a98d1080df483c11287e90a0a10dc206840f00dd028622f8d2480df0004019920f02da459a000c0b501420004207806f0bca3ad205ac0b50226028205ac0830356326400080a1035601bc2f28123016a043c11287e9086a0564194410f8002028403781ab0bca434c194810f086902d6216800104f202840be80b50246052c037859103b2013c3df83f90379052e04381af090e20b4855913c824706ac65680a1227a097c0378161067e023a05ac4f522ae015c04380a1011201bc2c8800d0246052c89e882b090e2fdc89781e10b1a02d4275417d80de00048b487e91dba251a089c00100de2f040be40a1814206ac08941d9835613f465740a1814205f4000835500dd05f60d58c4e814306ac0be8c3b01421e4c0ec81238356048a0ecc06f0b220bac1fc81df000102860ec8001035602840efd1c90fd20714836806e83b30fe43d3853b035600040378caf0142108c8de417d835630ec8ab8057010e01bc00085e50b221f740be8c2717ee0fe4501853b03b213d481591c883b3021c8ab80570fba2fdc5018487210a12f431e818b03b105f6037859105d60fe40008057220a052c8e487e9038a1fbc7bc873900de00042f28279085a150411481df0af60a142bf817c829706ac0a541df9bc601ba0ecc4872402421423887350c3506ae402806e834f1164614406f81f2077c0ec806f0002089c2f58bf51b0501be0ec81ab00de4344000406f83b2000403781ab04f210b44b382270472069c291892a80df06ac87381d9000209e419782270bd607d43f5874700de051c7b041f5a46e38320f0cbb52155075e13c8257044e08e452841bf84f2095c113863483570764000913d04be17ac7858d28834f0b2c74a41a184f2089c11c8930829706fc65640a182960282003c30f0336437c3ae90f9000e49fc124415b890e3f3c2878735200e17dc364847508e206dc925837f0e4d00060008c83000210b400488051c6904f61e090b11389027e0c18b7e8003027c089809f000210b409e8cad001232c401b81a11516318c0ad80ac834310b40048cb1006e03041948a8b229a47cc3c981a1015a200c65741a1988a31e421282ff2375056e2a08d9720d904f604f8c3b085a00243118cb082470bfc657410f827a1fa2050c2fb1969027e000809f014210b40048037100a048c0d08793151618bc72880831b76034c0eb8aa911c600ec18b810f0171048e21680090106240c73940a1813e00042168009100a028419781230f2610b400491f31b0610b40048e0d20f63732091c42d001247cc555853b2326360a050c42d00123a42002c22d0009027e02e80010246008c0d3809f02b610b40048e91014208b439992bb1ec1056e5848122813f020c216800923e64354205815b1ce60cbc73a8423013d056e554800f015647cc04183451ed20f541eb846308ba14ec3e6815b1bf22e4c2ee81591049069e091842d00122c246c1842d00120cbc0c0415b835a238c1388087083e207c2eb85f71c25048e2168009100a34a2087c30f10b9027e04f8d6081af093435781830d7d02d6243847109be425425d869b20be2aac0c640a19e4221da04fc4fd1cda39bc27a86a30bfa0ed4783855f2206448a002c0b302b60abc84e40018002320c00083a10002027c2168009080206ac0f08005077a38d42ee8123087101de01b8087012a02ac050801f017e035c03b4005885a00140048146814307fc56a893e800b06ac0f08401085a015c8ab849300ba44f441580ab04be0664002905d03ea07ec0608039021e0ad40508cfd086610e4011829f081a) (q (ReplayFast.packedGroup 6 0x2b4161888b037212dc48c89110656243a059c22319de02cc69282cb142e0e244a18d111a4e34ac21cc40317950b2e1118cfd069630ec69882ca86fb15041168a59150502ce1118591016633f450b8d110806462c8da837c8167088c677834b187610e40598cde88734ba4165d0b91a2102ce1a58c3b0bf2054483d80b307f22cec5208d2684471644037858104460284165918b052e05f472e809c8597043c1658299086f1a2c19d42cb821e020c40882ca852f1644964918b05320a5c0be42238b221fe401b80830b222a2c14c8223021e034c40181e1229a0822111c03715160a648c5890302fa088c0f0443599662f2c1fc80451f1510ce29d836286fb30ec1be8d26840b367c7198de1040a320a1bec42b06f90d6e2c0835a886306444ea442f9c1a32c474a81f11d210c7618e8279191a0e541878239045229821efc3df17150aae6578c8d055632b2216c0090489109615f83f9087901462ed90a70d0601420a2ce6d1ca205140cd8e991fce3bc220ac693082a086a211c42900921f4a210c2291519106e21483ff233110065658400883313ec40340a3890213ec051432584be0c92209c4f505fd02d645c80b486a30ffc247413d8736178c4e289b313a60d4409e435b86b63d0a206ce351c1a076e74a81db1d31102e67e81151a490136283804c83b704440cf8875203a076a200c81304350ff605981510336181a0f5c1eb11450fee28a843c87ef16cc1f5c2f10b0e0faa1f6ca85162d0fae36088cf0ce503f6004883505e244fc7fa9309010a161c07e43e787ce09f21f4c2f10b0e173c4698fe487cf1a7417885870e0619841928bd924f1044e3c990551a5e1adc7288c931e5202142fc834b0226110c1d881ed0ce649b21c8c85f12d6280a089c1131cf10d9e1b3886283d700bc7f7839103d645221f2c5d90bc6013a1e5c6850d1608c21e4c5f926110f1621483c70f7a15fc15f4273802607fa00ac03308123f6c7e190cf1a1a22c400a827281e3351c72d80a500663dfc078866e8773160434185db1f590ed62ed84c687633cc440e406b8a8208b4035439d82f6404a103c2071132330a1c6c587010a107c01b82f122f6100c8d6843d073a006415c40458bea1b24289804486cf02941b184031e8e190c01b808508d603c4226838d07e109de3ab8eeb1985086e34185db0b2d0866011868b06b63ea210bc5bd020e13ac30d844b20a106962fc8442818f0d9c46c40a381461d3a062c3b1032500660048587010a107c178917b00322a140828035018a0b5458b830501762f8c06382190f9903162c3800905e245ec00c852505d2021420f810508064b94535846109220c1434890c704ee06940628722818f173c2e880c7060a086c10b80bb003d0e8600482ff08060ba42c382f122f62aac2328543019e12ec35183a0868f0bc42c384db09c2107c1a390c687630bc42c3831106b216ca1d7c037059a161c0048085083e0bc48bd84870572280c8d68f6511e90ae622682b8875b161c042841f09560bea1d4d00500110e9e832841e87431b044679130873f3e44204834b0e5e19ba15cd1a7057211aa051c42b05e21d6c3ef80a309aa097c35e90c6872f40bc4364391880e36ba0a2c5f50a260512109c3c11f4e2f6c2fa86c90a262f2c27884ef08a2084c648438d8b76107a1c4c265033e10ac051889f0eb90dbe04292e906dd0d5621f835508810e1e48a843b122d0dd648b890b0502244a1b0cb8306e906de431840306c1056e05282d508062902083c50d090e41f4903404d87361a0c26840078e6a401c08381b7009a001c20e815a84470f1c111437f890e14342fc846515561ecc828863d0f5e0dfc39a84eb0d9a1c4a1bfc107036e4084003861a86ef15045414375881211041aa8fd086df00dc1b18403169646b403886431a162a1468b4131806e0d8c09891ac80c3163c2c68666808b018498884190fb60114277436d820a4b1a1b5c09525863c021b0c43f06ab17d429240f1880646b407883d685873ee4161864714050d1647b88f1087623ca19fd3031ca50cee2a08027045a478a075c08501d501b61a6806c8343017c0d0433180be0ef2197c15f1e450cb620d8e128653106497b42cd957e002202ac2cd00a90c9652e800886271fd400443119dc2002217fd23d00110bee5d2800885eb3b1400442f18be2002208dc72502350bbe2318a1a85d719b435842e98a8a11a45dc42d98a361112141c39505050b2e06981e0858f17ec31342bda4da2a8c72941898c022d3a000c0010311048600081208577000452542b580020e7a159c0010e1d0a860008a06853f000492642998002392a14ac0011a410a2e0008d2284f700045ff426f80023992131c0011d1109860008e8c849f0004702424980023712123c0011c5d09160008e7e848300045e1423b80023472119c0011d0908c60008e86842300047414209800239f20ffc001194d07ee0008dc083ef00046e341f580022e5a0f0c0011b7d077e0008e0683b3000470041bd80023a020d5c0011cc105f60008e5e82db0004710413980022fa2091c0011ccd043e0008ca2821b00045ab40f9800235d2006c25b001903d61ff8c7481e718047fa40f1a5da0a2a06ac0372626324a050c0011cf502760008e2a810700046ff406f8002346a02dc40901e500361dc910124ee0842003c26f0272) (ReplayFast.packedGroup 6 0x38d2032c06502e102060068dcc80cb0cdc5ac40158146008c001801500ca0bc40408dcb1836071c7478b3709061d3c17a817107f2100c1e28e6a8103005403282f102e2008c001842b0102068c19a8dc9022a0b646cf83f917e1020600a80650b0e05c40118081083e006c0239195048a466c19a875f099e39a2040c023007a3f0401c801502e2026c142808118310a1600a806502e20bc40e3919b0ebe1d1c80088631cd1019600680231d2a00f40018dcd00ca3f047484065885600340b881151ed238d41fc822724e900560068023000600547068e951b9a10bc7b4806507f2181471a40158112085424d8015013606e4445858702e2069447d85250d76064a00ac2150936005417a827f845e09361fc8880842b161c17881710136222c0dc886305f6212c0cfc62709520fda051c09b195e085463a819f0146019411c8c83037208a44854215801a32c4599800318c632bc0e38cad00560cd20e3c0090a360e8208ec22d047223a2039c18f1315000e0e3807302e2000c2018215049a31d408e8cac849b00f40018171038e01cc2018215001a00a4060822d049a3e747068e9119a20e4c886424d80e605c4122c40305e90856006926f236a019417a840d1961071e0398171018219bc203821d0fa2071c17f844b0a1a0e7a0b2c42b060d01ce00181651bea01cc1ff800d1c1a08b408940738006059463a816502e2000c10a80730696378210ac165000637d20b2c165042a04747344215805240320b2c21502ca000c0148089048a093480680c1025a121c64c8111001a39b4774898f04ef0634438424d842a000c0324245842a088e1a58170842b00a410a900d1c450856014819b04ca4ae2001c00302e30034216400382e220e410a8003001a38d2001c21502e2000c0068abb1d2a0fec2ec91b6842b05c417a41f185e238d20eac3f91d7107462018e2282e30fe40c0800282270bc42c3876e800707540018abf03a1000e0e881d5000632340b88c8d03e2035c7c582f107f6044a0f8ceb3195e045482a8cad055a32ca06bcf051905000e0e881d501822ccc59a800301ae09342ff8eb3053a218c0f892ed042a16dc50683e8842b074406b81d50bfe218c64c83c71d6632bc2bf8b0c83e3440c89c40d7800611640ea81d10052320c13280d7195a05cc33283151f16104c1b840d783a2325c65781590ea1000e0e881d50052000c641822916a217a465992f50cca3e2a001cb351666035c7598d31000632b20eac00903a30744006824483a3003465884090f3a3a447738f91087e3a5422c8322833b09fc14d8e1e831334bc14a415182a206744d440a3801a10bc6578c75195a00ac0cf80a322190196034800d085a0d2c04d8065131e02b4445815f02262af43ab874f1dd63aec19741138ace32ba032c00d1d2a32c4706803d0046403c3af8747045a3bb403283f91ed23e72034c00d085a17e41a5813b007a01a4698883907f2044c2c38ea31a22216c7764113801a10b482a8d31013634a41c8811280d30624006842d069604ec01e81d11d46349c6778d25004e01a4807822d19be1d747bd803907f21e4410a83d683a30034216834b02763a546948e0d1d2204140348dcc83130034216834b02760454069898f1d4634146938cef156e48fa069c00d085a04541a5813b1a52383408280d31b9904ee6588ea3187503ae1168c82816710ac0cf841910e9000e64c8003195d02060528f6508060b6202dcde11c62087c71140159bc2320c71981f11c6100362c880b3001a016c0408015225a1d5c3cb8eeb198603aa059c05b011216440068257016644b43ab82390f2e246c11480eb86ee320a059c05b001a1644040821d16b214ec015912d0eae47b46f08ec71c45020604e8277225900360c48081001a016c0598d310792415409d81d48167016c0c48081001a44b43ab879706ee160463a80eb016506260e88081801a016c2c8834b0056462c0be854108520124040802b166e0282006c05b027600340e8805b0b0244b42a08eb50e9e1ccc2ed87d50aea1574659888f1f1606220e8c05b021e04ee7ec80918eae1e5c1bb400d84f2017402d80890b220d2c8c5817d00560f1c21480491d8e020c2a0800d012202063ab88e10f2e3b3495590d8801b15040a7800d03a204ec856400d8b2217642ed81bd0a3a020400642079fb6004a0eaccad193232bc65983c708521204028411788c20f52075c581195a10d490786830bb63e6a059ccad195e483c08b874e80b7164402d80b303aa021401b8659012a41543c98967015a03ac5c7839107920d2c2fc83b1088619cc0f6926d10823a4a0eac0b300b616442c081d519fa09946618eeb1dfe1d8c3d480151876089c38d8b6b050a0fe421585d907f6349a00acee70029075613c83c91a6241542058d271a2234ac1e38541080102ce02d806f016602740098447021d02ce3c980a1006e3ca48ed829703c20a640878411007a02e202dc2230166164416581d500b60e24013844503aa0e24103803d0b22017485c837d0676388c1de868308064a041b74207804e38c450b82271cd210cc1034389995a31d46418389128610d4657405b828e016a0eac591069604140988097049602b40ea8437217239a20eaccad03aa318a223c027088b089c38d90b5040d0b2e2c887f9006e026c2fc81051516324c45d844301de))))) (q (q (q (ReplayFast.packedGroup 6 0x177c0bb409b800603e2049c0a100de0da41044081802e003c0714069815609c488b91f310761e02005c0ab035e145c0d6800a80b7012c7f881b300ed01260018d80808f000c6c140458006361201ec0031ab900560018582801b35fc001c00d002a000c01e83ad19250056022800302e2005455f8cac808b000c01e8171002a026c02f80450382161c1788c19071a39a480083ff10b50116022803d02e23ca4001809b008d011600a8e088007000c01e8171002a38d47488b831962024c00a8e91007a05c401b88151c1a2e0c6588c251842000c71a840325d249bc61381db1b99000e00a800301a63a4201ec0031a5200f40b880150006349408a834b027633bc10a8027033646d4116805a807b05c40018cfd0b0e0bc401e8d05008a0bfc1fc840308120c6c68840458006005404d8d2509ea146c2868cef1a4e222c1c0403d8006005469282f10b0e2d7c5ad86af0b6615142a180cf0036146c28c850d19de34ac693839b0bd2059200dc58705e216cc3eb82fe802b0054024803502e2041400d81c1010a124c04d8081059a161c178849722f6028c08c8213015a00f403483dd05aa045c47a83f9140616cc0228dee815b0c746414069802a05c404084930092125c00d81c1020a0b3404d80ad071a2f1c0348bd6815b00540b880810092125c00d81051c463904034c22902ae066c1ca80688147005404281710102161c20f847f05e20b3404d801b038201242498019150a0bfc2018b170d7a02b405980a31cd502b600a80490102125c166801b02e2041424982ab1905028e04082f102e2161c00d81c1002a012408282cd0136006417f83f91116108c2a485d104be0afc3d48085083e124c5428403162e1af423f84970166393c0518e32810300340b880150092041400d81c1184238d4040836106de32c4049cedb1cd9020600d8171002a0124082800d0382021424980811e123fbc10e8811200a484c0a24081801a05c400a8049020a00d400d8e35196208e40408bcb07ae3d1c74c92eb1a1614b424181570336277404981850f0e195c72890350f91020601e800d02e2006c1fc84031dda39b498687428093006c0e08171002a124c056812d001a0124098808119623e74736803d004e0f1c21480c31c6a17e441c88f707f2438c94f4049802a00dc0b880ad0036070404284930136161c1d782f11d46107c11c82b91e8e46b450183f907d608145f7888b037208a40248430815b00540b881eb003607042498483223e02041fe800d1cd9028e113828280d309941ef404982de05a46d4401b801a00540b884930036012473680a31e520d9a024c01b002a05c4249809b00922ec46fa82cd0719012600a81710926026c794804786ce019200dc01b00920f7400a8ea300d237841788587059a31d407a804680d300540b8809b00cb3ca404280fd05e2161c1d7905507ed006e02483c71c1a00546978e511e5202e46e64015802a000c0068d28802b05c400182f10b0e006c00a85151dce0fec61d84031a2210943a19000802b000c00d8171002a33f41788cef03360ea422082fb1a5613d41a385e9070d006e0b88abf0006349c240858705e205c42498c3b003633bc0598355036e1af41fc80e71a21006e001801519fa30ec0b8803d0b0e0bc400d82ff07f2100c6888047857e1d0c80d401b800633f461d82f10a3e34ac2f481a0802b000c2c88171069604ec116802716be2d6c0238cef00d20ea4695819b0a0e106c688801b081e005468287e5038e187466f401b8006066c0ab848302e2006c5af8b5b0cae4b6c3f98cdf1a0a1f940e3405b80060fe4201919908523442023c00302e20f24034401b800600f402480b51875005618791df14e5000e032801502e2003402d83c9000632c470680231a6240347364007a5d20dfa001c065002a05c402d83c904f201742fc80030136161c06b82a70a1a44e4003801b0022011c5b380ad18c610d423288c7018e414406680e8815b016c032801502e2161c2fc80d7227202b40af81d52369035e032801502e2016c2fc858722f609e402e83c90006126c06b8113195a37240e386cd157a0c94322411382e2035c20182ff09ea019400a805b0792126c001811318c64b94241903a822705c4032801500b60f241d4827d093617e40118b370eae1e5c116818101121ccc955853b0ad6031451540d780ca000c06b8c991b6a00e411681811a321cca06bc06501ae32b41ff822d0225035e10f8065002a05c402d83c918ea03d40c0405b801a05c4032801501ae088c0f888bb10c6016a111c22302e2019400a9005001a09141268e98848b088c032801502e20bd417d83f9080614341178113822649cc734422380ca035c00a8171001a31d46588c83086a0bec1a382f10bd2066c48b40d780ca00340b88015000614541118cb118c60bfc5bd8f8b01ae32b2111c171001a0a1412282231c6a4bd40b0827e850b05c403280150a2a0a1417f83f908060a5c7188e69045e044a14bc02302e2019400a85150006121c5bd8d9f06a236d2142c00d00ca00540018e9116f60202111c17100ca005428a800d0446091471a824d8bd246da122c17100ca005428a82ff07f21c22111c00d1d3238dc1178161049a0bfa0e3c403022f00e408b8ada81af058406b4065844601920d1c6c5162d028e0068e0c80cb05c4032800d157e) (ReplayFast.packedGroup 6 0x113409a80770321029e0428037012a025c05d8a03018e033c00e832105862e3c22184b5014d033e2d485af09720ae420f40c78176280c01b8095003a0c84042890308c2161c17885b30cda33a482183a6817700741908085006e00645c780970b5a169c20f8443012a16c429d814f173e3a8c166823901561b043e683790ba2097c05d8c83150649ac3c740bb845202ec4908327126902ee5308a6d06562bca053c19103da02f200ec037119600dc00c8ea30532387c04a8b9f059a08e414880c71ca617ec7fa82c708861104821833f04ea161c3f080ab019e00741f686c50e0a2bec1e68ad50322124405d81e5014e229c1ba401d8b0e0072067c3090ba5031e17880c7053200dc751829104721b5404a808508863e3c0ce839101a203361c58672818f006414c80371d460a4411c86d5012a021406d820b07220f040638443117606740c882e90d6a49b426e8b6109c2172a063c6d500320e4404280970b4616bc2d6841f0f4e10ec36e85c509ce3eda049ceb3026d01de00c820b092101962a783288033019400c80c1075d019604982cd0032030403281c100ee031c7f6853b1f7207040dc80c1019a059c15789d9019e26bc0d840cf838204b2066ce1f01f2393c1138eb0818f01940e080770372024c166801901820c4402d812d018e03e4727811102a1031e0e081b902ce0abc44589d880ef024c00c80c1075a0642032c093010a161c20f82f1059a00640608065062216cc02d903901fa031a032c07700c9031e07b80cf018e04ec15882af117901de0428587083e122424582f122f600dc846881500ed019600c80c1019a04d403240cd810a161c20f81f300cb002401b91ad00ca03d2049c01901820ebc178825122661a642c3864d010a107c0f9825106222fbc0048085006e46b41f5405b85e2161c12886411f7216ca00cc05b010a161c1788009003244bc984811f019a125c082811302620e54077830f0426257a02dc05b00330064024405b85e20024984808509263a8c1d7849705d2084c00982f10b0e2abc06d917b11ea18942d981fd07ce144c88e401980b6035c26281c1059a006417d405b85e2002402d811710c6019203fc79b0dfd01e6042808701cd01d6097809a80b73ca407a40418cda2a5a014c85f027e4142000c10f0082016c000845904f601d405081e11776120c76c802902c901d604d92b7010e00045fb81e1208a082202dc041021e0704037809b001200cc95b800105260e0c02d80748083010414c8079102201ba03cc10f011201e2036d1570271010619081c100da043c04d8001025e012c004807f026a3c3c537825516d2025c18c816f032e010203fc07f0012026c06c800108b2024a06cc12f028d01fe0e0809b001204bc190807f028e446a03fc1c102e214ac364809b001200cc043804b025e0004190816f04ba05dc03f863f0e2a29bc33881350b1e173c0c9906b14ee036400f407f8012026c097832104ba05bc02581c10066021c000816b08d2064c19980df06f63f2406c89fd00fe497c29a83cd13d505de02591cf025e0c841dd871905f23ccc0c9804082e3026c02591cf038200cc097832102e20eec82d873e82e3070404d8009025e000419081770c7e29bc338813505da0acc12e819313f227d40b88a7682ef070404d8009025e00040b5814706420704159825d03260ccc4fa89f902e3037c0e989ac82d7026c097800106423c3c88d819704ba0cca036c1c1021e026c000812f02d6240c7f7802f09723c04036832100023c3c04d80bd062e126450a416b80de10b40b588da82df05ac0b7823a82cb45843a981c9072d052e2c09179148505162c883e48007000c76f412b800604aa0a0c0031a7104ee00181e68263000c6af411f8006350208bc0031a69044e0018d668213000c6b540f98006312207bc003188903d60018d4e81cf000c66540d7800634fa069c0031ac9033e0018d48819b000c6a840c78006354a05ac00318ad02be0018c4e815b000c5c0407780062db2009c00316f9000604d812f0002004c05a80090062012c097814700ed01e604d812f0063027421682c500dd004e04d804b025e0b3c16f8237006603ec03c40019412031c000809b025e00cc5b383a3059e026c097801305b60f0c16f80330096021c00480cd015e2b5408480ad009e14a43398030819b0b7c0438ad51a95000600486d5018e0b7c16d82cf00661f44504809b256e04bc043800102821a9c347804f023e3d34585807115aa095c18f84771a960d7438f870b0e5a0822000c0c7059e282400090c51ea5000606382db1e66026c09780c7059e004c16d83bb00120a4c12e814b031a0002063c0c70136012c51f909f0135031e0198a09013604bc02580c7019a1b541d18b670152026c09780130daa0f040678031065a12ec31e866b00121aca067c09b025e004c36a83c1010e14a427084870b4a49b2066c09b025e004c0de80cd0376282404384870a1e11bc20f84bb0a5e1a7c2a340cd837a401c3e8847d037a031c14c80cd013604bc009809d072a020a066c0cd0136012c0978009015e3fc402782590c52171438a8a3b15662a9c55880f71549033604d804b025e082400480af1fe2013c12c85c50e59031e04d8141025e01bc04e83371411030e00480b2816b3fec04d40b38bd2176c12340ad810e121c279841e8147)) (q (ReplayFast.packedGroup 6 0x1642fc80150006035c084803d1e9208bc073879301ea08e459140f9a1d203d202cc44301350046001809b00360bec1788587033d000e04d840305ea026c201801b000601641fa80f90a9600447da4059801e01641eb8e471a16152c1f840f996960fcc1fa92570a960bba001c09b043a006c20183d307aa01c400783f312c203e408980f5002a000c04241139a62026a087c43f013503e63ce809a810b047400a401b810a0224081809b0a1a121c00580f9081200540968003021e0a9c00d86af028209da087c085013603e4204800b025a040c00a8003002a008c04d850d090e3f2c45d88470bb20294842867f160e011a07cd1b50135021604d80e700320214243809b00f2107c2c6850d01ce00647e5803702b6309c177840301f21daa081c00b01e9021604281eb1fde03e60c588bb0a1a121c466821681ef15047de837681db271c2ac89ca81a3034401e40d58a761052063c049015f144c022409f88060422047d165235a14ec00792390af100b654281a303e500560168c3b002a0b1406a4015802a320a032c5f901b100ae4d180550bf209c42218fb7101a138447c4015813e32c407b801500ca023c05780f7021e03b413c85f904e240dc02e8443014600aa047c161011e055c63a408f815e043c554800f002e09c47db80550bf23efc0168b191636027c792825b076605740638c31229e0e72015c525074a031c110802b0a820d0404740f7821e17e408780af01b3110c5cf827900ba01547af808704e22aa481b8fb7001e0362046c08d063d03b60058c75000217e407b88bb01d903de057800b18ea00042fc802d04e202ac8f98aa9206e3edc007819901ee120c8028c41167e2024635844309b6203428487cd00c103de0058c75000217e445d8069197103b600a8581001631d495e87fd11c2150410d40d5813e32c2051c2711f6e47cc2fc8087001641540a1811f0ba5027e08780af062602bc1788587014616cc05a809e814700b404f800b0b0e028c05781dd018a02d6043800b0b0e0bc417d834716c220ac36040a3813e002c63a806502a6401464182f1014602d42f489068147028c34c86ab013e002c63a806502a6401413e82f10b0e45ec0438203155e03542d880ed07860b2418086250a5a2872076c00b18ea054c1788c83047205e206ac27d05e208e401040a3813e002c63a806502a640148588384813f044c0574065987600b604f80a3005a025c2c8824b00c900b6016805d006e02bc042879318ea000406a80a31ebe01542fc827111c6110c81b80d9901a20f43e683da814700b46414065995a32c40328c8c805b00b404fc077196100b604f881118c600b4051409f80ee299a032c0af021e019464185f9088613d407c40658bbe02ea005c0f70016019407393090bb234bc04f80d3003202ec023406581da002c01e800b013e03dc06c8ee700ca145417f8403004604245078b3681b303b4005803d01ee3b9c00580d9015d03ce36485f520e208fc2ea841d0b1a040c63840d980163d2408480f702a23b9c076809f0016100c5e580d8813f03dc04f81470016046407381cd003203cc64f41198296002c04d809f0016046401e414b828e03dc6cc814b001602ba0a5c09f01ee002c7a484390211051e005800c82331804984409f80160034005809f020f1e4c073409f81ee0f2404f40ed879203da04fc09f028e022412b8852813f03dc8fb80f70a22121c04f84eb0b7a4c2204fc51101ee00a42018ee7090e107c2c68119022a051c7e5809f01da041c81085bd0b8e22340a582d72109052e38987ec813f14440c1809f02960b5c731414b890e3f2c0a541518016011a0a5c76b089642520a3c51105f503de005809a81db186c1f1400ba1aa002c061c07712cd002e1f090d50016030c10580f6818744140298057035e326c81181468017082c882805721aa3f8c004810f02960174120816d07fe0aec11c800b04ae030c076414b9fc6043c004910500ae052c14a87e30a7608bc2ef8a1882973f8c1f0810f220a015c0a58f490355052e7f1810f0046441402b803b166e1d4c3a3822f22de3f120a3c51721c904ee0118fd90eae1d4c7bc8747050e2dd403340a180de0584050413994de083435c40f7827206f4216809d0bc610b403780a10d0603da09cc2a102b205840fd40c38daa030c1d18a5081db048c14580ed1c6d04de77e8e0e826316040ca411f80aa06b42fc82710b1e1634369854f0ba9044e043806500ee0bc418985870fc245ec0898403125e15348d082ff0472114408f8491074e182c2d98ad508f20fbc16780390cc220bc0c78570823f100c8d08451010e122c25492571679044e178858722f61f84089848b0912045c7838b332119045e2c3831305e2021c03b83eb0469044e03b8c3b00ca1f8454282f10b0e31d46578b170d7a32b427d920f0e9e1f7c64c84272485037e06f82010621019603280af041632ba032c4c5015e0194178913e80cb1f8454282f119c202ac431806481fb06d41364035902200d40828ba881f347ec11540f79f4a3d0a077c5fb2085037e57d87e081b7044484340d9808a00f405786830bc6008c58340d19e920422067c03d015e3d24084840325e901d6139807503fd031e2fc829a81770c3c0a540a780be04b203bc0090176280c04b8037012a00741908085018e029c2d1841f095e) (q (ReplayFast.packedGroup 6 0x8cc0ab8483258e4b3414c830f0bee3f3413087c1008e4a72028c06f00121e4c03c805103120a6203cc003000e01bc09780150bb2002c69787931e520a6416180bb00f1001e001800900de001c01b8fe123b60a64028800b025e00546498f29029e0b0c03c84830d16160418787a510361ffc2ce8867094501e6108812103f6216415840518006002c097801504c608cc20882b11e520922003c003000e014413c805d025e09c44718aa90156016c02982e50b123cc414d4069a3e6000a033c339163e1f0202cc1df04c20c3c0918155078e02e43b381f70f42240c3bd8be50461001e001805504e2019c14c8069025e00540038261061e379c1bb400780060154028827900ba03f40d982e504e2019c554800f002e01a48f988e3025e001c7b392c6800f16648a681390fc61f3403885d1101a37e431b82b708d2001c02c4067800604bc1258fbe80b70b3c81f405982c605d402c86f50dda2baa02cc17515da1bec5894051a116000a012c12f004901361e38e091c16109c24085810d020dda024c04d009226ec2b489c6809b27344de8557139101262a8855d1371011e34386831ca101165cf8002805315442b289ce8027000c00681e10026337c00d88bb0a1a121c5cc8b9b001617d413390851b9e00a40e1826b012d004e00180131b3e078400ecb9f0055004e0f0801d0026005200ec003001a09e4005808903c200746e680ef1b9e17a417880b5054e031424a8906803b000c7a485df1e1647946da401ba00a006c022800b0026324c04b92c7002a04b40c883590472007411388e9126a04dc3418f60803b017c09683bd0239006e006800b01de007400d83210322024c1e08b8f0132016c05e404580062e7c7348013002a002c0218e091b923a44088837c807b002c0c7401b8006002c00e83210322025404c800f0b5216bc054850909b6110a00cc8f711de0a044744013800610240198f98802306cc810400d810e000a003c3bf01d1000e0088007002a0034001801912c6039a008c2f10005003604d809f00063b1404d40078692026a001c01100060034003890301cd001e001809b0022003423280470026006c003801b01ea000c04d9047002a008c9748109078e01242138153090a03fa00dc0030136119408a80128023026c00d80e7008e000c082803d0bbe0044012c0f700290046001809b020a00f42ef80110176034a00dc01b004a0d2c04d4025808e006c04d8015004a34c40844025813617e40118043004a03d488787570e9e1d4c47087470b020ee41ad88230432011433f80c70092042c0694025878e026c005905500920114240842700a1006e04d801b01ea011c01e800b009200942048f9116b2116429d849d25ea0112012c00b009200f400180151fb21d5c3aa88e11dea00940228d2d034e2282012c0cf0135006e04d8047007a2f44022801308b20da480280488027000c01c809b1f2246b4068801480232324001c003001a006c04d801300220d2400a401181ae013402f80130022002c0968111004a026c02280af0d9210f41fc84030212010c03387450e9608947bc910f01ce006401b81a5008e03cc01e825f045e177c14489bd071e4502026c01100be004c005809b01ae04440b4812d00f20fe421e804d10720162026c05f0022002c09681690222004c0018019009a063c4d9407980be004400580d7022204b4283809b068a176c023804d80be0044005812d02d2044428386d50006006413e80e7031e26d437c80da8027035c00d809b0bf200f40b48013002a04441788047013617d40228bd1009a140407384590f0e280c81a81c501a9004e1788013013600442898fd08027035c02385d90026026c5ac853b1f221164008800b008a03d43418fa32131016604d8513001602bc0238683027a00f200dc1030021004e0a781731fde039a008c0490136004c00181b700220422009c0110212004400d80590136100c97a8d310902000c06b8013007a011403c836701cd01e62f4822f004a026c201817322c2022c22c8e110eae3de439c808f0dde404202cc09b002a03c4084401b80060032008c01108b2109c1e38003001a035c2408059008a13e400d80f522c2039c00c8d2f0256011a02cc09b0bea116400d8ff501e9006e001800d0902035c0b484fb1186039c00c8047211e127a009c09b09ea13e48b580448023035c04d80030022004c07380191406324c82a853b029e011400683b5008d004e04d8f91002a010c1e3857c8023026c7c88015004a010c001800d01ea04b424084fb02220ffc04d8f91002a019c1a28745044a40d488780e70032011c7ff85df012e034c125803c8007035c04d8003002a006c008834b040e01e4024904501e9000e008801b00be035c001812d145e03d4445811110e5000e00180588023000c084809b015a146c0088b59002a0ffc02180d70026041c50180e6815b035c0018109013600445ac8003002a0164056810f07f203e407341079e4e03d2056c09b16b200dc50182d5192602b44ca4059820e026c08a80d08023026c02c851b00263e4400a8011000600dc07380d7021203d41ff90e88023026c02c80131f22146c00883d507f2005400180d70212011c07a8025008604440354013802602b441e40598006026c02c85f9087e10241e88015022604b440a80d101cd044e04d843f0812) (ReplayFast.packedGroup 6 0x2ac21d840316b2009438e802d0756011c11e895a805b00145ac807f00cd0096001801300522aac010852500720f5c5dc840308762d64012803b0c9e018401685088077000c0068b59005200e41eb843b015600942018bb91556004c01d866d008e153c029911480772d64014803907ae10ec0128013155600842928bb90ca21c8c182804722290096020805c8043000c0068005005200e41eb843b004a2ee407084691556004c0bd81ed035a4154799867325d600841758259057900a60068003000a00940098b59005207b40d6905503c619cc054800f07ae0f6c21d885f004200ec9368e37008306fc00a4029800600140128b59005212d425583d30fc2095c21d8239008101460948df4808304b400a8041045a26da020c005002a0cc47b085df03ad00a60c78025800a014428f8519004a2ee40398257105e23fa012c00500a217d428f8b5900f2009401c879500c2194c3278040804b000c00280510a3e2d6409680790b0e16342fa8013002a009420180ab0a9e019478a802906623d842ef817e80cb147c09685f5002a1fb4024871100ca3d82012c0050a3e2d640968519002a095c11c80250f6a29c438e82c10e220d9203cc0030a1201442fa85190026218c01640738006001406f4069800a08e2033c005002a095c116891a80cb00142c882570b2900a601489cd13a2154c4e44029805203b2031d0f119dd0146001801300a210ec1eb83d3001e00e478985bf0a12129c09a81f280a3000c002800d00262d64028916517720f6c007823901562da43398063022e146c12b88ff00ca18342c6865b0952072c24a8d2a80cb2c5c2a781e92521018e001800d000a2da43398047162e161c12b8a2111fd011e001858d008d016630c858f162d0146001801300a218642c78509065219d45ec8b9f0a9d0146010801316b2018c292800d000a217c02c883d05460a9416482d3078619cc0284059800a07e402c4063801a000c03180210076004c28d81ad10be19cc002825711fe072c544406380060034010801316b22aac01c846108d214941eb865b035a100c05586730922023420f858d0a9e014c6fc82a90546038c0f7805080a70014020c1f90fd900ee00680408043003400180130fc2161c22684a7074e16ca009c0130a1a008403b802b806a006a010c003000a004c289802b10be143417b800b16b20054010803908c211a41eb8403087600ec06e80e1018a2a5c11c80050016143406281930a26014c15282c905a60f0c2b04053800606cc055805300060c3402c8df904060b9202cc6530fd9014e0068003000a002c28681930a2633fc1a683c305a237e45b081cb00b100ee21d851310be002c3ca803b019101460028a9704ae0d7c15e403b800a000c0d980ab0f3607e479588df1bf2020428484db0151008600285130056217c286800b16b228840c78239131610ec010402b800a14340058b59002a280c5dc818f105e00ea009c00500162d6400a802b14062ee411c812d00a2002c3b59051031a0d641ab8013045a26dc52280cb149900ae006900500561e7c05b402b80060034002802b079e002c5ac885f00a611a40318077012a025c221881105d603849098267171e046a031c00d000a2d64015840300a611a442f800b002a018c03383c100e60bac032805904ae0014210806880cb0014033800b078201cc015840316b20054032805880e70c441788587069e16ca032c00504ae00345ac805308d20bac031885f08b20054032822700d3293c52a86ed14a5019e0318b590056100c22c800b002a019c02c8cef000a2d6400a8d2519fa141c1cd806880cf005402c802300ca019c0b08b370eaa3bd40118483030e128c37a86f116dd019e005849b00cd01a61178a6480cf2af43a98747067a39a2032c005004638c400580650a0e061a032c0051bc1018e0028b590471016600280559cde38dc7a48d2a80a7002c00d80519442063c0028015007708e411688fc80570014006800b16b21e9c1eb83d3179610f411c803910be029405b8a2100e500964f089f700c626b200ec00504ad005e0018005256e00cc025812705c23b52003c003151e06647fd80a91f6e005401d825f027500160018313000e005c002800b04110016003808300060014015812f002a008c0a980910115005e0018007000a00ac09780150046121400b801d078e109c041815301fd0076034800702f9005e001848504f2001c02e800500562aa44718017001e06640128a8f053209ec0f09305024a0e72003c045003a001a015c02b008a10b2015c00300a210b40158e9480a31314216800780a2001a012c15f061e1d340a440078bf2014a002c00700060014554800f00a20194012400780060c4c6948005000e01460518002800f0014003801d803a000a003c051000e349a028c051000a218c02884c500a7000c02a827115523edc029890c80a317e40024047950a1422003c005000e0db406c8002804b04141b540078006176401240058006002400385d900de01440028047258e4b3414c82b300f244f42fb88e315520f2c0cc803b00b202ec18781d90732019a03cc28d012d011e0019151053200142ec812f0bee238c55491f3033200ec02c86852596167c4098eff250d0016001812f002a093c023915112060a641248111155247cc01d826f07fe0012023c003049e)))) (q (q (ReplayFast.packedGroup 5 0xa02bc00d1f3d0156006841e80a720ac00140518156000a026cf130005012e0028e34809300141d14047800a0272020c00504a500fe00282548077001471140298096000a00fc00d003d008e0548002803706a4001400f801e0084001800f0016005c00a8023002614ec00d84410f3a176401492311a22349c69483731a4900a617a801b801a004c007800b0806006c67083ea8037005c00a80231a52001400b80150046006c1178cfc8037005c0348003000a003c00b8015004633f42ef800b1a4e100c13a8931125210ec49584c9126e4154023400f800a00ec03b800f0806005c00a8df51c1a1fe401a801b00990046001801104e9003e0028003002e005401184410052003c01b80391e26339c66a825f05e204c467a4029800a005c11c8003007e015c00983d50c8610fc2208017002a008c11685a10a12129c0158ceb19e20ffc17885f5005233d467b868314f100ae001843f0026190c22085a10a12129c2268077161600ac248403f8006004c1ea8643087e110405485a10a12136c253803b00ee2a14685403b802e00540118cee8053003438a84b305d5005e2048016804700a47a4800500520f740118de1001a001400580130a7641541f58e371c6a176c01f4029805208bc016d067002500a6002800303a248c47114019800a33f2009c00516b208e40018013005a00645cf905500522d64006800304ea06b43398015007608b44958933126e24a437084c91d2d00ee001800d000a0bec0d680150f7621ec09f808d037e095c4eb402d800600a400c801316b223345cf802d0076003402382fb177211a417592eb002a08b400280550006001408080410299011e0068003028603347db404199fe47e201dc00316b200540148b9f008204b40028084805b000c0028019173e0bec0148b59002a2aac096802d04ae00ea020c063000a0cc47a48050807723ac002833100a2251447f8f49039e33ba016c00d000600145558493002600645cf827505f623342218029031a0c8401683db001e2da40548f1304ae19cc046805b0b7e198c28484b1068500b600180a5005900a600180190026110c5018c93014a0084014802d895e090c55082e305ba06ea014c0050006324c00c88cd012e0084909814f1406116400983630886217c13380770e0e040474b8e991cde3a4c70783c7084e105a010c00501850066002802100ee259c001800516b2008403b87a7012e0d8c5018c930156095400284b508760054408834d025a4bb411c854f005200641478f60805300141988048804b001400a822701d50086009802915560084292807300060014009802915560084292803907ae) (q (ReplayFast.packedGroup 4 0x106007806e806b017c0344015806a0052018c031002900fe2028014806700cc00a402f805e0052014c029002900ee78580188073004415a403780220a7a01ac02900f500c6014807c800b0014023402d801601d2015c01103f5009e00881e0804b00440fa4019801e011a00bc0010105004600880308027176403f804e8023011c2168011002a177c07b401180ee01ca007c01300ee0114008800f0382005c00a8019009600ec01a8043004e01e4035401980260fe401540138022009400c4011802e005403482270026249c01680110082246a009c011002e00541138069004a004c1e68925008a0ffc688402d88b2005c00a822700d2246c1908017002a089c034800f038200b4030812d060604cc060892305ce0c2c17e839b1266300448f402d801e005c00a8069044e23a44288011004a004c29d90f1008a009c01c80e51a2202c402182f28023005c00a822700d2003c0e0801300ee025c649804500e200ac1e68011124e24a4016832110220d4c096891f11d209a43db820e805b025c03b803e805700dc01583d4804b00b400b8024800701b40014005800a0512006c00d019901fe00280b2806300140184079800a0cc2027c005009d01ce00282ec80cf00147694065801a14d2031ccff0005018607d800280bb3924001405b8cee) (ReplayFast.packedGroup 3 0x160485f817c800f003c2164003806600a402b8017005e002c021800f003200b4009801507f200c41ed84630006012428e8051004601342e2801b0b7e015425784ad000e0f6401a9208800f043400380248007005400b803f00620f6c231845d0016010c007802d002200a402b802f009e1b54011804d001a066400d8059017e019400f85cf0a6e15fc6fc8039021a000c0ac83c7084e1dfa018c00f0022010c0388017005201440118ad5003602fc00f4015806200540288066802f003c00b4043801e0022017c02f102900d603183b700b9008600780350042020a01ac00f004e000401a8047044e070400880a71645))) (q (ReplayFast.packedGroup 2 0x4abc1084007800a001c014802d004606645478026800f001c4b1817c800f0014005800900263f643a78ebb004e00ec12f8c1d00b5001600780828007003c00280030022029c00388eb0042010c00e4007806e020a002c0030032002c0078793000e0014013820900823f641138f0d0e9e097c547819900b6) (q (ReplayFast.packedGroup 1 0x2392003c003000a070400780110002029c01b85231d8623ca002c00f000a0084020400580060014003800900a606ac4b1802900450026001802b0016) (ReplayFast.packedGroup 0 0x840018005001e000400881c1006e029c003803d0142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34745 : (runProg 6 (evenMask 217) (s34745,get4 s34745 0) p34745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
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
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z898 18),(R Z5101 u22 22),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u52 Z1837 52),Z6606,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2905,Z7462,Z2905,Z2905⟩⟩,⟨⟨(R Z192 u72 72),Z4134,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1219,Z5402,Z1219,Z1219⟩,⟨(R u37 Z2278 37),Z6821,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3170,(R (R Z7802 u44 44) u108 108),Z3170,Z3170⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4755 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),Z5848,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,Z6977,Z2445,Z2445⟩,Z3289⟩,⟨⟨Z712,(R (R Z4866 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1586 91),(R (R Z6144 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7153 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3463⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z989,Z5178,Z989,Z989⟩,⟨(R u37 Z1959 37),(R (R Z6642 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2943 121),Z7652,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4246,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5450 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2353 u38 38),Z6855,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3197⟩,⟨⟨Z596,(R (R Z4787 u8 8) u72 72),Z596,Z596⟩,⟨Z1500,Z5964,Z1500,Z1500⟩,⟨(R Z2482 u108 108),Z7013,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3311⟩,⟨⟨(R u13 Z737 13),(R (R Z4900 u8 8) u72 72),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1631,Z6211,Z1631,Z1631⟩,⟨Z2780,Z7232,Z2780,Z2780⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3891,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1057 21),(R Z5221 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6730,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2979 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨(R Z1357 u82 82),(R Z5495 u22 22),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2380 u102 102),Z6884,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3234⟩,⟨⟨(R u13 Z634 13),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1531,Z6029,Z1531,Z1531⟩,⟨(R u52 (R u18 Z2554 18) 52),Z7047,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3341⟩,⟨⟨Z777,Z4980,Z777,Z777⟩,⟨Z1656,Z6462,Z1656,Z1656⟩,⟨(R u119 Z2837 119),Z7266,(R u119 Z2837 119),(R u119 Z2837 119)⟩,Z3598⟩⟩,⟨⟨⟨Z149,(R (R Z4010 u8 8) u72 72),Z149,Z149⟩,⟨(R u21 Z1149 21),Z5352,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u98 Z2152 98),Z6756,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7770,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z504,Z4726,Z504,Z504⟩,⟨(R u91 Z1391 91),Z5735,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,Z6911,Z2418,Z2418⟩,Z3270⟩,⟨⟨(R u13 Z680 13),(R (R Z4842 u8 8) u72 72),(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1550,Z6078,Z1550,Z1550⟩,⟨(R u52 Z2656 52),Z7113,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3386⟩,⟨⟨Z806,(R Z5073 u22 22),Z806,Z806⟩,⟨Z1782,Z6512,Z1782,Z1782⟩,⟨Z2873,(R (R Z7427 u44 44) u108 108),Z2873,Z2873⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u22 22),Z5139,(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u98 Z1857 98),Z6612,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2930 121),(R (R Z7468 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z247,Z4150,Z247,Z247⟩,⟨(R Z1226 u8 8),Z5408,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2307 101),Z6826,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3175,Z7809,Z3175,Z3175⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4765 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),Z5852,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,Z6987,Z2455,Z2455⟩,Z3296⟩,⟨⟨Z716,(R (R Z4886 u8 8) u72 72),Z716,Z716⟩,⟨(R u91 Z1596 91),Z6166,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2732 101),Z7162,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 (R u18 Z1002 18) 52),Z5184,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u37 Z1971 37),Z6670,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2947 57),Z7657,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4318 u22 22),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5458 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2358,Z6860,Z2358,Z2358⟩,Z3201⟩,⟨⟨Z608,(R (R Z4791 u8 8) u72 72),Z608,Z608⟩,⟨Z1506,Z5986,Z1506,Z1506⟩,⟨(R Z2486 u108 108),(R (R Z7019 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3315⟩,⟨⟨Z755,Z4904,Z755,Z755⟩,⟨Z1644,Z6317,Z1644,Z1644⟩,⟨Z2788,(R (R Z7241 u44 44) u108 108),Z2788,Z2788⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3978 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R Z5316 u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u57 Z2083 57),Z6737,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7704,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z472,Z4542,Z472,Z472⟩,⟨(R u91 Z1378 91),(R Z5507 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,Z6893,Z2388,Z2388⟩,(R u119 Z3245 119)⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1537,Z6034,Z1537,Z1537⟩,⟨Z2594,Z7071,Z2594,Z2594⟩,Z3355⟩,⟨⟨Z784,Z5043,Z784,Z784⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6467 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u119 Z2845 119),(R (R Z7272 u44 44) u108 108),(R u119 Z2845 119),(R u119 Z2845 119)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4034 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1180,Z5369,Z1180,Z1180⟩,⟨(R u98 Z2163 98),Z6761,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z3118 57),(R (R Z7776 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z509,(R (R Z4735 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1395 27),Z5745,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,Z6935,Z2427,Z2427⟩,Z3274⟩,⟨⟨Z684,(R (R Z4849 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1554 27),Z6098,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2660 52),Z7137,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3413⟩,⟨⟨Z815,Z5082,Z815,Z815⟩,⟨Z1799,Z6572,Z1799,Z1799⟩,⟨(R u52 Z2877 52),(R (R Z7437 u44 44) u108 108),(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),Z5146,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1882 37),Z6620,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2934 121),Z7474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4182,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1240,Z5416,Z1240,Z1240⟩,⟨(R Z2325 u77 77),Z6834,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3186,(R (R Z7820 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z576,(R (R Z4772 u8 8) u72 72),Z576,Z576⟩,⟨(R u21 (R u13 Z1461 13) 21),Z5863,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨Z2465,(R (R Z7002 u44 44) u108 108),Z2465,Z2465⟩,Z3302⟩,⟨⟨(R Z720 u77 77),(R (R Z4890 u8 8) u72 72),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1608,Z6198,Z1608,Z1608⟩,⟨Z2753,Z7193,Z2753,Z2753⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1021,Z5192,Z1021,Z1021⟩,⟨(R Z2032 u38 38),Z6714,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7667 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z406,(R Z4338 u22 22),Z406,Z406⟩,⟨(R u18 Z1325 18),(R Z5462 u22 22),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2365,(R (R Z6866 u44 44) u108 108),Z2365,Z2365⟩,Z3205⟩,⟨⟨(R Z615 u108 108),(R (R Z4795 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1513,Z6000,Z1513,Z1513⟩,⟨(R u121 Z2523 121),Z7028,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3321⟩,⟨⟨Z760,Z4910,Z760,Z760⟩,⟨Z1648,(R (R Z6322 u44 44) u108 108),Z1648,Z1648⟩,⟨Z2797,Z7247,Z2797,Z2797⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3987 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R Z5323 u22 22),Z1141,Z1141⟩,⟨(R u121 Z2102 121),Z6742,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7715 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z480,Z4614,Z480,Z480⟩,⟨(R u91 Z1382 91),Z5599,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2402,Z6898,Z2402,Z2402⟩,(R u119 Z3257 119)⟩,⟨⟨(R u13 Z672 13),(R (R Z4822 u8 8) u72 72),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1542,Z6066,Z1542,Z1542⟩,⟨(R u52 Z2648 52),Z7076,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3373⟩,⟨⟨Z793,Z5051,Z793,Z793⟩,⟨(R u98 Z1754 98),Z6498,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u119 (R Z2855 u103 103) 119),Z7278,(R u119 (R Z2855 u103 103) 119),(R u119 (R Z2855 u103 103) 119)⟩,Z3619⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,⟨(R u119 Z1184 119),Z5376,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2207,Z6784,Z2207,Z2207⟩,⟨(R u121 Z3138 121),Z7782,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4741 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),Z5750,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2433 u103 103),Z6940,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3278⟩,⟨⟨Z688,(R (R Z4854 u8 8) u72 72),Z688,Z688⟩,⟨(R u27 Z1564 27),Z6126,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2664 52),Z7142,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3434⟩,⟨⟨(R Z824 u72 72),(R Z5089 u22 22),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6582,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u119 Z2888 119),Z7443,(R u119 Z2888 119),(R u119 Z2888 119)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z5154,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R (R Z6630 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2939 121),Z7482,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4210,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1251 u72 72),(R Z5432 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2345,(R (R Z6849 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3193,(R (R Z7831 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4782 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1495 u85 85),Z5954,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2475,Z7008,Z2475,Z2475⟩,Z3306⟩,⟨⟨Z724,(R (R Z4895 u8 8) u72 72),Z724,Z724⟩,⟨Z1622,(R (R Z6206 u44 44) u108 108),Z1622,Z1622⟩,⟨(R (R Z2776 u22 22) u38 38),Z7197,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3881,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z5210 u22 22),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6723,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2975 121),Z7673,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4362 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R Z5484 u22 22),Z1352,Z1352⟩,⟨Z2374,Z6873,Z2374,Z2374⟩,Z3209⟩,⟨⟨(R u13 Z624 13),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u13 Z624 13),(R u13 Z624 13)⟩,⟨(R Z1524 u22 22),Z6008,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2537 u97 97),Z7042,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3326⟩,⟨⟨(R Z772 u77 77),Z4946,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1652,Z6346,Z1652,Z1652⟩,⟨(R Z2804 u102 102),Z7260,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3999 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u85 85),Z5334,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2117,Z6749,Z2117,Z2117⟩,⟨(R Z3075 u44 44),Z7722,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z495,Z4670,Z495,Z495⟩,⟨(R u91 Z1387 91),Z5691,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,Z6906,Z2411,Z2411⟩,Z3266⟩,⟨⟨(R u13 Z676 13),(R (R Z4832 u8 8) u72 72),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1546,(R (R Z6073 u44 44) u108 108),Z1546,Z1546⟩,⟨(R u52 Z2652 52),Z7109,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3380⟩,⟨⟨(R Z801 u8 8),Z5060,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6507 u44 44) u108 108),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2859,Z7286,Z2859,Z2859⟩,Z3645⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4082,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1201,Z5380,Z1201,Z1201⟩,⟨(R Z2219 u108 108),Z6788,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3149 121),Z7795,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4748 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z5779,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z6973,Z2438,Z2438⟩,Z3282⟩,⟨⟨Z708,(R (R Z4858 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1572 27),Z6140,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2669 52),Z7147,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3445⟩,⟨⟨(R Z828 u72 72),(R Z5095 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1818,Z6600,Z1818,Z1818⟩,⟨(R u119 Z2895 119),Z7456,(R u119 Z2895 119),(R u119 Z2895 119)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z5116,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u98 Z1845 98),Z6609,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2911 u116 116),Z7463,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z193 u72 72),Z4138,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5403,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u37 (R u13 Z2285 13) 37),(R (R Z6822 u44 44) u108 108),(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,⟨Z3172,Z7803,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4757 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),Z5849,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,Z6983,Z2449,Z2449⟩,Z3291⟩,⟨⟨Z713,(R (R Z4883 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1590 91),Z6146,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7155 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z992 18),Z5179,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 Z1960 37),(R (R Z6643 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2944 121),(R (R Z7653 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4250,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5452 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2354 u38 38),(R (R Z6856 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3198⟩,⟨⟨Z602,(R (R Z4788 u8 8) u72 72),Z602,Z602⟩,⟨Z1501,Z5970,Z1501,Z1501⟩,⟨(R Z2483 u108 108),Z7015,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3312⟩,⟨⟨(R u13 Z739 13),(R (R Z4901 u8 8) u72 72),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1640,Z6222,Z1640,Z1640⟩,⟨Z2783,Z7233,Z2783,Z2783⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3895 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z5235,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6731,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2980 121),Z7699,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z462,Z4506,Z462,Z462⟩,⟨(R Z1358 u82 82),(R Z5503 u22 22),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R Z2381 u102 102),Z6886,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u13 Z637 13),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u13 Z637 13),(R u13 Z637 13)⟩,⟨Z1533,Z6030,Z1533,Z1533⟩,⟨(R u98 Z2573 98),Z7048,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3351⟩,⟨⟨Z778,Z5003,Z778,Z778⟩,⟨Z1657,Z6464,Z1657,Z1657⟩,⟨(R u119 Z2839 119),Z7267,(R u119 Z2839 119),(R u119 Z2839 119)⟩,Z3599⟩⟩,⟨⟨⟨Z161,(R (R Z4014 u8 8) u72 72),Z161,Z161⟩,⟨(R u21 Z1150 21),Z5356,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u98 Z2160 98),(R (R Z6757 u44 44) u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7771,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z506,Z4730,Z506,Z506⟩,⟨(R u91 Z1392 91),Z5736,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,Z6912,Z2420,Z2420⟩,Z3271⟩,⟨⟨(R u13 Z681 13),(R (R Z4843 u8 8) u72 72),(R u13 Z681 13),(R u13 Z681 13)⟩,⟨Z1551,Z6082,Z1551,Z1551⟩,⟨(R u52 Z2657 52),Z7119,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3388⟩,⟨⟨Z807,Z5076,Z807,Z807⟩,⟨Z1787,Z6530,Z1787,Z1787⟩,⟨Z2874,Z7428,Z2874,Z2874⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u18 Z909 18) u22 22),Z5140,(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6617,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2931 121),(R (R Z7469 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4154,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5409,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z2310 101),Z6830,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3178,Z7811,Z3178,Z3178⟩⟩,⟨⟨Z560,(R (R Z4768 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1430 91),Z5853,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2460 u44 44),Z6989,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3299⟩,⟨⟨Z717,(R (R Z4887 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1597 91),Z6174,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2734 101),Z7164,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3473⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3866,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1003 18),Z5187,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 Z1973 37),Z6686,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2949 57),(R (R Z7660 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4322 u22 22),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,(R Z5459 u22 22),Z1307,Z1307⟩,⟨Z2359,Z6862,Z2359,Z2359⟩,Z3202⟩,⟨⟨Z612,(R (R Z4792 u8 8) u72 72),Z612,Z612⟩,⟨Z1507,Z5994,Z1507,Z1507⟩,⟨(R Z2487 u108 108),(R (R Z7021 u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3316⟩,⟨⟨Z757,Z4905,Z757,Z757⟩,⟨Z1645,Z6318,Z1645,Z1645⟩,⟨Z2790,Z7242,Z2790,Z2790⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3982 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R Z5317 u22 22),Z1135,Z1135⟩,⟨(R u121 Z2093 121),Z6739,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7705 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z475,Z4546,Z475,Z475⟩,⟨(R u91 Z1379 91),(R Z5508 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R (R Z6894 u44 44) u108 108),Z2389,Z2389⟩,(R u119 Z3246 119)⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1539,Z6054,Z1539,Z1539⟩,⟨(R u119 Z2632 119),Z7073,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3357⟩,⟨⟨Z787,Z5044,Z787,Z787⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6470,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u119 Z2847 119),(R (R Z7273 u44 44) u108 108),(R u119 Z2847 119),(R u119 Z2847 119)⟩,Z3614⟩⟩,⟨⟨⟨Z165,(R (R Z4038 u8 8) u72 72),Z165,Z165⟩,⟨(R u119 Z1181 119),Z5370,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2166 u108 108),Z6763,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z3132 121),(R (R Z7777 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z510,(R (R (R Z4736 u8 8) u22 22) u72 72),Z510,Z510⟩,⟨(R u27 Z1397 27),Z5747,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2429 u103 103),Z6937,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3275⟩,⟨⟨Z685,(R (R Z4851 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1558 27),Z6102,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2661 52),(R (R Z7138 u44 44) u108 108),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3415⟩,⟨⟨Z816,Z5083,Z816,Z816⟩,⟨Z1800,(R (R Z6574 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u52 Z2878 52),Z7438,(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z5151,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1883 37),Z6626,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2935 121),Z7476,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4194 u22 22),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1242,Z5417,Z1242,Z1242⟩,⟨Z2329,Z6836,Z2329,Z2329⟩,⟨Z3187,(R (R Z7822 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z579,(R (R Z4773 u8 8) u72 72),Z579,Z579⟩,⟨(R u21 (R u13 Z1467 13) 21),Z5869,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨Z2469,Z7003,Z2469,Z2469⟩,Z3303⟩,⟨⟨(R Z721 u77 77),(R (R Z4891 u8 8) u72 72),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1617,Z6200,Z1617,Z1617⟩,⟨Z2755,Z7194,Z2755,Z2755⟩,Z3491⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3875,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1032,Z5196,Z1032,Z1032⟩,⟨(R (R Z2033 u8 8) u38 38),Z6716,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2956 57),(R (R Z7668 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R Z4342 u22 22),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1330,(R Z5463 u22 22),Z1330,Z1330⟩,⟨Z2367,(R (R Z6868 u44 44) u108 108),Z2367,Z2367⟩,Z3206⟩,⟨⟨(R Z616 u108 108),(R (R Z4796 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,(R (R Z6002 u44 44) u108 108),Z1516,Z1516⟩,⟨(R u121 Z2525 121),Z7030,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3322⟩,⟨⟨Z768,Z4917,Z768,Z768⟩,⟨Z1649,(R (R Z6323 u44 44) u108 108),Z1649,Z1649⟩,⟨(R Z2800 u102 102),Z7257,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z5324 u22 22),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u121 Z2106 121),Z6743,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7717 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z481,Z4658,Z481,Z481⟩,⟨(R u91 Z1383 91),Z5601,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,Z6900,Z2404,Z2404⟩,Z3260⟩,⟨⟨(R u13 Z673 13),(R (R Z4826 u8 8) u72 72),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1543,Z6068,Z1543,Z1543⟩,⟨(R u52 Z2649 52),Z7077,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3375⟩,⟨⟨Z796,Z5052,Z796,Z796⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6500,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u119 (R Z2856 u103 103) 119),Z7280,(R u119 (R Z2856 u103 103) 119),(R u119 (R Z2856 u103 103) 119)⟩,Z3620⟩⟩,⟨⟨⟨Z177,Z4054,Z177,Z177⟩,⟨(R u119 Z1193 119),Z5377,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2209,Z6785,Z2209,Z2209⟩,⟨(R u121 Z3142 121),Z7784,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4744 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),Z5751,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2434 u103 103),Z6941,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3279⟩,⟨⟨Z689,(R (R Z4855 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1566 27),Z6134,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2665 52),Z7144,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3437⟩,⟨⟨(R Z825 u72 72),(R Z5090 u22 22),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6584,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u119 Z2889 119),Z7453,(R u119 Z2889 119),(R u119 Z2889 119)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z979 91),Z5165,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1902 101),(R (R Z6634 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2940 121),Z7487,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z300,Z4214,Z300,Z300⟩,⟨(R Z1252 u72 72),(R Z5439 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2348,Z6850,Z2348,Z2348⟩,⟨Z3194,Z7834,Z3194,Z3194⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1496 u77 77),Z5956,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2476,(R (R Z7009 u44 44) u108 108),Z2476,Z2476⟩,Z3307⟩,⟨⟨(R u13 Z726 13),(R (R Z4896 u8 8) u72 72),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1626,(R (R Z6208 u44 44) u108 108),Z1626,Z1626⟩,⟨(R (R Z2777 u22 22) u38 38),Z7229,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z5211 u22 22),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2054,(R (R Z6724 u44 44) u108 108),Z2054,Z2054⟩,⟨(R u121 Z2976 121),Z7675,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4366 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1354 u82 82),(R Z5487 u22 22),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R Z2376 u102 102),Z6875,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3210⟩,⟨⟨(R u13 Z625 13),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u13 Z625 13),(R u13 Z625 13)⟩,⟨(R Z1525 u22 22),Z6010,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2541,Z7044,Z2541,Z2541⟩,Z3327⟩,⟨⟨(R Z773 u77 77),Z4947,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1653,Z6348,Z1653,Z1653⟩,⟨(R u119 Z2833 119),Z7262,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4002 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5337,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2141 u34 34) u44 44),Z6752,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7724,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z497,Z4710,Z497,Z497⟩,⟨(R u91 Z1388 91),Z5715,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2412,Z6908,Z2412,Z2412⟩,Z3267⟩,⟨⟨(R u13 Z677 13),(R (R Z4834 u8 8) u72 72),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1547,(R (R Z6074 u44 44) u108 108),Z1547,Z1547⟩,⟨(R u52 Z2653 52),Z7110,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3382⟩,⟨⟨(R Z802 u8 8),Z5065,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6508 u44 44) u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u52 Z2870 52),Z7291,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3651⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4094,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1206,Z5399,Z1206,Z1206⟩,⟨(R Z2220 u108 108),Z6790,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3150 121),(R (R Z7797 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4751 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z5780,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2439,Z6974,Z2439,Z2439⟩,Z3283⟩,⟨⟨Z709,(R (R Z4863 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1580 91),(R (R Z6141 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2670 52),Z7149,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3446⟩,⟨⟨(R Z829 u72 72),(R Z5098 u22 22),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u52 Z1824 52),(R (R Z6602 u44 44) u108 108),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2899,Z7458,Z2899,Z2899⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u22 22),Z5123,(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R u98 Z1848 98),Z6610,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2915 57),Z7465,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4142,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5404,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u37 (R u13 Z2291 13) 37),Z6823,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,⟨Z3173,Z7805,Z3173,Z3173⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4759 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),Z5850,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2450,(R (R Z6985 u44 44) u108 108),Z2450,Z2450⟩,Z3293⟩,⟨⟨Z714,(R (R Z4884 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1591 91),Z6150,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7157 u44 44) u108 108),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,Z5180,Z995,Z995⟩,⟨(R u37 Z1962 37),(R (R Z6644 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2945 121),Z7654,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4254 u22 22),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5455 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2355 u38 38),Z6857,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3199⟩,⟨⟨Z603,(R (R Z4789 u8 8) u72 72),Z603,Z603⟩,⟨Z1503,Z5982,Z1503,Z1503⟩,⟨(R Z2484 u108 108),(R (R Z7016 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3313⟩,⟨⟨(R u13 Z740 13),(R (R Z4902 u8 8) u72 72),(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1641,Z6224,Z1641,Z1641⟩,⟨Z2784,Z7235,Z2784,Z2784⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3903,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R Z5314 u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6733,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2981 121),Z7700,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z465,Z4526,Z465,Z465⟩,⟨(R u27 Z1365 27),(R Z5504 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2382,Z6890,Z2382,Z2382⟩,(R u119 Z3239 119)⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1534,Z6031,Z1534,Z1534⟩,⟨(R u98 Z2584 98),Z7050,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3352⟩,⟨⟨Z780,Z5008,Z780,Z780⟩,⟨Z1658,(R (R Z6465 u44 44) u108 108),Z1658,Z1658⟩,⟨(R u119 Z2841 119),Z7269,(R u119 Z2841 119),(R u119 Z2841 119)⟩,Z3602⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4022 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1151 21),Z5366,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u98 Z2161 98),Z6758,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z3106 57),Z7773,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z507,(R (R Z4733 u8 8) u72 72),Z507,Z507⟩,⟨(R u91 Z1393 91),Z5737,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2421,Z6916,Z2421,Z2421⟩,Z3272⟩,⟨⟨Z682,(R (R Z4845 u8 8) u72 72),Z682,Z682⟩,⟨Z1552,Z6084,Z1552,Z1552⟩,⟨(R u52 Z2658 52),(R (R Z7121 u44 44) u108 108),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3390⟩,⟨⟨Z810,Z5077,Z810,Z810⟩,⟨Z1788,Z6532,Z1788,Z1788⟩,⟨Z2875,Z7429,Z2875,Z2875⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3763,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u27 Z941 27),Z5143,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z6618,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2932 121),(R (R Z7471 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4162,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1231,Z5412,Z1231,Z1231⟩,⟨(R u101 Z2313 101),(R (R Z6832 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,Z7816,Z3180,Z3180⟩⟩,⟨⟨Z565,(R (R (R Z4769 u8 8) u22 22) u72 72),Z565,Z565⟩,⟨Z1446,Z5854,Z1446,Z1446⟩,⟨Z2463,Z6991,Z2463,Z2463⟩,Z3300⟩,⟨⟨(R Z718 u77 77),(R (R Z4888 u8 8) u72 72),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u91 Z1598 91),Z6186,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7171,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3475⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3868,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u52 (R u18 Z1005 18) 52),Z5189,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z2011,Z6688,Z2011,Z2011⟩,⟨(R u57 Z2950 57),Z7661,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4326 u22 22),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u18 Z1318 18),(R Z5460 u22 22),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2361,(R (R Z6863 u44 44) u108 108),Z2361,Z2361⟩,Z3203⟩,⟨⟨(R Z613 u108 108),(R (R Z4793 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1510,Z5996,Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z7022,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3317⟩,⟨⟨Z758,(R Z4906 u22 22),Z758,Z758⟩,⟨Z1646,Z6319,Z1646,Z1646⟩,⟨Z2792,Z7243,Z2792,Z2792⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3983 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R Z5318 u22 22),Z1136,Z1136⟩,⟨(R u121 Z2096 121),Z6740,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7712 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z478,Z4550,Z478,Z478⟩,⟨(R u91 Z1380 91),Z5591,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,Z6895,Z2392,Z2392⟩,(R u119 Z3251 119)⟩,⟨⟨(R u13 (R Z644 u5 5) 13),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨Z1540,Z6058,Z1540,Z1540⟩,⟨(R u119 Z2639 119),Z7074,(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3359⟩,⟨⟨Z789,Z5047,Z789,Z789⟩,⟨(R u98 Z1752 98),Z6476,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u119 Z2850 119),(R (R Z7275 u44 44) u108 108),(R u119 Z2850 119),(R u119 Z2850 119)⟩,Z3615⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4042 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨Z2170,Z6781,Z2170,Z2170⟩,⟨(R u121 Z3136 121),(R (R Z7779 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z511,(R (R Z4738 u8 8) u72 72),Z511,Z511⟩,⟨(R u27 Z1398 27),Z5748,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2430 u103 103),Z6938,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3276⟩,⟨⟨Z686,(R (R Z4852 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1559 27),Z6110,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2662 52),Z7139,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3417⟩,⟨⟨Z819,Z5084,Z819,Z819⟩,⟨Z1801,(R (R Z6576 u44 44) u108 108),Z1801,Z1801⟩,⟨Z2879,Z7439,Z2879,Z2879⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z5152,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),Z6627,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2936 121),Z7478,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4202,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1249,(R Z5424 u22 22),Z1249,Z1249⟩,⟨Z2341,Z6838,Z2341,Z2341⟩,⟨Z3188,(R (R Z7824 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4777 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1477,Z5870,Z1477,Z1477⟩,⟨Z2470,Z7004,Z2470,Z2470⟩,Z3304⟩,⟨⟨(R Z722 u77 77),(R (R Z4892 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1620,Z6202,Z1620,Z1620⟩,⟨Z2764,(R (R Z7195 u44 44) u108 108),Z2764,Z2764⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u82 82),Z5205,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6719,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z7670 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R Z4354 u22 22),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨Z1345,(R Z5477 u22 22),Z1345,Z1345⟩,⟨Z2368,Z6869,Z2368,Z2368⟩,Z3207⟩,⟨⟨(R Z617 u108 108),(R (R Z4797 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1519,(R (R Z6004 u44 44) u108 108),Z1519,Z1519⟩,⟨(R u121 Z2529 121),Z7038,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3323⟩,⟨⟨Z770,Z4918,Z770,Z770⟩,⟨Z1650,Z6326,Z1650,Z1650⟩,⟨(R Z2802 u102 102),(R (R Z7258 u44 44) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3994 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z5325 u22 22),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u121 Z2109 121),Z6745,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7718,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z484,Z4662,Z484,Z484⟩,⟨(R u91 Z1384 91),Z5636,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,Z6902,Z2406,Z2406⟩,Z3264⟩,⟨⟨(R u13 Z674 13),(R (R Z4827 u8 8) u72 72),(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1544,Z6070,Z1544,Z1544⟩,⟨(R u52 Z2650 52),Z7079,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3376⟩,⟨⟨(R Z798 u8 8),Z5057,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6505 u44 44) u108 108),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u119 (R Z2857 u103 103) 119),Z7282,(R u119 (R Z2857 u103 103) 119),(R u119 (R Z2857 u103 103) 119)⟩,Z3642⟩⟩,⟨⟨⟨Z181,(R Z4062 u22 22),Z181,Z181⟩,⟨(R u119 Z1194 119),Z5378,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2214,(R (R Z6786 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 Z3143 121),Z7788,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4746 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1402 27),Z5775,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,Z6943,Z2435,Z2435⟩,Z3280⟩,⟨⟨Z690,(R (R Z4856 u8 8) u72 72),Z690,Z690⟩,⟨(R u27 Z1570 27),Z6136,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2666 52),(R (R Z7145 u44 44) u108 108),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3441⟩,⟨⟨Z826,(R Z5091 u22 22),Z826,Z826⟩,⟨(R (R Z1814 u97 97) u103 103),Z6590,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u119 Z2893 119),(R (R Z7454 u44 44) u108 108),(R u119 Z2893 119),(R u119 Z2893 119)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z980 91),Z5171,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),(R (R Z6636 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2941 121),Z7634,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4226,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1253 u72 72),(R Z5441 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2350 u38 38),Z6851,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3195,Z7836,Z3195,Z3195⟩⟩,⟨⟨Z592,(R (R Z4785 u8 8) u72 72),Z592,Z592⟩,⟨(R (R Z1498 u77 77) u85 85),Z5958,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2477,Z7010,Z2477,Z2477⟩,Z3309⟩,⟨⟨(R u13 Z728 13),(R (R Z4898 u8 8) u72 72),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1628,Z6209,Z1628,Z1628⟩,⟨(R (R Z2778 u22 22) u38 38),Z7230,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u116 116),(R Z5214 u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z2058 u102 102) u103 103),Z6725,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2977 121),Z7679,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4423,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1355 u82 82),(R Z5492 u22 22),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2377 u102 102),Z6877,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3211⟩,⟨⟨(R u13 Z628 13),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R Z1526 u22 22),Z6018,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u18 Z2548 18),Z7045,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3337⟩,⟨⟨(R Z774 u77 77),Z4948,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1654,Z6450,Z1654,Z1654⟩,⟨(R u119 Z2834 119),Z7264,(R u119 Z2834 119),(R u119 Z2834 119)⟩,Z3575⟩⟩,⟨⟨⟨Z139,(R (R Z4003 u8 8) u72 72),Z139,Z139⟩,⟨(R Z1147 u82 82),Z5341,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u98 Z2148 98),Z6753,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z3100 u116 116),Z7731,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z498,Z4714,Z498,Z498⟩,⟨(R u91 Z1389 91),Z5730,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,Z6909,Z2414,Z2414⟩,Z3268⟩,⟨⟨(R u13 Z678 13),(R (R Z4836 u8 8) u72 72),(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1548,(R (R Z6075 u44 44) u108 108),Z1548,Z1548⟩,⟨(R u52 Z2654 52),(R (R Z7111 u44 44) u108 108),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3384⟩,⟨⟨(R Z803 u8 8),Z5066,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1765,Z6510,Z1765,Z1765⟩,⟨(R u52 Z2871 52),Z7425,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3661⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4122,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1208,Z5400,Z1208,Z1208⟩,⟨(R Z2221 u108 108),Z6792,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3155,(R (R Z7798 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4752 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),Z5783,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R (R Z6975 u44 44) u108 108),Z2443,Z2443⟩,Z3284⟩,⟨⟨Z710,(R (R Z4864 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1584 91),(R (R Z6142 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2673 52),Z7151,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3447⟩,⟨⟨(R u65 Z872 65),(R Z5099 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1825,(R (R Z6603 u44 44) u108 108),Z1825,Z1825⟩,⟨Z2900,Z7460,Z2900,Z2900⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z5136,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨Z1851,Z6611,Z1851,Z1851⟩,⟨(R u57 Z2929 57),Z7467,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4146,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5405,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z2304 101),Z6824,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,Z7807,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4764 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),Z5851,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,Z6986,Z2451,Z2451⟩,Z3294⟩,⟨⟨Z715,(R (R Z4885 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1592 91),Z6158,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7160,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3470⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3861,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1001 18),Z5183,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1969 37),(R (R Z6650 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2946,Z7655,Z2946,Z2946⟩⟩,⟨⟨Z343,(R Z4314 u22 22),Z343,Z343⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5456 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2356,Z6858,Z2356,Z2356⟩,Z3200⟩,⟨⟨Z605,(R (R Z4790 u8 8) u72 72),Z605,Z605⟩,⟨Z1504,Z5984,Z1504,Z1504⟩,⟨Z2485,(R (R Z7017 u44 44) u108 108),Z2485,Z2485⟩,Z3314⟩,⟨⟨Z749,(R (R Z4903 u8 8) u72 72),Z749,Z749⟩,⟨Z1642,Z6314,Z1642,Z1642⟩,⟨Z2786,Z7239,Z2786,Z2786⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3974 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5315 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),Z6736,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2982 121),Z7702,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z471,Z4538,Z471,Z471⟩,⟨(R u27 Z1377 27),(R Z5506 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2383,Z6892,Z2383,Z2383⟩,Z3240⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1536,Z6032,Z1536,Z1536⟩,⟨(R (R Z2589 u82 82) u116 116),Z7052,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3353⟩,⟨⟨Z783,Z5042,Z783,Z783⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6466 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u119 Z2843 119),Z7271,(R u119 Z2843 119),(R u119 Z2843 119)⟩,Z3603⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4030 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1173 u55 55),Z5367,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2162,Z6759,Z2162,Z2162⟩,⟨(R u57 Z3112 57),Z7775,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z508,(R (R Z4734 u8 8) u72 72),Z508,Z508⟩,⟨Z1394,Z5740,Z1394,Z1394⟩,⟨Z2424,Z6934,Z2424,Z2424⟩,Z3273⟩,⟨⟨Z683,(R (R Z4847 u8 8) u72 72),Z683,Z683⟩,⟨Z1553,Z6090,Z1553,Z1553⟩,⟨(R u52 Z2659 52),Z7122,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3412⟩,⟨⟨Z813,Z5078,Z813,Z813⟩,⟨Z1791,Z6570,Z1791,Z1791⟩,⟨(R u52 Z2876 52),Z7435,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z5144,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),Z6619,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2933 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4178,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1238,Z5415,Z1238,Z1238⟩,⟨(R u101 Z2316 101),Z6833,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,(R (R Z7818 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z567,(R (R Z4771 u8 8) u72 72),Z567,Z567⟩,⟨(R u21 (R u13 Z1455 13) 21),Z5857,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨Z2464,Z7001,Z2464,Z2464⟩,Z3301⟩,⟨⟨(R Z719 u77 77),(R (R Z4889 u8 8) u72 72),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1606,Z6190,Z1606,Z1606⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7191,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z1008 52),Z5191,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2019,Z6713,Z2019,Z2019⟩,⟨(R u57 Z2951 57),Z7664,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4334 u22 22),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u18 Z1324 18),(R Z5461 u22 22),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2362,(R (R Z6864 u44 44) u108 108),Z2362,Z2362⟩,Z3204⟩,⟨⟨(R Z614 u108 108),(R (R Z4794 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1512,Z5998,Z1512,Z1512⟩,⟨(R u121 Z2519 121),Z7026,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3319⟩,⟨⟨Z759,Z4908,Z759,Z759⟩,⟨Z1647,Z6320,Z1647,Z1647⟩,⟨Z2794,Z7245,Z2794,Z2794⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,(R Z5320 u22 22),Z1137,Z1137⟩,⟨(R u121 Z2100 121),(R (R Z6741 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7713 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z479,Z4594,Z479,Z479⟩,⟨(R u91 Z1381 91),Z5596,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z6896,Z2401,Z2401⟩,(R u119 Z3252 119)⟩,⟨⟨Z671,(R (R (R Z4812 u8 8) u22 22) u72 72),Z671,Z671⟩,⟨Z1541,Z6060,Z1541,Z1541⟩,⟨(R Z2644 u116 116),(R (R Z7075 u44 44) u108 108),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3372⟩,⟨⟨Z790,Z5048,Z790,Z790⟩,⟨(R u98 Z1753 98),Z6482,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u119 (R Z2853 u103 103) 119),(R (R Z7277 u44 44) u108 108),(R u119 (R Z2853 u103 103) 119),(R u119 (R Z2853 u103 103) 119)⟩,Z3616⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4046 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u119 Z1183 119),Z5372,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R Z2193 u44 44),Z6782,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3137 121),(R (R Z7781 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z512,(R (R Z4740 u8 8) u72 72),Z512,Z512⟩,⟨(R u27 Z1399 27),Z5749,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2432 u103 103),(R (R Z6939 u44 44) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3277⟩,⟨⟨Z687,(R (R Z4853 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1560 27),Z6112,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2663 52),Z7140,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3432⟩,⟨⟨Z822,Z5085,Z822,Z822⟩,⟨Z1811,Z6578,Z1811,Z1811⟩,⟨(R u119 Z2887 119),Z7441,(R u119 Z2887 119),(R u119 Z2887 119)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z5153,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6628,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2937 121),Z7480,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4206,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1250 u72 72),(R Z5431 u22 22),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2342,Z6848,Z2342,Z2342⟩,⟨Z3192,(R (R Z7826 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4780 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1494 u77 77) u85 85),Z5871,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2471,Z7006,Z2471,Z2471⟩,Z3305⟩,⟨⟨Z723,(R (R Z4894 u8 8) u72 72),Z723,Z723⟩,⟨Z1621,Z6204,Z1621,Z1621⟩,⟨(R Z2774 u38 38),Z7196,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3880,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5206,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6722,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2974 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R Z4358 u22 22),(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1349,(R Z5481 u22 22),Z1349,Z1349⟩,⟨Z2371,Z6871,Z2371,Z2371⟩,Z3208⟩,⟨⟨(R u13 Z621 13),(R (R Z4798 u8 8) u72 72),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R Z1521 u22 22),Z6006,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2532 121),Z7041,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3325⟩,⟨⟨(R Z771 u77 77),(R Z4937 u22 22),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1651,Z6338,Z1651,Z1651⟩,⟨(R Z2803 u102 102),Z7259,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3998 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5328,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2112 u97 97),Z6747,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z3052,Z7720,Z3052,Z3052⟩⟩,⟨⟨Z492,Z4666,Z492,Z492⟩,⟨(R u91 Z1385 91),Z5656,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2409,Z6905,Z2409,Z2409⟩,Z3265⟩,⟨⟨(R u13 Z675 13),(R (R Z4831 u8 8) u72 72),(R u13 Z675 13),(R u13 Z675 13)⟩,⟨Z1545,Z6072,Z1545,Z1545⟩,⟨(R u52 Z2651 52),Z7081,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3378⟩,⟨⟨(R Z799 u8 8),(R Z5058 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6506 u44 44) u108 108),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u119 (R Z2858 u103 103) 119),Z7284,(R u119 (R Z2858 u103 103) 119),(R u119 (R Z2858 u103 103) 119)⟩,Z3644⟩⟩,⟨⟨⟨Z187,Z4078,Z187,Z187⟩,⟨(R Z1195 u85 85),Z5379,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2217 u108 108),Z6787,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z3144 121),Z7790,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4747 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z5776,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,Z6945,Z2437,Z2437⟩,Z3281⟩,⟨⟨Z691,(R (R Z4857 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1571 27),Z6138,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2667 52),Z7146,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3443⟩,⟨⟨(R Z827 u72 72),(R Z5092 u22 22),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6598,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u119 Z2894 119),Z7455,(R u119 Z2894 119),(R u119 Z2894 119)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3835,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z982 91),Z5177,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R Z6641 u44 44) u108 108),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2942 121),(R (R Z7636 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4242,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5443 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2351 u38 38),Z6853,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3196,Z7847,Z3196,Z3196⟩⟩,⟨⟨Z593,(R (R Z4786 u8 8) u72 72),Z593,Z593⟩,⟨(R (R Z1499 u77 77) u85 85),Z5962,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2481,Z7011,Z2481,Z2481⟩,Z3310⟩,⟨⟨Z733,(R (R Z4899 u8 8) u72 72),Z733,Z733⟩,⟨Z1629,Z6210,Z1629,Z1629⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7231 u44 44) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3888,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z5215 u22 22),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6726,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2978 121),Z7697,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z455 u77 77),Z4498,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1356,(R Z5493 u22 22),Z1356,Z1356⟩,⟨(R Z2379 u102 102),Z6882,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u13 Z630 13),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u13 Z630 13),(R u13 Z630 13)⟩,⟨Z1527,Z6026,Z1527,Z1527⟩,⟨(R u52 Z2552 52),(R (R Z7046 u44 44) u108 108),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3339⟩,⟨⟨(R Z776 u77 77),(R Z4962 u22 22),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1655,Z6460,Z1655,Z1655⟩,⟨(R u119 Z2836 119),(R (R Z7265 u44 44) u108 108),(R u119 Z2836 119),(R u119 Z2836 119)⟩,Z3578⟩⟩,⟨⟨⟨Z141,(R (R Z4006 u8 8) u72 72),Z141,Z141⟩,⟨Z1148,Z5345,Z1148,Z1148⟩,⟨Z2150,Z6755,Z2150,Z2150⟩,⟨(R Z3101 u108 108),(R (R Z7769 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z501,Z4722,Z501,Z501⟩,⟨(R u91 Z1390 91),Z5734,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R (R Z6910 u44 44) u108 108),Z2415,Z2415⟩,Z3269⟩,⟨⟨(R u13 Z679 13),(R (R Z4838 u8 8) u72 72),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1549,(R (R Z6076 u44 44) u108 108),Z1549,Z1549⟩,⟨(R u52 Z2655 52),Z7112,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3385⟩,⟨⟨Z804,Z5072,Z804,Z804⟩,⟨Z1770,Z6511,Z1770,Z1770⟩,⟨(R u52 Z2872 52),Z7426,(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3663⟩⟩,⟨⟨⟨Z191,(R Z4130 u22 22),Z191,Z191⟩,⟨Z1210,Z5401,Z1210,Z1210⟩,⟨Z2276,Z6820,Z2276,Z2276⟩,⟨Z3158,(R (R Z7800 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),Z5847,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,Z6976,Z2444,Z2444⟩,Z3288⟩,⟨⟨Z711,(R (R Z4865 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1585 91),(R (R Z6143 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2700,(R (R Z7152 u44 44) u108 108),Z2700,Z2700⟩,Z3449⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z5100 u22 22),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u52 Z1828 52),(R (R Z6604 u44 44) u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2901,(R (R Z7461 u44 44) u108 108),Z2901,Z2901⟩,Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34745 ok34745)
