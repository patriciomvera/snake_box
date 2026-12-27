import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s38037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956250849) (lf 8191048001141289992206) (lf 57349)) (node (lf 2751782921) (lf 1035935128222482476) (lf 2751782921) (lf 2751782921)) (node (lf 127008023044231) (lf 7084387480700872769566) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 846775145766289422) (lf 1908841) (lf 1908841))) (node (node (lf 13490004101) (lf 3309873) (lf 140747824168986) (lf 13490004101)) (node (lf 130854635823270) (lf 963886881576763476) (lf 130854635823270) (lf 130854635823270)) (node (lf 51132995625029) (lf 6862999537914772619308) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135037413930598572) (lf 120958292295748) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12349284502) (lf 3424615) (lf 1044919782925172762) (lf 12349284502)) (node (lf 8120639513) (lf 9371720692151699734552) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 1080969475765305396) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114389) (lf 693629113969360904) (lf 16712114389) (lf 16712114389))) (node (node (lf 6509813789) (lf 1144021517937393688) (lf 1153030364848504900) (lf 6509813789)) (node (lf 103915996946589) (lf 8264925057125391384604) (lf 103915996946589) (lf 103915996946589)) (node (lf 1056865) (lf 9150593984532266614870) (lf 1056865) (lf 1056865)) (node (lf 139105067049149) (lf 129751768203276) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1138823) (lf 3178761) (lf 7305757407988951777294) (lf 1138823)) (node (lf 1044936279962468516) (lf 1144021519413788718) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876635) (lf 6862963506918730334248) (lf 876635) (lf 876635)) (node (lf 136905372803301) (lf 655411) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11611119757) (lf 3522875) (lf 129754989428796) (lf 11611119757)) (node (lf 417827) (lf 1035951072684589152) (lf 417827) (lf 417827)) (node (lf 122609976533143) (lf 9371810775139363586092) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735727) (lf 1112510067527876678) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120407194820755) (lf 3482023) (lf 8781650062872800903194) (lf 120407194820755)) (node (lf 8254873627) (lf 1008916277895102488) (lf 8254873627) (lf 8254873627)) (node (lf 53332690001951) (lf 9298167921729048674362) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023655) (lf 8191201120230085984264) (lf 2023655) (lf 2023655))) (node (node (lf 811043) (lf 1116978478823964700) (lf 1071986461069115460) (lf 811043)) (node (lf 8523341883) (lf 900825489059872796) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520133) (lf 806234502379896840) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872510601273245884) (lf 846753700323491852) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 8781541969884674048014) (lf 4630618117)) (node (lf 892973) (lf 1008908580441292858) (lf 892973) (lf 892973)) (node (lf 5436465167) (lf 8486340035802906968104) (lf 5436465167) (lf 5436465167)) (node (lf 7315742819) (lf 98416626106394) (lf 7315742819) (lf 7315742819))) (node (node (lf 9530605704) (lf 3293511) (lf 130855172161606) (lf 9530605704)) (node (lf 1098981675520925874) (lf 1117019164512288870) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549291054145634328) (lf 9298276000423524368428) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 140753663525096) (lf 999920075568562268) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 51131384569869) (lf 3391869) (lf 9445624768634053771300) (lf 51131384569869)) (node (lf 68723570860085) (lf 1117024659184746520) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 1080989267780206656) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615675) (lf 9445624753240890982408) (lf 8389615675) (lf 8389615675))) (node (node (lf 99517145063587) (lf 1135014319085289502) (lf 9445732873716808532038) (lf 99517145063587)) (node (lf 4362575929) (lf 9298113862040845713436) (lf 4362575929) (lf 4362575929)) (node (lf 130307766132963) (lf 12013633548) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881518900173848766) (lf 8707754992490189996044) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 8707908115977032499214) (lf 10134560903)) (node (lf 130304812884109) (lf 1116998270033264704) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 1080987067146305576) (lf 184724396580942) (lf 184724396580942)) (node (lf 59930565189677) (lf 999889285216452644) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10268893331) (lf 3195229) (lf 129757942218856) (lf 10268893331)) (node (lf 1564823) (lf 8264843990133075312664) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 1144024268192858158) (lf 14967070931) (lf 14967070931)) (node (lf 1859795) (lf 639585919246123016) (lf 1859795) (lf 1859795))) (node (node (lf 4228112399) (lf 878294296514854936) (lf 1044938474622844988) (lf 4228112399)) (node (lf 95509714830349899516968988) (lf 9150341751067296202780) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 131956429357152) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492573) (lf 639588117464072204) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8412526037914533249156) (lf 131954482937896) (lf 1153051255569743952) (lf 8412526037914533249156)) (node (lf 811075) (lf 9298275991627431346204) (lf 811075) (lf 811075)) (node (lf 61029808136231) (lf 98415686582284) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002361) (lf 84671925010446) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 155655) (lf 9482770506747171700960) (lf 9445426598155821203470) (lf 155655)) (node (lf 57727112224777) (lf 1144021519279570988) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 8486340030305348829214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 891811142040076302) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 110512261243017) (lf 3424565) (lf 11006509092) (lf 110512261243017)) (node (lf 3154485289) (lf 131955624009812) (lf 3154485289) (lf 3154485289)) (node (lf 134155184283858) (lf 9150395803058917769260) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826438291535) (lf 122057803939908) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 3309929) (lf 8191246166121964421146) (lf 1269787)) (node (lf 12416622745) (lf 7896017195049270280216) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 1144024268595511348) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549813) (lf 8191047997842755108872) (lf 16980549813) (lf 16980549813))) (node (node (lf 4362313753) (lf 878297595318222876) (lf 129749620490308) (lf 4362313753)) (node (lf 7084401006900703232156) (lf 6862999529118679597084) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101313244) (lf 1135039062526099552) (lf 15101313244) (lf 15101313244)) (node (lf 141304224653533) (lf 693631312992616460) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3293449) (lf 78070694838286) (lf 1204363)) (node (lf 3959808045) (lf 954870335466537012) (lf 3959808045) (lf 3959808045)) (node (lf 1925327) (lf 1080958479843557416) (lf 1925327) (lf 1925327)) (node (lf 136904835899561) (lf 14765416540) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1215997190170861574) (lf 3309885) (lf 655428) (lf 1215997190170861574)) (node (lf 1466531) (lf 1117015862219309152) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 1035937877001551916) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762366017710) (lf 1044943977214443590) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618171440365453450) (lf 3473779) (lf 7305757420083579682852) (lf 8043618171440365453450)) (node (lf 855787295844221082) (lf 7896161310237346398232) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418591) (lf 1008916280579457088) (lf 69825364418591) (lf 69825364418591)) (node (lf 113643749955258445950943288) (lf 74772159954952) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1017911383462019235) (lf 878294296917508126) (lf 1044943972181082182) (lf 1017911383462019235)) (node (lf 12953575611) (lf 8486367050803601473564) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971941) (lf 74774777200648) (lf 59930430971941) (lf 59930430971941)) (node (lf 115457138711704186634747966) (lf 891789696731480076) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074117765) (lf 3162395) (lf 1044913185855504398) (lf 11074117765)) (node (lf 7315234829) (lf 1116994971498381370) (lf 7315234829) (lf 7315234829)) (node (lf 7449862223) (lf 1080969474959999016) (lf 7449862223) (lf 7449862223)) (node (lf 8255299691) (lf 1112519960179884058) (lf 8255299691) (lf 8255299691))) (node (node (lf 1147016) (lf 3260747) (lf 15570108496) (lf 1147016)) (node (lf 417831) (lf 136355549569144) (lf 417831) (lf 417831)) (node (lf 6241869907) (lf 7084360467899201519662) (lf 6241869907) (lf 6241869907)) (node (lf 1007667) (lf 1071978769118249054) (lf 1007667) (lf 1007667))) (node (node (lf 121508719730843) (lf 3539325) (lf 1071946878650286116) (lf 121508719730843)) (node (lf 35738221977645) (lf 7895918118056491204636) (lf 35738221977645) (lf 35738221977645)) (node (lf 122609976598687) (lf 1144046259633373248) (lf 122609976598687) (lf 122609976598687)) (node (lf 16980599019) (lf 1152996279988125704) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229436579) (lf 878297596123529256) (lf 9445804931310846591046) (lf 125906229436579)) (node (lf 1056833) (lf 8486511165991677591580) (lf 1056833) (lf 1056833)) (node (lf 130307766132901) (lf 738667308125552652) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841377) (lf 999876089399083020) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 9445795893325266255886) (lf 11208351879)) (node (lf 129754989961356) (lf 1144019867797536832) (lf 129754989961356) (lf 129754989961356)) (node (lf 5839167571) (lf 1080989266169593896) (lf 5839167571) (lf 5839167571)) (node (lf 1639378441399468076) (lf 103358656905267) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14429642899) (lf 3342685) (lf 6936714446720102334490) (lf 14429642899)) (node (lf 2023575) (lf 6862900447727854010392) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 9298167915131978907694) (lf 16846119067) (lf 16846119067)) (node (lf 2007157) (lf 90169080578056) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 837753102903230488) (lf 8191246184813662093372) (lf 105014032031887)) (node (lf 103916399665325) (lf 6862963500321660567580) (lf 103916399665325) (lf 103916399665325)) (node (lf 794719) (lf 131956697792612) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 8559928838321111941132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3154452519) (lf 878297596391964716) (lf 9445732885811436437596) (lf 3154452519)) (node (lf 55531042021381) (lf 6862945487022662680606) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777123) (lf 1112511163147206668) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969585) (lf 108861181181966) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 548883) (lf 9482770504547611443392) (lf 738668409583337486) (lf 548883)) (node (lf 92919941079177) (lf 963877534318641198) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490503816) (lf 1144024267119116318) (lf 13490503816) (lf 13490503816)) (node (lf 1621361843598295080) (lf 1062947927880466446) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1269899) (lf 3408183) (lf 129753378816036) (lf 1269899)) (node (lf 1369129474180087848) (lf 1008923977362178134) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1761367) (lf 8264979109117012951084) (lf 1761367) (lf 1761367)) (node (lf 13503584176538449985582) (lf 129754385449028) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 32437673615379) (lf 3260781) (lf 990876586591518746) (lf 32437673615379)) (node (lf 16711688377) (lf 8486340027006813945880) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 9298023806540972556346) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298276040562678857908) (lf 738665110243147784) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1297071879068287000) (lf 109964250284060) (lf 1044956066809086020) (lf 1297071879068287000)) (node (lf 9298010295745849426076) (lf 1080962877084827676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 9372081019704308629600) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527037) (lf 738667309266403340) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1062927584633323534) (lf 1597587)) (node (lf 1342130966160048162) (lf 1035935128759353396) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925339) (lf 6862999535715749363752) (lf 1925339) (lf 1925339)) (node (lf 132506789159081) (lf 15972884590) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593105864873598982) (lf 3195205) (lf 15838576708) (lf 9961593105864873598982)) (node (lf 93091568025198314593337380) (lf 1144037459983581280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167513) (lf 8412724198492798189612) (lf 5839167513) (lf 5839167513)) (node (lf 9372022478413690945710) (lf 1153030368271532102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 4093878299) (lf 3408249) (lf 90165322743844) (lf 4093878299)) (node (lf 1126004372998078618) (lf 8265105198911463276568) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 1144024269400817728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284712) (lf 1062924286098440200) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29140078370853) (lf 878307491057238046) (lf 8191345269503022563398) (lf 29140078370853)) (node (lf 12819325103) (lf 954873082634993692) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918501) (lf 135798813491208) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304358985951) (lf 1044912086343778316) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 8191345238716696985614) (lf 2617319431)) (node (lf 4094009357) (lf 954870336271843392) (lf 4094009357) (lf 4094009357)) (node (lf 16040714439) (lf 1008916278968844328) (lf 16040714439) (lf 16040714439)) (node (lf 16040960235) (lf 135800692441124) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3211601) (lf 122060555403356) (lf 14161207443)) (node (lf 1564857) (lf 1135043458626453624) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 8486340039101441851438) (lf 8255168603) (lf 8255168603)) (node (lf 2007267) (lf 1153052358504087662) (lf 2007267) (lf 2007267))) (node (node (lf 120958896808090) (lf 3441023) (lf 8781641061171104284708) (lf 120958896808090)) (node (lf 68723839311917) (lf 6346436651858344083484) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 1008922878186094676) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816731) (lf 8781641045777941495816) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229469349) (lf 109964250382376) (lf 1071977664975962192) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 9371954881531346681884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1062977070778040484) (lf 76970377764876) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70927023611969) (lf 1152998479011381260) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1122313) (lf 3244331) (lf 10335322138) (lf 1122313)) (node (lf 516143) (lf 123158725681248) (lf 516143) (lf 516143)) (node (lf 14698586323) (lf 9298275998224501112872) (lf 14698586323) (lf 14698586323)) (node (lf 139104127639725) (lf 108856349327411) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1253401) (lf 3277151) (lf 8117306067439661121562) (lf 1253401)) (node (lf 3825639465) (lf 900812294651707416) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 7084387492795500675124) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389566565) (lf 9127460872) (lf 8389566565) (lf 8389566565))) (node (node (lf 855771350710796430) (lf 954870333587488792) (lf 8560280145480326545468) (lf 855771350710796430)) (node (lf 139100906021037) (lf 8412490002516081475612) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321745) (lf 136355549610104) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672121417788) (lf 90169349013516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745435815) (lf 878307491996762156) (lf 8781695136252470034526) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 7084324430306089467934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608413863) (lf 1071933684510515212) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358904001) (lf 127552879132686) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 8707601871202370748430) (lf 1138821)) (node (lf 128105521160357) (lf 131953073414190) (lf 128105521160357) (lf 128105521160357)) (node (lf 15570903176) (lf 1080987066475216926) (lf 15570903176) (lf 15570903176)) (node (lf 136905372803303) (lf 557107) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 147337511141389) (lf 3309881) (lf 12617121852) (lf 147337511141389)) (node (lf 167130062766120) (lf 1117010368419266646) (lf 167130062766120) (lf 167130062766120)) (node (lf 52232641372183) (lf 8265006130714777223212) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192090799) (lf 140749501890628) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404369013426501156891) (lf 3211631) (lf 1071941381092147226) (lf 10404369013426501156891)) (node (lf 9150449853405299277976) (lf 8265006119719660945432) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135028616763703452) (lf 8265105217603160948794) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974951) (lf 9445471630853560107016) (lf 974951) (lf 974951))) (node (node (lf 1297089473536032792) (lf 1008913529384468508) (lf 1044957166320730180) (lf 1297089473536032792)) (node (lf 4362592287) (lf 8264979100320919928860) (lf 4362592287) (lf 4362592287)) (node (lf 15772442787) (lf 135799081689100) (lf 15772442787) (lf 15772442787)) (node (lf 9445872513900345131196) (lf 8191093036038052151308) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 872488965) (lf 3162383) (lf 8117459183229922230286) (lf 872488965)) (node (lf 1417261) (lf 1144021519816441908) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7084387486198430908456) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 846775146571595802) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11745353871) (lf 3342661) (lf 120959567364166) (lf 11745353871)) (node (lf 134702591025317) (lf 1117018065000661092) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967253) (lf 9298167914032467279916) (lf 8120967253) (lf 8120967253)) (node (lf 141303419347177) (lf 135804584968272) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 51131384569883) (lf 3539321) (lf 1071946878650187812) (lf 51131384569883)) (node (lf 35738222026781) (lf 8486511163792654336024) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862871) (lf 1080987068756918336) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315186360) (lf 8191246156226359771144) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88255274414894044227608610) (lf 1026927928028200990) (lf 9445723866517553774662) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 1117002669220626460) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 1112516660436992008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140203773386943) (lf 891789697402585100) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764852231) (lf 3293473) (lf 9445723835731228196878) (lf 4764852231)) (node (lf 59927477723149) (lf 1026927930309902400) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714383) (lf 1144024267790204968) (lf 16040714383) (lf 16040714383)) (node (lf 16846282987) (lf 135800692539428) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3342673) (lf 140752253354076) (lf 2080579607)) (node (lf 1564851) (lf 5829873772398985314328) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 8412580084404233699374) (lf 14967087323) (lf 14967087323)) (node (lf 2023635) (lf 9445363544462503018504) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 3309953) (lf 9445732855025110859812) (lf 1302559)) (node (lf 68723570810909) (lf 8264898035527627112476) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371950412022486253726) (lf 1008923977697722454) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9372081034554964132026) (lf 9445732839631948070920) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229436549) (lf 1008898681950724136) (lf 1071978764487606352) (lf 125906229436549)) (node (lf 1597507) (lf 9298185919634883772444) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 891789696731340812) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 8781650055176219508748) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1188972293469052932) (lf 3178801) (lf 122056126218266) (lf 1188972293469052932)) (node (lf 7449468943) (lf 16107765955) (lf 7449468943) (lf 7449468943)) (node (lf 14698569875) (lf 900815594528817196) (lf 14698569875) (lf 14698569875)) (node (lf 139104127590573) (lf 12013142084) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 204809) (lf 3457381) (lf 891797393312874522) (lf 204809)) (node (lf 4362543129) (lf 7822194189957278826520) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 9150422829054728552500) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564533) (lf 129751499767816) (lf 7852564533) (lf 7852564533))) (node (node (lf 999903581552427150) (lf 1035935126880305176) (lf 990900775847247940) (lf 999903581552427150)) (node (lf 139101174472885) (lf 9371720694350722990108) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321745) (lf 8265105231896812109908) (lf 6510321745) (lf 6510321745)) (node (lf 141304224768221) (lf 9395896332) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15503581351) (lf 963877534184423468) (lf 15503581351) (lf 15503581351)) (node (lf 12027664488512300269574) (lf 6862999530218191224862) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 1153057303689166860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751809) (lf 6051225688587089690638) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155653) (lf 141303956250817) (lf 8559982882616152113166) (lf 155653)) (node (lf 3825541157) (lf 131954482970668) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093634) (lf 900822190659158046) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500755045) (lf 78069889392654) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11342651529) (lf 3326257) (lf 103365099356196) (lf 11342651529)) (node (lf 130853629116558) (lf 1008922877850550356) (lf 130853629116558) (lf 130853629116558)) (node (lf 6241820741) (lf 7084360466799689891884) (lf 6241820741) (lf 6241820741)) (node (lf 1135039063399366828) (lf 120954265763908) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 101165338640520) (lf 3457383) (lf 1071941381092048922) (lf 101165338640520)) (node (lf 94300641436780481642561560) (lf 6862972505321892069400) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12839492374438441811996) (lf 9298023803242437673012) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114357) (lf 7305604282303086018568) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362330137) (lf 878288799225069596) (lf 120952453726276) (lf 4362330137)) (node (lf 139100905971885) (lf 1080959578549895196) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838161) (lf 1080989269927690336) (lf 8657838161) (lf 8657838161)) (node (lf 141304224719085) (lf 130851279847436) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1204359) (lf 3211529) (lf 8117414147233648443406) (lf 1204359)) (node (lf 1044928033423917192) (lf 878304193998700596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1486246157188972610) (lf 7084324435803647606824) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132506789388489) (lf 1466448) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049477) (lf 3178813) (lf 130854501072956) (lf 95118293049477)) (node (lf 417811) (lf 131956428857440) (lf 417811) (lf 417811)) (node (lf 1108007568553951430) (lf 963880282963492908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507191861423) (lf 999907975236206643) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6862900449933387776138) (lf 3359091) (lf 8781695098869074690074) (lf 6862900449933387776138)) (node (lf 94905178124558541550665754) (lf 131954818351128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701855) (lf 9150620990736868098106) (lf 69825498701855) (lf 69825498701855)) (node (lf 2023639) (lf 8560136001704948105224) (lf 2023639) (lf 2023639))) (node (node (lf 11208532131) (lf 1116999920441557020) (lf 1153051255569743940) (lf 11208532131)) (node (lf 4228243487) (lf 7822284264148849655836) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520101) (lf 846775145363636232) (lf 59930162520101) (lf 59930162520101)) (node (lf 2089087) (lf 7305757406889440149516) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3326223) (lf 9445624756539425865742) (lf 4630814725)) (node (lf 4094009381) (lf 1008913531397734458) (lf 4094009381) (lf 4094009381)) (node (lf 6375989319) (lf 1080966176425066536) (lf 6375989319) (lf 6375989319)) (node (lf 8255283307) (lf 84670381948954) (lf 8255283307) (lf 8255283307))) (node (node (lf 9530605704) (lf 3342663) (lf 140750776959046) (lf 9530605704)) (node (lf 1098979476296319140) (lf 1135033563021803622) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956256280) (lf 9372062976718496792620) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1007733) (lf 1062970470351863900) (lf 1007733) (lf 1007733))) (node (node (lf 10478164998020038606860) (lf 3416479) (lf 990882084149657636) (lf 10478164998020038606860)) (node (lf 33539064438813) (lf 6346391615862070296604) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245099679) (lf 9298194946625347829824) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523833435) (lf 990866690986868744) (lf 8523833435) (lf 8523833435))) (node (node (lf 125905424130211) (lf 1144021518340046878) (lf 9445777909713082318918) (lf 125905424130211)) (node (lf 532541) (lf 8265105201110486532124) (lf 532541) (lf 532541)) (node (lf 128108474425509) (lf 9396215820) (lf 128108474425509) (lf 128108474425509)) (node (lf 9408965512754617893054) (lf 8781541968785162420236) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 8781695092272004923406) (lf 11208302727)) (node (lf 103365704188044) (lf 1116999922857476160) (lf 103365704188044) (lf 103365704188044)) (node (lf 184724396580942) (lf 9150593959243499175976) (lf 184724396580942) (lf 184724396580942)) (node (lf 68726792429613) (lf 1062947929356861476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 3244381) (lf 130857453863016) (lf 10671562903)) (node (lf 2023615) (lf 1080949682676662296) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 1080980470479093806) (lf 16846151899) (lf 16846151899)) (node (lf 1859763) (lf 8117206978352254140424) (lf 1859763) (lf 1859763))) (node (node (lf 6375596047) (lf 878296495538143256) (lf 1071960072789721148) (lf 6375596047)) (node (lf 106115557187765) (lf 9297915703657241051164) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338141) (lf 1117015866312949856) (lf 6510338141) (lf 6510338141)) (node (lf 70926889492541) (lf 7305550241306580729868) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8412526040113556504708) (lf 1116999921246863400) (lf 1153052355081388112) (lf 8412526040113556504708)) (node (lf 1630403) (lf 9372062967922403770396) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 135799081926668) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002353) (lf 90169483231246) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 286727) (lf 9482770506747171700928) (lf 6936714440123032567822) (lf 286727)) (node (lf 3825541129) (lf 878304193596047406) (lf 3825541129) (lf 3825541129)) (node (lf 8486466157489704943750) (lf 9150422816960100646942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598311524) (lf 1112497969141694478) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7379454317793297612932) (lf 3473717) (lf 120957285662756) (lf 7379454317793297612932)) (node (lf 4362461229) (lf 1117009268907638868) (lf 4362461229) (lf 4362461229)) (node (lf 16376307922) (lf 9297969755648862617644) (lf 16376307922) (lf 16376307922)) (node (lf 69826438291503) (lf 135804584968260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 32437673631771) (lf 3178861) (lf 8560181047596826542106) (lf 32437673631771)) (node (lf 16711622837) (lf 900822190256504856) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 9298167918430513791028) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547861) (lf 8559982879317617229832) (lf 16443547861) (lf 16443547861))) (node (node (lf 6509797401) (lf 878300893853155356) (lf 130849266335812) (lf 6509797401)) (node (lf 9298023808194401697964) (lf 7084360458003596869660) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140752589668572) (lf 1144046261780856928) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224653501) (lf 693631313797922828) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3326217) (lf 990869989521653774) (lf 1335435)) (node (lf 7181033517) (lf 963877534721294388) (lf 7181033517) (lf 7181033517)) (node (lf 1695883) (lf 6862972514117985091624) (lf 1695883) (lf 1695883)) (node (lf 128108474212521) (lf 15839158380) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1216014782356905990) (lf 3350935) (lf 14764703812) (lf 1216014782356905990)) (node (lf 1466515) (lf 1117015865977405536) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 131954818514988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8855513644349823500462) (lf 1112516664597741638) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618172539877081226) (lf 3539315) (lf 8117414159328276348964) (lf 8043618172539877081226)) (node (lf 1126004373065261234) (lf 8265096191712208519192) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364353055) (lf 131954818678848) (lf 69825364353055) (lf 69825364353055)) (node (lf 141303956283625) (lf 990866690986770440) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351717) (lf 878296495940796446) (lf 1062958370958999622) (lf 1351717)) (node (lf 12953575599) (lf 1080969474154692636) (lf 12953575599) (lf 12953575599)) (node (lf 64328477483077) (lf 891811141637423112) (lf 64328477483077) (lf 64328477483077)) (node (lf 115457138711704186634616894) (lf 76971183210508) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1105927) (lf 3195163) (lf 1062927584633421838) (lf 1105927)) (node (lf 4094009381) (lf 1116999922454822970) (lf 4094009381) (lf 4094009381)) (node (lf 6375989263) (lf 9150449844055423057960) (lf 6375989263) (lf 6375989263)) (node (lf 909419) (lf 846775147242684452) (lf 909419) (lf 909419))) (node (node (lf 1812127763) (lf 3293515) (lf 15838576720) (lf 1812127763)) (node (lf 516135) (lf 138554572824700) (lf 516135) (lf 516135)) (node (lf 8255152219) (lf 1080962878292787246) (lf 8255152219) (lf 8255152219)) (node (lf 111830139851395718072385586) (lf 1153049059969204328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121508719730829) (lf 3359103) (lf 1153011673150914596) (lf 121508719730829)) (node (lf 35738221977629) (lf 8264852999531353325596) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 9298276011418640646208) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 8191345235418162102280) (lf 16980599003) (lf 16980599003))) (node (node (lf 99517413531813) (lf 878300894658461736) (lf 999920069864292432) (lf 99517413531813)) (node (lf 141300197728441) (lf 1080987066340999196) (lf 141300197728441) (lf 141300197728441)) (node (lf 134705812644005) (lf 806234502648332300) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023841345) (lf 1044912086343876620) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 9445804900524521013262) (lf 13355835527)) (node (lf 1062952877763625100) (lf 1144021520621748288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6107603027) (lf 1080990365681238056) (lf 6107603027) (lf 6107603027)) (node (lf 132507057873125) (lf 103366106054716) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429708439) (lf 3162463) (lf 738675005847797786) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 6346436649659320827928) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 9371954891426951331886) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389599349) (lf 103363220307976) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076303) (lf 878304192119652376) (lf 8560181066288524214332) (lf 122606218076303)) (node (lf 103916399665309) (lf 7084324429206577840156) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 1144039663100477540) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419804) (lf 8707502790911056789516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6912548903) (lf 878300894926897196) (lf 8707908158857985982556) (lf 6912548903)) (node (lf 1459221260487139394) (lf 8264898036627138740254) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608643271) (lf 1044912086343639052) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969569) (lf 9530114062) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 548899) (lf 9482761497348356702400) (lf 8117306060842591354894) (lf 548899)) (node (lf 128104447402149) (lf 1008913530592428078) (lf 128104447402149) (lf 128104447402149)) (node (lf 127556839325832) (lf 1080981568916996126) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835916005) (lf 11006271524) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3424567) (lf 130852890460196) (lf 1155085)) (node (lf 1369129474180087848) (lf 1026938375871692886) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6376054855) (lf 9150422824656682041388) (lf 6376054855) (lf 6376054855)) (node (lf 13503584176538181550126) (lf 135805524607044) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 50031738740763) (lf 3309933) (lf 999883785980477466) (lf 50031738740763)) (node (lf 12416524441) (lf 1080966175351324696) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 9371810782835944980538) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023543) (lf 738665111048454152) (lf 2023543) (lf 2023543))) (node (node (lf 1297089471254331416) (lf 954870333855924252) (lf 1062970465587003460) (lf 1297089471254331416)) (node (lf 9298023808193998979228) (lf 9297969746852769595420) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 1080990369707769956) (lf 15504023779) (lf 15504023779)) (node (lf 139104664395965) (lf 7305649320498383061004) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597603) (lf 3260685) (lf 1071934784022282254) (lf 1597603)) (node (lf 1342130966965370924) (lf 131954483036212) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794187) (lf 7084360464600666636328) (lf 1794187) (lf 1794187)) (node (lf 136904835670185) (lf 17181335680) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671480967) (lf 3227973) (lf 15972810820) (lf 10671480967)) (node (lf 11363716799950966136882) (lf 1144037463741677664) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967255) (lf 8486511174787770613804) (lf 8120967255) (lf 8120967255)) (node (lf 132507192107241) (lf 1153057307581481030) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6241361947) (lf 3424633) (lf 990882084149559332) (lf 6241361947)) (node (lf 1548349) (lf 1080981568514342936) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424395685918) (lf 9298122889031309770816) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445854497302812360888) (lf 1071931485487398920) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 55528357437477) (lf 109964250300446) (lf 8560280150977884684358) (lf 55528357437477)) (node (lf 12819325087) (lf 1008916278163537948) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 990866690986631176) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358887647) (lf 1062926485121695756) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764803079) (lf 3178785) (lf 8560280120191559106574) (lf 4764803079)) (node (lf 7315365933) (lf 963877535526600768) (lf 7315365933) (lf 7315365933)) (node (lf 13893165199) (lf 1026930677478359080) (lf 13893165199) (lf 13893165199)) (node (lf 15906726115) (lf 891802890870874148) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161240211) (lf 3244369) (lf 127558113624156) (lf 14161240211)) (node (lf 1515687) (lf 1144050654123114616) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 1080966176827719726) (lf 6376087579) (lf 6376087579)) (node (lf 2007251) (lf 76974940848136) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873420) (lf 3473791) (lf 9445723847825856102436) (lf 990895282651873420)) (node (lf 68723839311901) (lf 6862945485923151052828) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 131955624050772) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816699) (lf 9445723832432693313544) (lf 17114816699) (lf 17114816699))) (node (node (lf 125905424130181) (lf 954870334661230632) (lf 1153042459476590672) (lf 125905424130181)) (node (lf 140750441922748) (lf 8486529180390187106332) (lf 140750441922748) (lf 140750441922748)) (node (lf 1099005867797004452) (lf 98415686483980) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889590881) (lf 8191345237617185357836) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1188963496369373188) (lf 3260715) (lf 108861986488346) (lf 1188963496369373188)) (node (lf 385039) (lf 125357748936804) (lf 385039) (lf 385039)) (node (lf 14295916691) (lf 9372062974519473537064) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091621) (lf 108863664209988) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910025) (lf 3318163) (lf 8191093043734633545754) (lf 1677910025)) (node (lf 3825639449) (lf 8264898033328603856920) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 900822192135553076) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566549) (lf 120955406614536) (lf 8389566549) (lf 8389566549))) (node (node (lf 999886538786652302) (lf 963877532842246168) (lf 8781641074365243818044) (lf 999886538786652302)) (node (lf 139100906021021) (lf 1080958479038251036) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838173) (lf 139654084493438) (lf 8657838173) (lf 8657838173)) (node (lf 114852565098911132447113276) (lf 103363488743436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503532199) (lf 109962706640940) (lf 8781713150650979549278) (lf 15503532199)) (node (lf 1630279) (lf 8264916051025648255006) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1071933685114978316) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358772929) (lf 129751902421006) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8781388847497343172622) (lf 1204357)) (node (lf 128104447385737) (lf 131954482987054) (lf 128104447385737) (lf 128104447385737)) (node (lf 647235) (lf 1080989265498505246) (lf 647235) (lf 647235)) (node (lf 132506789404873) (lf 1466436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206988891270258692) (lf 3326265) (lf 120958896275516) (lf 1206988891270258692)) (node (lf 167130062749736) (lf 1135024766928781398) (lf 167130062749736) (lf 167130062749736)) (node (lf 122609976631495) (lf 1080969475228434476) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735783) (lf 108863664291910) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10404369013426366930962) (lf 3285391) (lf 1153006175592775706) (lf 10404369013426366930962)) (node (lf 1531963) (lf 9371810764144247308312) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 9150548933142830039098) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974935) (lf 846751501300236296) (lf 974935) (lf 974935))) (node (node (lf 1335331) (lf 1026927927893983260) (lf 1062971565098647620) (lf 1335331)) (node (lf 8523358271) (lf 8486340029205837201436) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 9127223304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345000124) (lf 8560027917512914272268) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3211535) (lf 8191246159524894654478) (lf 2483101701)) (node (lf 368677) (lf 878307492936286266) (lf 368677) (lf 368677)) (node (lf 5436465223) (lf 900822191330246696) (lf 5436465223) (lf 5436465223)) (node (lf 9150666052578913616040) (lf 98416626008090) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13892837519) (lf 3162439) (lf 122059079008326) (lf 13892837519)) (node (lf 134702859460773) (lf 1135032463510175844) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256153) (lf 9371954890327439704108) (lf 6510256153) (lf 6510256153)) (node (lf 132507124990184) (lf 127555362160720) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 4093878285) (lf 3187075) (lf 1153011673150816292) (lf 4093878285)) (node (lf 68723839311931) (lf 1080987066072563736) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 9150593972437638709312) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056315) (lf 8560181037701221892104) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 1035935127282958366) (lf 8560289158177139441734) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 1135017067730141212) (lf 17114325151) (lf 17114325151)) (node (lf 107598382910851810972958756) (lf 1071955126732570632) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 9445881521099734106334) (lf 8117459182130410602508) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764917767) (lf 3326241) (lf 8560289127390813863950) (lf 4764917767)) (node (lf 103915460010125) (lf 1035935129564659776) (lf 103915460010125) (lf 103915460010125)) (node (lf 184724396580942) (lf 1080980470076440616) (lf 184724396580942) (lf 184724396580942)) (node (lf 1126030764565946594) (lf 990890335318802468) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5838675991) (lf 3211609) (lf 127558247841886) (lf 5838675991)) (node (lf 1466535) (lf 6346382606463792283672) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 1080969475362652206) (lf 14832853203) (lf 14832853203)) (node (lf 2023603) (lf 78074452492296) (lf 2023603) (lf 2023603))) (node (node (lf 2080595983) (lf 702645114081869848) (lf 8781713118765142343716) (lf 2080595983)) (node (lf 68723570745373) (lf 8412471988117571960860) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 131955758268502) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 9445777875628221857800) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 1008913530189774888) (lf 1153043558988234832) (lf 6641602578041397330052)) (node (lf 565315) (lf 1080990364875931676) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 891811141905858572) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680482238421467232) (lf 9445732841830971326476) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 11342520455) (lf 3211569) (lf 127553684439066) (lf 11342520455)) (node (lf 131403384938639) (lf 136352865214584) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 7822203208151649861676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135039063399416036) (lf 7986610244) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 466969) (lf 3539301) (lf 84667764604954) (lf 466969)) (node (lf 8120705081) (lf 8264916047727113371672) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 9297996781644673400884) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852433461) (lf 130851011411976) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 131954482806808) (lf 999907975236206660) (lf 8191210140077751713934)) (node (lf 106115557073053) (lf 6862972507520915324956) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838173) (lf 9150548947436481200212) (lf 8657838173) (lf 8657838173)) (node (lf 141304224768189) (lf 120955675049996) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15503515783) (lf 1008900883859898412) (lf 15503515783) (lf 15503515783)) (node (lf 12027736546106338197510) (lf 7084360459103108497438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 12013649934) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224686305) (lf 6936669404126758780942) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 286725) (lf 141303956119745) (lf 8707556835206096961550) (lf 286725)) (node (lf 2751766537) (lf 1116999921515298860) (lf 2751766537) (lf 2751766537)) (node (lf 7896134315035445444742) (lf 8264979101420431556638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 98415820701710) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13490135177) (lf 3375413) (lf 11006410788) (lf 13490135177)) (node (lf 130854635823246) (lf 1026937276360065108) (lf 130854635823246) (lf 130854635823246)) (node (lf 134155184283858) (lf 8264952087519248678956) (lf 134155184283858) (lf 134155184283858)) (node (lf 1957999) (lf 135804450734148) (lf 1957999) (lf 1957999))) (node (node (lf 101165338640520) (lf 3539303) (lf 891797393983979546) (lf 101165338640520)) (node (lf 12953526453) (lf 1080959578281459736) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218715) (lf 9371810779537410097204) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549861) (lf 693629114774667272) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509813785) (lf 878294296783290396) (lf 122052099571780) (lf 6509813785)) (node (lf 139100905971869) (lf 9150368772665060474908) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490653) (lf 9150612004428334268512) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719069) (lf 140746884644876) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335431) (lf 3227913) (lf 8560136005003482988558) (lf 1335431)) (node (lf 1044936279962468488) (lf 878307492533633076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695939) (lf 900814494748737576) (lf 1695939) (lf 1695939)) (node (lf 132506789388457) (lf 974928) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 774704907278172292) (lf 3195197) (lf 140750105870396) (lf 774704907278172292)) (node (lf 1482931) (lf 131956428505155) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 1008916279237279788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773452463) (lf 999907976914124870) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043492070650799079562) (lf 3391859) (lf 9445777885523826507802) (lf 8043492070650799079562)) (node (lf 138001528627387) (lf 1117002668952191000) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825364451415) (lf 9298276008120105762874) (lf 69825364451415) (lf 69825364451415)) (node (lf 2039929) (lf 8781496930589865377800) (lf 2039929) (lf 2039929))) (node (node (lf 15235063971) (lf 1135014318951071772) (lf 990900775847329862) (lf 15235063971)) (node (lf 8523341871) (lf 7896071240443822080028) (lf 8523341871) (lf 8523341871)) (node (lf 55531981545509) (lf 74771354509320) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023726687) (lf 8117414146134136815628) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9463472261) (lf 3391763) (lf 990869989521752078) (lf 9463472261)) (node (lf 7315234853) (lf 1035935129162006586) (lf 7315234853) (lf 7315234853)) (node (lf 7449731143) (lf 900825489865179176) (lf 7449731143) (lf 7449731143)) (node (lf 893035) (lf 135800021450778) (lf 893035) (lf 893035))) (node (node (lf 1163404) (lf 3162443) (lf 14764703824) (lf 1163404)) (node (lf 1098981675319574692) (lf 1144040762276560998) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1794139) (lf 9372080991117006307372) (lf 1794139) (lf 1794139)) (node (lf 958563) (lf 1071977669606621276) (lf 958563) (lf 958563))) (node (node (lf 103914386186381) (lf 3441021) (lf 999889283538616356) (lf 103914386186381)) (node (lf 68723570860077) (lf 6420178592157042720796) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 1117024661869101120) (lf 140202699612319) (lf 140202699612319)) (node (lf 8523833403) (lf 1044909887320621064) (lf 8523833403) (lf 8523833403))) (node (node (lf 99517413499043) (lf 774711499381112872) (lf 8781713137456840015942) (lf 99517413499043)) (node (lf 8657575997) (lf 9371909845535072895004) (lf 8657575997) (lf 8657575997)) (node (lf 130307497681061) (lf 16577036300) (lf 130307497681061) (lf 130307497681061)) (node (lf 2105473) (lf 9445624755439914237964) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3375401) (lf 9445777878926756741134) (lf 13355786375)) (node (lf 129754989961380) (lf 1135012668542779456) (lf 129754989961380) (lf 129754989961380)) (node (lf 22549364817) (lf 9298167911833444024360) (lf 22549364817) (lf 22549364817)) (node (lf 1639370194860933164) (lf 1071955128611618852) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10268893319) (lf 3277149) (lf 140753058660456) (lf 10268893319)) (node (lf 1368215) (lf 6346391613663047041048) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 1080987067548958766) (lf 14967070875) (lf 14967070875)) (node (lf 1728691) (lf 8559928836122088685576) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 878297595049787416) (lf 1153024867290349628) (lf 52228882915343)) (node (lf 106115557187757) (lf 6420241642551826022428) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338129) (lf 1135030264822464608) (lf 6510338129) (lf 6510338129)) (node (lf 70926889361469) (lf 639588118269378572) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8412526040113757855876) (lf 1135014319756378152) (lf 8560289170271767347292) (lf 8412526040113757855876)) (node (lf 1728707) (lf 9372080982320913285148) (lf 1728707) (lf 1728707)) (node (lf 108203214755541699262988326) (lf 990890333708189708) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002337) (lf 103363622961166) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548871) (lf 9482770506747171569856) (lf 738668408778031118) (lf 548871)) (node (lf 7046766601) (lf 878307492130979886) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147913) (lf 8265006123018195828766) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760168) (lf 98415820800014) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1155211) (lf 3522869) (lf 122056797306916) (lf 1155211)) (node (lf 4362461225) (lf 1135023667417153620) (lf 4362461225) (lf 4362461225)) (node (lf 134155184283858) (lf 7084387488397454164012) (lf 134155184283858) (lf 134155184283858)) (node (lf 13503584176538450182222) (lf 127555362160708) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 32437539397651) (lf 3195245) (lf 8707755000186771390490) (lf 32437539397651)) (node (lf 12953526441) (lf 7896044216647034552344) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 8265006138411358617658) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547829) (lf 8781343808202534502408) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092317) (lf 878304192388087836) (lf 140746078945348) (lf 6510092317)) (node (lf 9298023808194401697948) (lf 900818891990007836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 17181712606) (lf 9298276029010826690656) (lf 17181712606) (lf 17181712606)) (node (lf 141304224522429) (lf 8117261023746805940236) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597579) (lf 3178765) (lf 999877188910612494) (lf 1597579)) (node (lf 7181131821) (lf 1008913530995081268) (lf 7181131821) (lf 7181131821)) (node (lf 1794243) (lf 900815594260381736) (lf 1794243) (lf 1794243)) (node (lf 136905372803273) (lf 16577822828) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1216014783430647814) (lf 3547567) (lf 14898937924) (lf 1216014783430647814)) (node (lf 1482805) (lf 1135030260728823904) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 1117002670294368300) (lf 6510272597) (lf 6510272597)) (node (lf 9372026984762365821102) (lf 1062958375723958342) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1286173) (lf 3252619) (lf 8781496945983028166692) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1080980469002698776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 1117002671636545600) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 136905641238713) (lf 999873890375729160) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528088969251) (lf 783713205909569566) (lf 1071965570347958342) (lf 55528088969251)) (node (lf 12953575583) (lf 9150449837458353291292) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 1112497968739041288) (lf 57731139018789) (lf 57731139018789)) (node (lf 115457101795695841518534718) (lf 990868890010025996) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3244315) (lf 1071934784022380558) (lf 1006706695)) (node (lf 3020201997) (lf 1135014320964337722) (lf 3020201997) (lf 3020201997)) (node (lf 7449731087) (lf 9371810772940340330536) (lf 7449731087) (lf 7449731087)) (node (lf 876643) (lf 90164517298212) (lf 876643) (lf 876643))) (node (node (lf 10109185075051814371347) (lf 3342667) (lf 15972810832) (lf 10109185075051814371347)) (node (lf 93696104730989123072213014) (lf 139654084452478) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 7084387489496965791790) (lf 6241869851) (lf 6241869851)) (node (lf 2023669) (lf 1153057309863182440) (lf 2023669) (lf 2023669))) (node (node (lf 103364630364300) (lf 3383707) (lf 8191345250811324891172) (lf 103364630364300)) (node (lf 68723839311925) (lf 9150296715071022415900) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699514015) (lf 9372062987713613070400) (lf 140202699514015) (lf 140202699514015)) (node (lf 16980598971) (lf 8560280116893024223240) (lf 16980598971) (lf 16980598971))) (node (node (lf 95119098552453) (lf 878304193193394216) (lf 1044956066809086032) (lf 95119098552453)) (node (lf 106115624304824) (lf 9150593952646429409308) (lf 106115624304824) (lf 106115624304824)) (node (lf 134706081079461) (lf 738667312688955404) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808609) (lf 1062926485121794060) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 90170288537626) (lf 13355901063)) (node (lf 1433647) (lf 116561655914580) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1117024660258488360) (lf 6107619411) (lf 6107619411)) (node (lf 139104396091627) (lf 891816092325429308) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642887) (lf 3211615) (lf 7305649328194964455450) (lf 14429642887)) (node (lf 1515577) (lf 6641584554839210524696) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1135039059170656302) (lf 1810525) (lf 1810525)) (node (lf 8121131109) (lf 9127362568) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218043535) (lf 878307490654584856) (lf 8707755018878469062716) (lf 122606218043535)) (node (lf 139100906021045) (lf 900814493943431196) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338129) (lf 131956832010342) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419772) (lf 9445372553860781031436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6912598055) (lf 878304193461829676) (lf 9445777921807710224476) (lf 6912598055)) (node (lf 1459212463387459588) (lf 6420241643651337650206) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777095) (lf 1112516660705427468) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969537) (lf 120955809267726) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 8191093037137563779086) (lf 9518817198302440767492)) (node (lf 128104447402121) (lf 1026927929101942830) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839325832) (lf 8412724190796216795166) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108608659657) (lf 12013830180) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 147336437276676) (lf 3473719) (lf 12617023548) (lf 147336437276676)) (node (lf 167128854790184) (lf 1035945575126450262) (lf 167128854790184) (lf 167128854790184)) (node (lf 5839052823) (lf 9297996777246626889772) (lf 5839052823) (lf 5839052823)) (node (lf 132507192090855) (lf 130853897093188) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 1044919782925271066) (lf 10404224882845128286226)) (node (lf 16711622825) (lf 9150422813661565763608) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 1135017069743407162) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 991351) (lf 8117306057544056471560) (lf 991351) (lf 991351))) (node (node (lf 1297089473536049180) (lf 963856091493089308) (lf 1071977664975962180) (lf 1297089473536049180)) (node (lf 4362592315) (lf 7084387479601361141788) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 1117024664285020260) (lf 15772475619) (lf 15772475619)) (node (lf 139104127525053) (lf 738667310071709708) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 1152999578522910734) (lf 7158066364012550996100)) (node (lf 1342130966965354530) (lf 1116999922052169780) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925259) (lf 900818892795314216) (lf 1925259) (lf 1925259)) (node (lf 9150666052579048063144) (lf 17181892736) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222791) (lf 3260741) (lf 17180917828) (lf 11745222791)) (node (lf 11363716797751741530148) (lf 1035953271707844708) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510272537) (lf 1080987067414741036) (lf 6510272537) (lf 6510272537)) (node (lf 141303419363565) (lf 120958292295760) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 33537051025421) (lf 3449251) (lf 999889283538518052) (lf 33537051025421)) (node (lf 35738222026805) (lf 9150548914451132366872) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195735) (lf 8412724209487914467392) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153058410315284664) (lf 1152996279988027400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 55528894308389) (lf 963877533244899358) (lf 8707854103567829532742) (lf 55528894308389)) (node (lf 17114325179) (lf 1026930676673052700) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 990866692798906376) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304358887615) (lf 1071933684510654476) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543626759) (lf 3211553) (lf 8707854072781503954958) (lf 1543626759)) (node (lf 7315234829) (lf 1008911878976176192) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 131954818482216) (lf 16040845519) (lf 16040845519)) (node (lf 16846266603) (lf 891811143516471332) (lf 16846266603) (lf 16846266603))) (node (node (lf 945853788618670227) (lf 3260753) (lf 129757136912476) (lf 945853788618670227)) (node (lf 1515671) (lf 1144050657881211000) (lf 1515671) (lf 1515671)) (node (lf 6107586587) (lf 9150422825756193669166) (lf 6107586587) (lf 6107586587)) (node (lf 2007219) (lf 630578719186059272) (lf 2007219) (lf 2007219))) (node (node (lf 990895282651873420) (lf 3211649) (lf 8707863092075386617892) (lf 990895282651873420)) (node (lf 33538661785629) (lf 7084306414808068325404) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 1135023667752697940) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846250171) (lf 8560289124092278980616) (lf 16846250171) (lf 16846250171))) (node (node (lf 99517413499013) (lf 963877533915988008) (lf 1044957166320730192) (lf 99517413499013)) (node (lf 140750441922744) (lf 1080989265364287516) (lf 140750441922744) (lf 140750441922744)) (node (lf 1099008066820260004) (lf 76973800456204) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889590849) (lf 8781641047976964751372) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1188972292462395396) (lf 3309867) (lf 10335420442) (lf 1188972292462395396)) (node (lf 909359) (lf 126457260564582) (lf 909359) (lf 909359)) (node (lf 14698602707) (lf 9372080988917983051816) (lf 14698602707) (lf 14698602707)) (node (lf 132507057823917) (lf 135802974158916) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 204823) (lf 3375461) (lf 846761396904886298) (lf 204823)) (node (lf 8120639541) (lf 7084324427007554584600) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 8264979113515059462196) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566517) (lf 122054918258696) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581552459926) (lf 1008913529116033048) (lf 8781695117560772362300) (lf 999903581552459926)) (node (lf 106115557138605) (lf 9150359765465805717532) (lf 106115557138605) (lf 106115557138605)) (node (lf 794717) (lf 1144050658216755320) (lf 794717) (lf 794717)) (node (lf 114852675792886373586534460) (lf 9395798028) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15503515811) (lf 109964250415148) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 6862972508620426952734) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 1112519959240359948) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751857) (lf 130851414065166) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 9445471634152094990350) (lf 1335429)) (node (lf 128105521160329) (lf 1116999921649516590) (lf 128105521160329) (lf 128105521160329)) (node (lf 745551) (lf 6420241649148895789096) (lf 745551) (lf 745551)) (node (lf 132506789404841) (lf 974916) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537246853) (lf 3359035) (lf 122058407919676) (lf 10537246853)) (node (lf 434227) (lf 1144031966183538774) (lf 434227) (lf 434227)) (node (lf 122609976631447) (lf 9150449846254446313516) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507192058031) (lf 135802974240838) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404369013426501148690) (lf 3309935) (lf 8560280126788628873242) (lf 10404369013426501148690)) (node (lf 4094124059) (lf 954873082366558232) (lf 4094124059) (lf 4094124059)) (node (lf 1826911) (lf 8486511182484352008250) (lf 1826911) (lf 1826911)) (node (lf 2040055) (lf 7305757404690416893960) (lf 2040055) (lf 2040055))) (node (node (lf 303139) (lf 1035935127148740636) (lf 1071978764487606340) (lf 303139)) (node (lf 4228341807) (lf 1080966175619760156) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 9127780360) (lf 1876069) (lf 1876069)) (node (lf 9445872513899808129212) (lf 8707601870102859120652) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 8560181040999756775438) (lf 4630585349)) (node (lf 499757) (lf 109964250529850) (lf 499757) (lf 499757)) (node (lf 6376005711) (lf 8264979106917989695528) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 891811142845382682) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574514024582) (lf 3227975) (lf 127556637229126) (lf 7600842271574514024582)) (node (lf 846777897163571364) (lf 1144039662764933220) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120868889) (lf 9150620983040286703660) (lf 8120868889) (lf 8120868889)) (node (lf 140753663541484) (lf 129754385449040) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6241361933) (lf 3219847) (lf 891802891542118436) (lf 6241361933)) (node (lf 33539064504365) (lf 9150593950447406153752) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 9298167925027583557696) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523849851) (lf 8707754990291166740488) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044227608580) (lf 131954482855966) (lf 8707863110767084290118) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 1144024266984898588) (lf 1581121) (lf 1581121)) (node (lf 107598678058756990325784612) (lf 1153019920025387016) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9445881521099734106302) (lf 8191246158425383026700) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 8781650056275731136526) (lf 4765048839)) (node (lf 130304812884133) (lf 131954281373760) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580942) (lf 8265105207707556298792) (lf 184724396580942) (lf 184724396580942)) (node (lf 1941613) (lf 999889283538378788) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 3227993) (lf 129757271130206) (lf 5838725143)) (node (lf 1466519) (lf 6862891440528599253016) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 1008916279371497518) (lf 16846135515) (lf 16846135515)) (node (lf 2056419) (lf 6051171642093026263048) (lf 2056419) (lf 2056419))) (node (node (lf 6375596059) (lf 878287699444989976) (lf 891816085010546748) (lf 6375596059)) (node (lf 95507501207548606221221916) (lf 8486258964412544385052) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338141) (lf 1117010368754810966) (lf 6510338141) (lf 6510338141)) (node (lf 68727732019293) (lf 78074720927756) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8412526040113757855906) (lf 1026927928699289640) (lf 1062977062656868432) (lf 8412526040113757855906)) (node (lf 581699) (lf 9150620974244193681436) (lf 581699) (lf 581699)) (node (lf 57731273252903) (lf 891789700019830796) (lf 57731273252903) (lf 57731273252903)) (node (lf 14167680482238421270592) (lf 8707908114877520871436) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 13490004103) (lf 3244337) (lf 129752707727386) (lf 13490004103)) (node (lf 131404458745999) (lf 138551888470140) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 8264925065921484406828) (lf 1744981) (lf 1744981)) (node (lf 1080994218402152620) (lf 16576544836) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101165338640520) (lf 3359079) (lf 990876586591420442) (lf 101165338640520)) (node (lf 3825541145) (lf 8486276976612030644248) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 7896071253637961613364) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980582645) (lf 140746616209416) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080612377) (lf 1116999920173121560) (lf 1044943972181000260) (lf 2080612377)) (node (lf 139101174472877) (lf 7084333436405832597532) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838161) (lf 9150593983432754987092) (lf 8657838161) (lf 8657838161)) (node (lf 139105067180253) (lf 122055186694156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8486285992611741450374) (lf 1008913530458210348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 8264952079822667284510) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 806229005224329230) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224686273) (lf 693632412504244238) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 548869) (lf 141303419248833) (lf 8781343811501069385742) (lf 548869)) (node (lf 7046766629) (lf 1135014320024813612) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 8412553054010376405022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 78073312083982) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13490266249) (lf 3391797) (lf 108862657576996) (lf 13490266249)) (node (lf 1071961176664227982) (lf 1035944475614822484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14765695186) (lf 1080962878158569516) (lf 14765695186) (lf 14765695186)) (node (lf 69826438324327) (lf 122052099473459) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12349284488) (lf 3211625) (lf 8117459189826991996954) (lf 12349284488)) (node (lf 12416622761) (lf 6862999526919656341528) (lf 12416622761) (lf 12416622761)) (node (lf 123709890977949) (lf 1135017069340753972) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549845) (lf 8117261021547782684680) (lf 16980549845) (lf 16980549845))) (node (node (lf 6510092319) (lf 878296495806578716) (lf 127550328799300) (lf 6510092319)) (node (lf 139100905906333) (lf 9297942725255005323292) (lf 139100905906333) (lf 139100905906333)) (node (lf 140752589668572) (lf 1117024664016584800) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719037) (lf 6936669403027247153164) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597575) (lf 3260681) (lf 891790796243107854) (lf 1597575)) (node (lf 1044936279962452104) (lf 109964250480692) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1794255) (lf 8264916056523206393896) (lf 1794255) (lf 1794255)) (node (lf 136904835899593) (lf 2023504) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3277117) (lf 13288128580) (lf 1171471)) (node (lf 1532083) (lf 131956429316192) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 1026930677746794540) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762366017742) (lf 1112511167039520838) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043618172539944263818) (lf 3424627) (lf 846766894463025188) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 1144024266716463128) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451359) (lf 963880284305670208) (lf 69825364451359) (lf 69825364451359)) (node (lf 8658034793) (lf 891787497708224520) (lf 8658034793) (lf 8658034793))) (node (node (lf 15235080355) (lf 1144021518205829148) (lf 999907975236288582) (lf 15235080355)) (node (lf 8523341855) (lf 8265006121918684200988) (lf 8523341855) (lf 8523341855)) (node (lf 59930430971973) (lf 98415418048520) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023726655) (lf 8781496932788888633356) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11074084997) (lf 3227927) (lf 999877188910710798) (lf 11074084997)) (node (lf 7315365933) (lf 131954483085370) (lf 7315365933) (lf 7315365933)) (node (lf 5302181903) (lf 8265006128515753967656) (lf 5302181903) (lf 5302181903)) (node (lf 7449960547) (lf 1071955127940530202) (lf 7449960547) (lf 7449960547))) (node (node (lf 1163400) (lf 3195211) (lf 14898937936) (lf 1163400)) (node (lf 466983) (lf 136355549110392) (lf 466983) (lf 466983)) (node (lf 6376104027) (lf 6862999539014284247086) (lf 6376104027) (lf 6376104027)) (node (lf 1007715) (lf 1153042462899437660) (lf 1007715) (lf 1007715))) (node (node (lf 121506572230797) (lf 3473789) (lf 1062939679261327396) (lf 121506572230797)) (node (lf 68723570860061) (lf 7822131141761518780444) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579599) (lf 1135039060378615872) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114833147) (lf 1062924286098538504) (lf 17114833147) (lf 17114833147))) (node (node (lf 125905692565667) (lf 878296496611885096) (lf 9445795924111591833670) (lf 125905692565667)) (node (lf 532537) (lf 8412724189696705167388) (lf 532537) (lf 532537)) (node (lf 134706081112293) (lf 1112473779751305228) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841401) (lf 990868890010124300) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134610055) (lf 3408169) (lf 8781713106670514438158) (lf 10134610055)) (node (lf 129753983254668) (lf 1135014321366990912) (lf 129753983254668) (lf 129753983254668)) (node (lf 1728595) (lf 9371954888128416448552) (lf 1728595) (lf 1728595)) (node (lf 1639378441399517228) (lf 1153019921904435236) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429659287) (lf 3293533) (lf 130857722298476) (lf 14429659287)) (node (lf 2023591) (lf 6641539518842936737816) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 9150593962542034059310) (lf 14698569883) (lf 14698569883)) (node (lf 9224480056518695862450) (lf 84671522357256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87421577519247) (lf 878300893584719896) (lf 8117459208518689669180) (lf 87421577519247)) (node (lf 106115557187741) (lf 6641602571436743295004) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838175) (lf 1144037464077221984) (lf 8657838175) (lf 8657838175)) (node (lf 68727329366109) (lf 8117206980551277395980) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1368103) (lf 1144021519011135528) (lf 8781650099156684619868) (lf 1368103)) (node (lf 1859779) (lf 6346436652957855711262) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118569510) (lf 999897532962947084) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304359002305) (lf 9530015758) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 286739) (lf 9482770506746634698944) (lf 7305649321597894688782) (lf 286739)) (node (lf 89464347826474012186542088) (lf 109964250431534) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15570903238) (lf 1080969474288910366) (lf 15570903238) (lf 15570903238)) (node (lf 1621361843598311464) (lf 135799216144398) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1171595) (lf 3359031) (lf 127554355527716) (lf 1171595)) (node (lf 4362444841) (lf 1144030866671910996) (lf 4362444841) (lf 4362444841)) (node (lf 16376365269) (lf 900822191598682156) (lf 16376365269) (lf 16376365269)) (node (lf 13503516619794991923246) (lf 135805256138820) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50031738724379) (lf 3244397) (lf 9445624763136495632410) (lf 50031738724379)) (node (lf 12953526425) (lf 8264979098121896673304) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 1080969476167958586) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443416757) (lf 6936714436824497684488) (lf 16443416757) (lf 16443416757))) (node (node (lf 6510092313) (lf 878307490923020316) (lf 999920069864292420) (lf 6510092313)) (node (lf 9298023808194401632412) (lf 8264952078723155656732) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17181712604) (lf 9372063005305799114848) (lf 17181712604) (lf 17181712604)) (node (lf 139104664527069) (lf 8781343810401557757964) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1044913185855406094) (lf 1335443)) (node (lf 1342104577880981538) (lf 1026927929504596020) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925315) (lf 8264925063722461151272) (lf 1925315) (lf 1925315)) (node (lf 136905372803241) (lf 15972810803) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1216014783430770703) (lf 3178821) (lf 15570108484) (lf 1216014783430770703)) (node (lf 33538930286629) (lf 1135030264486920288) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120885333) (lf 1144024268058640428) (lf 8120885333) (lf 8120885333)) (node (lf 9372026984762097385646) (lf 1071965574978715718) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1946378253) (lf 3375481) (lf 891802890871013412) (lf 1946378253)) (node (lf 1126003273486450842) (lf 9150539907251877609496) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 1135017070146060352) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956185273) (lf 1044909887320522760) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 55528894275619) (lf 878297595452440606) (lf 1153030364848586822) (lf 55528894275619)) (node (lf 17114341567) (lf 9298023790048298139676) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918533) (lf 98415418146824) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358985967) (lf 999876089398984716) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1543577607) (lf 3277083) (lf 1152999578523009038) (lf 1543577607)) (node (lf 7315234853) (lf 109964250579008) (lf 7315234853) (lf 7315234853)) (node (lf 14966972615) (lf 954873083440300072) (lf 14966972615) (lf 14966972615)) (node (lf 1007723) (lf 98417297096740) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 3178833) (lf 17180917840) (lf 10403111059)) (node (lf 1515699) (lf 1135043454868357240) (lf 1515699) (lf 1515699)) (node (lf 6376087635) (lf 8264979110216524578862) (lf 6376087635) (lf 6376087635)) (node (lf 2056437) (lf 1153057310131617900) (lf 2056437) (lf 2056437))) (node (node (lf 120956816408716) (lf 3408255) (lf 8707854084876131860516) (lf 120956816408716)) (node (lf 35738221912093) (lf 9371657643955939688476) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194702) (lf 9372081002112122585152) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816747) (lf 8707854069482969071624) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692598437) (lf 878307491728326696) (lf 1062970465587003472) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 9298167905236374257692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008067021611234) (lf 1112479277309526028) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808577) (lf 1071933684510752780) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 103364428267546) (lf 13356032135)) (node (lf 385063) (lf 117661167542358) (lf 385063) (lf 385063)) (node (lf 14430150867) (lf 1135039058768003112) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873069) (lf 1112510066856788028) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7895918115861830975622) (lf 3244383) (lf 738675006653104154) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 6862945483724127797272) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 1144046258425413678) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121131061) (lf 108860778528776) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592719) (lf 109964250251288) (lf 8781541995173441486908) (lf 122608365592719)) (node (lf 103916399599773) (lf 8264916049926136627228) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838175) (lf 1144040762612105318) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658288700) (lf 84671790792716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11342766243) (lf 864785695783780396) (lf 9445804943405474496604) (lf 11342766243)) (node (lf 1459221259480481796) (lf 6862963501421172195358) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407277777063) (lf 1112518859728715788) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358904033) (lf 122055320911886) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 8560027918612425900046) (lf 1106053)) (node (lf 101716168319113) (lf 1035935128356700206) (lf 101716168319113) (lf 101716168319113)) (node (lf 127556839325832) (lf 8486511167091189219358) (lf 127556839325832) (lf 127556839325832)) (node (lf 128108608659625) (lf 12617932860) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 147337511018500) (lf 3522871) (lf 108864268189756) (lf 147337511018500)) (node (lf 167130062766124) (lf 131955758227542) (lf 167130062766124) (lf 167130062766124)) (node (lf 52232641470535) (lf 900825490133614636) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203907735787) (lf 135805658841156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10404368998033204142098) (lf 3162479) (lf 1062934181703188506) (lf 10404368998033204142098)) (node (lf 16711622809) (lf 9297996766251510611992) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 1144024268998164538) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1040503) (lf 8707601867903835865096) (lf 1040503) (lf 1040503))) (node (node (lf 1297089473536049176) (lf 963877533110681628) (lf 1153042459476590660) (lf 1297089473536049176)) (node (lf 4362592303) (lf 900822190524940316) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 1117024664419237990) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131228) (lf 8117306059743079727116) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3326221) (lf 891790796914212878) (lf 1089541)) (node (lf 1342130966965370914) (lf 1135014320561684532) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1053962173398139018) (lf 1080962877890134056) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8855486620552901755048) (lf 806234503587856410) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892706439) (lf 3293509) (lf 13288210502) (lf 13892706439)) (node (lf 103916265447589) (lf 131956697751652) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885273) (lf 9150593961442522431532) (lf 8120885273) (lf 8120885273)) (node (lf 141303419363561) (lf 122057803939920) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 51129237069837) (lf 3473785) (lf 1062939679261229092) (lf 51129237069837)) (node (lf 35738222026797) (lf 8412724187497681911832) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862875) (lf 8486511185782886891584) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933496) (lf 8117459179931387346952) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528894341157) (lf 1008913529518686238) (lf 8781641079862801956934) (lf 55528894341157)) (node (lf 12819226783) (lf 131954818383900) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280644) (lf 1044933528968298504) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140204578824415) (lf 1152998479011282956) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2617368583) (lf 3277089) (lf 8781641049076476379150) (lf 2617368583)) (node (lf 59926403915789) (lf 1008913531800387648) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972559) (lf 1135017068535447592) (lf 14966972559) (lf 14966972559)) (node (lf 16040943843) (lf 98417297195044) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237015) (lf 3293521) (lf 130856648556636) (lf 1237015)) (node (lf 2023609) (lf 1144052856904466556) (lf 2023609) (lf 2023609)) (node (lf 8255135771) (lf 8265006131814288850990) (lf 8255135771) (lf 8255135771)) (node (lf 2056439) (lf 630578719991365640) (lf 2056439) (lf 2056439))) (node (node (lf 120958896808076) (lf 3277185) (lf 8781650068370359042084) (lf 120958896808076)) (node (lf 68723570810925) (lf 900812294920142876) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 1144030867007455316) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846119099) (lf 8781650052977196253192) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229502117) (lf 1008898684836642856) (lf 1062971565098647632) (lf 125906229502117)) (node (lf 140750441906360) (lf 9150611967044938924060) (lf 140750441906360) (lf 140750441906360)) (node (lf 1099008067021611172) (lf 135799081828364) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889394241) (lf 9445723834631716569100) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188972293469052934) (lf 3326251) (lf 120956614574106) (lf 1188972293469052934)) (node (lf 7449468943) (lf 16107765899) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 7084333445201925619756) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091565) (lf 5369266227) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1677910025) (lf 3391845) (lf 8560136011600552755226) (lf 1677910025)) (node (lf 4362543145) (lf 900814493674995736) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 8486340042399976734772) (lf 68725987057693) (lf 68725987057693)) (node (lf 7852564565) (lf 127552476479496) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581552459918) (lf 1026927927625547800) (lf 108857020432452) (lf 999903581552459918)) (node (lf 106115557138589) (lf 9297933718055750565916) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313297) (lf 1144052857240010876) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768237) (lf 108861046964236) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11745419399) (lf 954870334929666092) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504854511682) (lf 1080959578684112926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266394310) (lf 1153019920293822476) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751841) (lf 140747018862606) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 846754799835119630) (lf 1597573)) (node (lf 828755251310133384) (lf 1135014320159031342) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876623) (lf 6641602578033813061672) (lf 876623) (lf 876623)) (node (lf 136904835915977) (lf 2023492) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11610988677) (lf 3440955) (lf 127555966140476) (lf 11610988677)) (node (lf 483379) (lf 1026943873429831776) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 9298023798844391161900) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735759) (lf 990900781685899334) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 102815008792731) (lf 3342703) (lf 8560289133987883630618) (lf 102815008792731)) (node (lf 4228341787) (lf 963880281621315608) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701911) (lf 9150593969139103825978) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089207) (lf 8117414143935113560072) (lf 2089207) (lf 2089207))) (node (node (lf 319523) (lf 131954482839580) (lf 1153043558988234820) (lf 319523)) (node (lf 4228341791) (lf 9297996768450533867548) (lf 4228341791) (lf 4228341791)) (node (lf 57731139264581) (lf 806229004821676040) (lf 57731139264581) (lf 57731139264581)) (node (lf 9335178535360133824700) (lf 8781388846397831544844) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3260687) (lf 8707754993589701623822) (lf 2483134469)) (node (lf 368653) (lf 963877535123947578) (lf 368653) (lf 368653)) (node (lf 7449747535) (lf 8412553059507934543912) (lf 7449747535) (lf 7449747535)) (node (lf 7449976939) (lf 1112497969947000858) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722761) (lf 3260743) (lf 129755660517446) (lf 9597722761)) (node (lf 9002857885867424759972) (lf 131956831969382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967193) (lf 1144046258291195948) (lf 8120967193) (lf 8120967193)) (node (lf 140753663541480) (lf 140754065293392) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6241624093) (lf 3375485) (lf 8191246171619522560036) (lf 6241624093)) (node (lf 33539064504349) (lf 1080989265095852056) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 9371954901322555981888) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615707) (lf 8781541966586139164680) (lf 8389615707) (lf 8389615707))) (node (node (lf 95119098552483) (lf 1116999920575774750) (lf 8781650087062056714310) (lf 95119098552483)) (node (lf 4362592317) (lf 8265096193911231774748) (lf 4362592317) (lf 4362592317)) (node (lf 107598678076773038304034852) (lf 9395658764) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 9445881521099733975230) (lf 8560181039900245147660) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9445732842930482954254) (lf 9597689991)) (node (lf 130303739076749) (lf 131954483134528) (lf 130303739076749) (lf 130303739076749)) (node (lf 22549241934) (lf 8486511172588747358248) (lf 22549241934) (lf 22549241934)) (node (lf 68726792478821) (lf 999897534573559844) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 84023517438318590189256710) (lf 3178845) (lf 130856782774366) (lf 84023517438318590189256710)) (node (lf 1564839) (lf 7084252369413516525592) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 1117002670428586030) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 6936615357632695353352) (lf 2056403) (lf 2056403))) (node (node (lf 2080563215) (lf 878288798956634136) (lf 990895278289092668) (lf 2080563215)) (node (lf 95509714830349899919622172) (lf 1080956280014962716) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051153) (lf 1144031966519083094) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727732019261) (lf 6051171644292049518604) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8412490009117514285188) (lf 1035935127954047016) (lf 1071986461069115472) (lf 8412490009117514285188)) (node (lf 680003) (lf 1117024659453181980) (lf 680003) (lf 680003)) (node (lf 61029808365639) (lf 1112497969007476748) (lf 61029808365639) (lf 61029808365639)) (node (lf 14167680481138641207360) (lf 8781713105571002810380) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 10268778629) (lf 3260721) (lf 130852219371546) (lf 10268778629)) (node (lf 104465350049934) (lf 139651400097918) (lf 104465350049934) (lf 104465350049934)) (node (lf 5704933445) (lf 1080959579623637036) (lf 5704933445) (lf 5704933445)) (node (lf 1135039063399415980) (lf 120952453627955) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10268885128) (lf 3408231) (lf 999883785980379162) (lf 10268885128)) (node (lf 8120639529) (lf 1080958478769815576) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 8265006135112823734324) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114405) (lf 6051225685288554807304) (lf 16712114405) (lf 16712114405))) (node (node (lf 4362330141) (lf 1135014318682636312) (lf 1071965570347876420) (lf 4362330141)) (node (lf 139101174472861) (lf 7822203199355556839452) (lf 139101174472861) (lf 139101174472861)) (node (lf 794705) (lf 8412724221582542372950) (lf 794705) (lf 794705)) (node (lf 139105067180221) (lf 127552744914956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1384489) (lf 1026927928967725100) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9150395795362336374814) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 806234502782550030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224555201) (lf 693632413309550606) (lf 141304224555201) (lf 141304224555201)))))))
set_option maxRecDepth 524288 in
private def p38037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24343339326a66f3ce479f8f41266713643d99332a66b1364999c5850aa945b611e824122d94cc62bb8464a65f04fc27f532d883e42fc333890d127a4cae46893298afa1192993cfc1105e4c9609d8098a64720dc45588d908c94c86287931f8142327a98ec441207e023c21c80bf1e7a03e423288d711b223cc455888110b60a5c0cc826d026202f488680230f4145a620f91bd22d2094c333531b8aaa34e498cd2710d794c5e01c8096a62b1194989c29b26234bb446b530f91a21192986c7230e3e1562985c7230e3e153a984c2db0dc617e2983c03d0b5a0824484c90907dd1cb639686e6a60b0ab40f05303807201d2427c91b109d1e1e3d985548ef71dec3c386e6a60309fc35852ff840e492a97ecb27097e35d297dd2f5012d4be63b482590282199c9048098a5ef0aac1548034a5eb482433352f38d76083462a52f191e6244c33352498072083492452ef8eb6199a976c8f311014bae46c88e908ba107427e45678ace4ba697485650ae247a2974c56723a615748ed45678ace15f42b991ca805300a400d80a483df0f8c90182eb080e10240f7842b089e00d423b84a4a5cf07ac0e652e58af21192971c8f31225155e18981048aa7155c2138552a4e31a7c34b8436959f03a42524aa98e3e0ed493847bf8e3e1efa530c2a506120b02194c2a7065105de5308177159e2aa2466c8cd08454b861ed804108ba0fb496fc8b111a14b7602092db812e4b6622e92d7906e22ac46c432987660ca239ac71d0e692cd638e8b34a5ab24b441247398e3a0c443168738a5a71c7439c528f84fe07e4353494ba51e252a968c93d1219488638e9220a59f0c5c91052cd875e1fc41ea52cb81c60402946c3ab25190c8e14f810b06454b2614f8322a58f024404792c585aa0b440b8494d929a252a961c1e104cd4b0604692bf811e0312530c17714c14af638e83150e654aee2698165022d4ae617083d4916324f445852b7a4ae0fba95ac3db255b01049568094966b18cc59a52b381d64ac623784a6a55f0f6c04b92ad87da4aae41b88ab11714aa645e892d1079222649a8888913b253444e52a7826e41c2952c6252501187630e92a0a5470c1c11252a183e617ea94fcf75025e41c294ec5c10dcd4a6e53282b2a4db1c7418a926ca5331c743148732a52f1c7493652898e0a19cc3cb4ad3875a0f52563c71d062a1bf4317873295470ee43554a5d95462b1c3ec8a5c94d30ebc1e7488d95a64a24534481d903a2232159c29d05654a5638f87470f754a4e0ae8fe0a5230a941bc83050e120b02947c94d125d21a64908868a51b0f54169827e95630a9c3a9833094d329a43ec8ab0926724d4499528b8e0a1e6a162c2a505894a263e687cf14a94a1e31186c0a4f30a9c93c528584c619e40f04aad854a0c141604a65a4e624c20bbc177155a1f5452a41778fa61f64532417382e60b840bb5283927a2152940c7050ce6173c93fc6dd0f2d41be8378137213549f6384879aa4f70ebc1ea527987520ca2481c921120549de38e86ff24ea0b4c39949238e3a1c0c1858732903f207c49186caa4eb164c2fd52739286221a938c7530f7d223e40f888f059923f64a688fca4df422c2bb90888bfb07e434e85fca4db1bf4399526b8e1a0b0a900c2a7240149a6153871f0ea61b9a15fc2a5057d0b0e15282c2a4031d4c9004acf8fae2b3a933c8fd129a2192932c2490c8a199a142c7470f790a0e14182df0509498e18980e7020507f60d181fca4c311bc24547a189be049215ec2a505791e763d086cf0f3930ce5aa8c33067e30e292fc2a70e9a0cba92ec72301ce11bc2524b318e3a1bfc5984c4d854e0ca22ebc7070f3d174639081f50b2e17e21ebc5d10da2175a083c4831fd903fe08382d501fd0f4e1eb82d107a5312e6268c470f9a312a92dc70b0b9d242645b860d1037206c4845259a482490c92bc90f116724b4459525585be0f3a929c3110e71236e458893d11b5101e1f18406967b1c7459ac3150e712b4e5698aa90fa22982247c7230d2e10dc23a85410ea2129417087be890f121c369848e844f1b3c36f84848447088c169822696630c5439b4b2f96622cbc59a84ad1679494618b873896632ca459884af16552ca625984b91651493e37f8730a49b03ac2a583bb094a1b7c3df524b807e0934924c097248f0a54417893d10f5491649d886ca4870f6c2d3803d07dd206604b8831103222cc1f752418b4e199291fc833247b246c472523b87b616cc02183eea47300ec104807490eb206c43a52378ca210da91ac8b710c323cc430523389c21b9a918c6510cf948be49e886ea45b09dc056522b815a482e905886ea453139421b522780860814912c05300e9488e32582750461488637e8734a43f010c10385ad0375487618783d4a437250c49248bb927622ea90cc6450cc9485e1668885129a223a90ac86d127620b2909c0590159481e1dd8747240d4846056841f0461483e4168839927620e2906c93b1091482e49e883aa413244c479883490bf24b442f52078e3e14fc3f287bea40b115435752038e4207cc1755201876a0cc28ffc3b50ea60cb28fec459017947ee0e181d30069022618980e7094e47d4081844f00ca022420351f9861e04128fbc71f0d4a365e0fc85fe98db365c3028c6c84d7028413551f581ce12920e6c5910bc506fe0df81cd0069) (ReplayFast.packedGroup 6 0x3e2e0988f8aa7070f4c99d938302763de29c1c08f23c609a464d89f10d3210da8f1d1e30d7a1d8c5d5850f1a8d4df62238443087610e47e491d7208e095409d83c326fa476e41a882f11e624f44408855052e065413681592675383e79e84470876383c7f5937323b64bd298dc35f0232483445152f58876432a8edc4d923b60f4c21c841f04a60f0c97a8667121a244449e891b10f6229c98d816b08764e0a9c0c4450876433298dd34f0aaa023405e802726364c649c0537fa6fe326a97ac43b0ec6433a8edc4470876107c8ed938d1eca412c82782550ec64bd499251db888610ec20f8fc923b6475c12a876325ea4df29c6c43b087213641e1936d27173f341289325106a23cc440829704da4cec0ac816b2682445a9b6c3c30876107c129936d02b205ac9c387630cce2444489891b11e6229c41a93251f164e26098935ca70f3f449a0911aa6db094c1e18445087610e420f933b0aaa09b49b687630cce243449e9346a6db0f4c9b691e29c1f3cf421d8e0f21954d06098841d04a24c949a0882c9c1f3cf4223843b1c1e3fac221843b218e107c12986671222246c4538445087610e4866933302d64e0e9c283c327054e160989074a7070d7c18e9074a703303c64d818126ff02845d5537d888610ec9928fc8a5634c947bc4e0f9e7a11142238443087610e43ad8e0f0eb63cf49589373888610ec86352b1888a10ec21c92b12199383e7079047209a13649b953518f664d429bdc91b104d4de602085a710314dde2ba84fca6eb03e403b419382ba15a407c8192a6e3009c21b536b883a120c23284fd26cf4cbc4684f3d9e7a425a9a9c90d127a23429a8c80f10120c441e6816f04fa155421886aca69f09b414b52b1a66605b4958534b80824c8c04b4825841a01e61e180f9053621f4496882500ef01e40008076a67b120c95a531da3f20c3c95bc2e107994ace92085a7256d45b60a6851aa2d31c8c9595041901e202418883cc86570a9c1954f3d9e7a42da7e0c8491276214a79ed169088241049b58fc1017e4c748da8f3d078615e409f80f922da4b9298ec76921714106820934aa2db066446c910d9156216a820c43f088245a43ad843909b2443481f8e0b20821d8c9ba510d887e45a43ad841d22da05640b5816d263a1d8c886858302624da442a893d10964cf298ec4392182430c958c4d90b0a1ecc289854f23931c8c95851c58cb2195c373516d9f8245b48b4934f0ec60f142c191c5028e4c728e2d1691f8210fc8b6934f0ec6160c8e28ead0f8a0f4c1e284d9011a10e488691c9017a009c21b8659065e4c7418e80a119194d3e21c9367087e43027e0d16926a23f048d5876923493f068b493511f824d3c21c841d08820f0c09d9325106a20b441788f3127624f4440884910aa0a5c136936b26a64cec0ac816b26d215e499e9106a677023c99d536ba07e1da481c4fc19f821da47dd5369878606529b3d33321854d469a7935126a63ee48d3844b206e023c9b45353a69e10f47de813b088240ec0479352a6a34d3c8b4875b09b24d448d58fb90ec64c941e191af106a1614479851711020a5c1368439018a0324047805f26e202f29a8d36b01920f0c9a78fc1264a20d44798881052e09b4417893d10aa110481f808f26a210e402f9366a6eb410c2c29373a6661ecc28992b30a9d4dae8b48763087e4d3c3ad8439018a032402f936b09b23f147e1858526664dc428b536b8786023c9a8843926d54dc60b5814ca6d304ec9a9c0c50192017c21c93691f72469c04c83c3106a20bc479893d1102215414b826d017a05649a9536980be10e421e93691f7946b69b791ad0892469a9b7c43f087a46fa9b4c3c326d202629b6c6a104d2326a9b5d32526d320d441788f3127a220442a829704da4d9e99680bca6cb00c421b53638f661ab29b0c74d06554d7e1f386e6a6bb0c741af48a5927a22929adc30f07994d662b084fea6af0c341e75355a48a242a9a9c569032945a68b490b6a6a304ec7bb534f84a609447e0534d915620da8b4d16908823fa2996c159265945a684b9169269710f485d53499236215a9a3c87b052d472613691c9052e21b6436893b10f14d0649d8849267b0c7408c532f927a23828b4d16922da107c9978667217d4cbe0b589111236229c1e1932f026241ca997c35f063a41ca996c57f032945a6220843f22da10f421c841f265a45a4820903f2076410c81093330cce40e4488891b11ca10749975169a2d2425a99bc901126a2542993c723094d472620f826d267945a621f916d265a10f421c841f083a4c9c05f91691e7a4cdc33393411e6d45a621e91c922d2243449e934591a24d0e2bf8464a39345b4996841f083a472485f86671222246c4729343265e46e29a1c41f22da42fc333934308724d143d9855508620f0c21c841d121a244449e891b10f6239414b829b04da083435686b723664cbe2bc932ea68b45b420f855b217e199c486893d261d4d0e21f841f083a47148db8667268315e409f933f922248f427f51c9878610fc8b6932d011e10e420f84d9268247248e383d30cce243449e887b11a20a5c13680bd0046009c21b8659267e3ac43dc92710656343c095831d221d4d0621c93350f66430299fc5550ab6119299ec31d04654c9e047843907864c9c49e887b052e09b499dc0bd2673017c0645327883e)) (q (ReplayFast.packedGroup 6 0x17e639085f888130f8c204440587c610122cdc3e70b3506a615481a8a3c31c8c8fa44a38e46128a255c7230955129639184a489531c8c25446db8db64c22563c7f5158d2cc63148b3091e3246c47851df9162208a8eec451086d3f3e26e8fce923b23cc48e40638f4a1a42030c06100c60baa8edc63f0d21474692b8664905722ac4154837906e22ac46c845ea35b1da427f516580a64c0a88cc0f90aea0662888c0531249079616686cb243622420eec21905d500760f2801d03b941be0b382ea9f9f136c3734819808220627e6d1ad088611148ec4f8da38a1a9a10ec21d05d53e2e09d8f8a912f0b344568896909724f44254857a6f6215a7c3c30d07993d260cc88e1a50623827a3c4ff11c203e449e885503313cf6023821b03c93af68378f8702663e92721c823105f24f44174e0f839e088a6a1c3e5086d34ce1e490a498eb00e434a4c71a2be1d848b24ba9854e47fa5d2ca5714d61f3453148e591ca246c45a4b438ea21efa589c7690ccd2b6e6388c650f9a31d23dac7b504fa1ab2492c0f900e5243609d8131027e3e32480c9c713e2229e14689e88f0f107c20e87690f0d221e2bd84fe865b0a9c196488384d227c2253c72307ca129a440c2d3050121be1e1829690b724d448048599156220a424c0f9032d1e1e99f86668d2b083491243f59e7a10ec1fa90988a03249436543f59e7a110c21d90c70f0e0fd479e8447087614048e7904b027e0f0c11e869502b205ac88b8849063a107498d48499e7a10ec280844720960fd43c3869502d6445c0ac823d0786473c09f875b0eca478418e843b088a477c223904b0872107408c80bf10923d1c49d886f10a608340ca91dd0ab61adc9a846958876111c825823d0786473c09f80bf1e8e1a54272885907a61e748f08765263e2eba42cc053078610ec22291df0872106c3d985550ab2156c24880f9033201e442c885b041a23cc45591dd1102230c35b829707fa09b42ec92048d2b10ec88b831d078604fc20f841d0d2a0d7c45388a3123624ec4398849110d1a5621d9117063a0f0c09f876523c210ec22291df0f66445c21c8447209602fc7a38ebd011a1a5405e806710de08348ee86b70d5a4dfc32c91f9065e03e4589486f883e107414d887b127a212c43788878236003c11a4695883e09b414b887b245e08ca280c78707ea3cf4223843b1fd61a5421d816b0a022096098813f2221140634a816b02b20f0c129843b083e10749c088250cce2434488893d1236215443d88a711ca0d7c56d850107860d8437d835f08760a5c14d8191017e221c9ae8f04910f0bc41ce81e9053a03cc10282b5110e250c44882cd063a390a412c3c304a610e420e875b0ec61da48e9911115b60464424893b10f2214c41291cd0d6e4d442ad8194904b0a6c10680bf1e851a561e18253088a111c21d8439083e10745718825208a41343b486671222246c45388e506be13fc2ad857b209e1ecc2aa84e50d292b8e09f90c4904b0f0c129808d088a10ec20f8ae309ca2d0c4128667121a244449e891b10f6229c1af831b0256008c9a791fc904b10ec222808d087202fc57184e516860f0c129841f08361d8c3b4882523a63d0c2ad87b300a6156407c8079092206640ff820d10aa216c8e6893d11561adc48688c326fe19941fe88050b3a176431a4b438786094c21c841f23a21da4333890d122224f448d887b114e0a5c1af826d063602f4011812a95c710e405f83c304a6111421d841f083a2e945a1843b088a2e940a880bf0786094c3b1876923a63d0c07c8079041a473435b937f263a2b8a412c0bf08761da47a1876323a61d6c4124ba58786094c20f91d122321da433389111236229c9ae4b438cce2434488893d123621ec45388e506be2b6c27f857b174a156c5a14ba5863a446a5a1c3c30f661554218831d1e0a0a5c14d826d041a1ab435b911495b70c748884913804a077a412c253087610e49a886b7104a47323c3c3f51e7a110c21d841f0f0e472c7e492f923ad1e1e1fa8f3d088e10ec20f87871eca411497c904a8f0f3cf421d83c308724e2c79e843b07ea107c129878702b205ac56d87690cce244c479883525612b6e7e3934122211e1e79e843b07ea094c5a183c304d21e1c56d83d30f3a327c3b1876923a52b6e0ab8b6b100e2dca3c3c43b088a2e9421c933b04d209f41298b4307862b6c0a984e50f0e4db25a1c13b027e3f1a56dcb6b16862dbc1e68185061e2b6a5d2c41f23a24be47e743f59c1e476c2c68f3d25ea3cf4223843b07ea3faa57ac4b717491a5618e8ffe87eb3cf47078fcd23b6156c21d83f50d2a05ac9c24695825a094c1e184d9011a3cf421d8439083e4c3486787630cce243449e89550fba1e8c2ac93850f42034c06784a687eb3cf47078fcd23b60f4c1e184d9011a111421d843923c62bd429d8d33131e2eac5d2843707ea1a545d44d33811a10ec21c850f219e1d8c6a38a671a6610dc1fa86951a852bd61e184d907a6023405f930d15ea263c5d5843726321a6432c8559017a019c25386d308de1e6428c4af584a60f0c07f8af50ec64c8257acf4901f2028457a51db9e7a383c2c293729f9b03142ad843b08720f0c9be8fcd04a204ec8ed9324a6fb10ec222855b26fa16141e184d90872107c129938302b205ac9c387630cce2434489893d11e6215441a932526d2) (q (ReplayFast.packedGroup 6 0x50e601d922aa86f010ca1a521f8086487a91ad2350375500e1209402a86b120c9bb88e507d94ebe22293aea86720ac03a54318c8a090433292e3112550be44b8938a85b010c2d983f0a857016422380aaa7df207c9f754299076509e9979376a84b210c9ed542383ae0afaa10c6451129507e3d986a6a83b09dc057541b8c8a090411854198c8a08c29eac12927aa0492a0bc21b03c148b6226922ca82b0bd439454138a2e145438387490dcd50463a983b50f79503e479876ca81b210c474540b82b61134057868f123a21029a0c3dd00b2056c00a9340a6ef120c9bb540983ea165c0d454078b66236aa02c0eb0951236e31f8664843b0fb446d84c0842b085410e54038c8a4902477c449112123b609784d302ba14bc47688ef109622f408b800907f150069df809aa7ff0ec419553fd84f609f417553fb82da4fe60b782eaa45744440298443092648aa9fbc457086d4fd60b493f3886e04a43aa832aa7e3056405e53ef927e1db29f6c1c900694fae96493e991421b2a9f3c15d09a6045a9f2c64b0461019e033806905d54a8622292a0a0df05a483752ad87ba4ab29f1c02503c148563228249046a485404c53e1a41602ba9e6c3e327994f7e9a4883ea7bb01bc17553db8896058c05553d987660caa907c059088e056c09780ab241e02529ebc6512453024491453d5876623e29e9c20924494f469df8094927b114449e432184e60674908431f863e0c840f253cf84be0124052521fa43e218445b9372a79b19448ee53cb849a025a9e4c70327554ef69de9212a78b124c9e252ad89064ab29e3c44b02ca02ba9e2c4450bb60fda9e1c041049a16b49e0c097277f4aac1f753bd907620bc04b53bb8caa4ee632986e6a76f076c0ef85cd05814ed61fd826d0bb21aaa9d9c49307f14c0e325819d26054ec67e786e70caa10da9d1c08f08b21acc32885c927454ebe3258894a75b19f434087890d7d49de32884510d6649da9d5c30b0e694ea601781dea2cb09341028e439c8645929d3c30b05814e961fd92a924254e8e2e1939ca743139c373539f91fe23ac2dc539d8cf6350e3c7877d1f9e350c373539b876223e29cccc751c87390c98b53978f061b9a9cac7890cf524d641a882d10ea20e449a5393801602b29c8c03f033a026c90a922287fb12c41fe538f876a1d4c3e1529d8b8e4a729c6c5b911ee22629c5c27324254e1e3f0879aa70710a433e538192060b329bfc46f09494df632886b30cf94dee3878a6081df12840775325898e4c929bcc8bb115d4dce2d683eea6df06cc1f748bf8a5e23c445f536d917620829b5c00b01514d8645983eca6bb001411853518f66153a9a7c83901554d0641d80aaa67f122c28c40b18162482c1185333833a08c2201c5ed08054c962ae84fca4531154914532180ca00d298fc7610ccd4c76139931b107602b298dd22f0c8a09cc44a80130461477e8ef83eea457208445d83f89f9b09cc9158fcca63308c443b88cc8b8706942e153098a0223fa981c27904614bd6229806b04da02f2973c48307d94b3e0d18034a577199c21084fea56324743474011a41a133408b801111214a862ed83fa91831a3c48e88c0a53301041f65283892624ea93bc5ed0d5549d622884048b87170c2f4859aa4a7114c03580bca4a30214202524f812e00040564fcd8c8a09cc1194b298ea60ed4195495984ee484a4abc1652576250e00480aa928318fc13b8690927b17b4203493b80b20fe249ac0ad001608c2484c3db1211123e34f848e925b15c49b5408988de0222495c43b08bd24a61ed93788f6b11643da49278e324b9a490c70f0915246e25f8b28839b1c640e645e58e3217922f3c7190bcd178e38c85e287db0f6c1f643f187b60fc21f5c3db07d50fbe1ed83ee8e531c5439447ab8e2e1eaa3d6c7170f591ea638b87a887ef0f741fb43fd87ba0ff21fdc3dd07f5245e3018d7085630a7415842b5853a0ad21fcc3dd07f123e61539360915b3f3421d936e9157115499948a1915a2282435c8ad10d5226e49a889a908b24d442248479156211a43bc8ab10ed218e4558862908722ac4214895927a225200ac93d0029217649e885c91ef248447c450192861402066c943019923ce4a1894091d7250c47b485192862142181c8f3060523764798958915323cc45448cb9236255a06fc92d01bd232649688dc917b24b445e48919276224240ac93b1029231e49d8916918b24ec47546cb92561b2a44dc9270d95226649486ca884723242114895918e108a449c8cb08452246462842286072264181484791360c0a166c8950599211644982cc902f224416640df908e037a066c8450199005640b8014902b205400a5213888e484a926c71d259d1ce64018738a4371c84950461d8e421872567c477159d0a1638f8284862b0c5494c45fd8e4217f2309c61324ed481639092748f4302443d051ff8e3e49328fec71d24a147e638e924ea3eb1c7492941278122049a091c091024504a6048812882570244095440b87c6102a201c3e30805478e04791fc817b023c05e47bb8e3e1eea198c2a706610cbe153832e8f871c7c3e147bd8e3e1ef2092c091024911ee1f2847a814b023405247378e3a1cda399c71d0e651cc638e87308f831c7c3e040d585560352160c2a5058117ee39085fa9b2f1c846cb45ff8e4217fa2fbc7210bed) (ReplayFast.packedGroup 6 0x120ca79407980f2179c11f8f828bcf179caaa80790afe03e448484650092234c84992d5040a01da484c2390afe03e423288d311b24b548868077051e066409680a48bcf1104aac407980f242ca21cc0bf1df5106e07c807725aa0876469934280f3555c7c184411fea10ec860843d2aa638bc71880bf2aaa00f403c821d01fe15fc07c8af708ca2bfc57d83ff0832234c318853b0a722bf430092d515d62b9458081eb0bce249410583a7120a013c44b421d80f211047fa95571f0602fcaaa843b218201ac21c840b080a087430d80ff01f22bfa10ec5d92aaa00f420d90e30ba2083498389092126167402481df03c607cc9514079aaae3e0c2208ff5017e5554050821d121e439c9e782612126428c1028078921f10ec86084411fea01ac21c84050816555c7c180bf2aaa00f448790e30c3e186c07f857f01f22ccc2328b4111a212bca23421daaae3e0c05084411fea02fcaaa803d011e10ec86083e3087a554c21c841f092215fc07c8465043a234423e848325a2435c26c84370a321d6c338866721cd557647188b307d5556e3c58682a8d313642c29468aaaf556c77d95572165556e01c8097268b20bc9a2555788823fd42bf80bf26963e0a92cc57f2695243e20f85a724b24904aaa890f11660fbc0209557087e11047c19559817e3fd2aabd0cd1ef2113405f8feaaaab3bc421f8efaaaa7431c21f90dea7bb01b49ee5551a5ae24aaa42c1472909155e0418556aa9f021407f554d97322e9c19a8b8eaa9702841345549a692235422e5547974612f45d6554584e60a5aaa1c8392a8309cc05651dd87c64772a9fc12f298d54f603584530809100e2288402aa77039c9935365a6ca04a2a9cc01727c554de1fd946708bd54d60c8953382b2478aa98c12927b20492a97c02f03c124ee223893aaa5b110422e552b8a161c1c3cb55298a7e0eec3e05017aa52403480b85a7203154a6a9485ad0b664182a94d0310b5240baa93c0c507a6163ca92c14b0149548e252891aaa430d3c1aa834319e132066408c8316ce0cd45b54c8399020ce419f8c82a69f01349a780749807059418e8c02992b17b4355827f00d612942054c8196d232041a58c8c9917548464f8c8b066a3252a90d521191a0d04641552186760d34640551f84a64572a8ed03d02ca442a072c0e501c200d2a8dc03d00e554660208096aa2f11040565515807a00ec7275513840e31a2a88c12d0a35543e2d985a91f61255e90688390896255aa86c5a707dd542e35a949eaa13217c4265507840e081477b55058b823f3a9e8c04127a1540e02c94a0aa0303a401a4d5d8862109c6acc7210e3e1ac2592c70f05852c8639e94ad0ede23cc4a74b1f963e356459084b31649356625b84b51ac52c7e6ac8b1f097e3572a7fc83929fb11040574c538b52314a68ac359067e3452a7dc56508c710f423154f98882117aa7bd2df08bd53d696f83eaa9e709546c054f1886253be35a867aa82b1bbca0a4bdb8c0e2f6a957c89d127d360602092ae9afb1c8438f86a69af700ec6bcc04d00e92cbe14b83f525da518248dcb2f123635e425a84b11af935e66bd84bb1b01246e25e891b096e35e2a76c615240953ae030808aa9d331546b486091ae1539e31f843f1121539646894708a6705642488532a9c751d423054e19286045aa6fc4cd09fd5376263843d1129536e266813326ed5366418882f116623441f6845d08fa156c28d54d780b20feaa6ac2770d1d4dae1208273052e21ec43c922f10724daca0d540b84ee502aa69c12f04aa0262a40c04129015346221849311d923961f688e509f9533e3228234a99b014c1fc54cb8ae2120c22e94c9a5be0fb2a63c0410129531632e8266a98721a444c54c183d6181410754bf83b6077c31089228e971f043dd82d10d9e1cd23a4c7490e9610da082c317020952f605c8178a9770e943d454b98c060732a5bc017004a078aa5ac275046552ce20680651279482601f85a9241120661ed8818a9631d1496454af86ee0f42a56c73d0f510be637982f9069a0aca142c7e307721a8414254ab8d361f02a54c6cd0db2122aa53c38514c152963848a60a947107c469845ea943110422f94770159527e328867ea93b1d1c3df5359898e4d62a4dc4d908aa10daa4cc03f04ae025aa4bc43f08bd525602992a12927519c4955491827a5194a3847c387761f0a22dc57708b5523e31e875b0cfd52360cf81ed0461522e328867aa91321a44455487886219f2a42c4df0a29520e2c29350a90304f404a547f887615fc888946b08b951f626f8128a6a311549a8534fa69e2082a3dc71d0c694ee6341867d0e924ee2a3cc8d108b951de42188d8a8eb2244467547382b602aaa38c57908b9218e4318914a8df233c22d546d80764f4c495946b90562362a2cd45907f551a63c48512837706740dd5467917a234aa32d2d70129518e33293531255518646b845ea41319949048096a8bf24aca2ed2d7012d516e2668894a8b318149125457852a02bca2ac83910f1514e2c28516a8a309cc41c9245245a513e005941aa89b48bc911544b86120402959c3db256551262728178a5cf00f49734fcd8482111c7e6544791620fb2a22c6510d59508e3869422a5634ac4449544387de22dc45c8861105606eca20c00b00e950fe1368232a7e309b49f8543d8eb61a02a1dc74d0659)))) (q (q (ReplayFast.packedGroup 6 0xa9415481e2813748fc04d568f82d6478cb46c02302555a2e218867ead131c84391806b08152cce3418b330d014aae04d92ab07d93cfe21f843b1e7d5a1e2af85771eb15a162418e28ad0710ec21e8f38ad030104a2ed45d08bd59fe0ce9234acfb1c8420553e5833a4f92b3dc06b080a14cc929567980a65162b3bd62329f559d621e967389a62242477c4c70c9623bab38c4d302ba0462b37c2ab054e04a2b36c43f00f159ae2b6858323d1599eb3386acacd3120c6c056678f4614c2b32c70b09154e8627493a0acc70fb4b30d2df08c9597e2188680925b520409e882f11a224b4a3852d7a5ae2beab2ec8d108c5596e3ca8518acb31c24160487790ee2362b2bd2d90129595620c8406aca7007c01981daaca3115c05e564f856e0072b26c4290d01592e36786dd0ba5592631e8236ac8f163428b5645829e0e22b21c72301d60baab20c78b293951ee390947aac7f16b4b0d563d918e233a031c44900c558ee38285d2ac730104b1bd623125558d61f795e7a5be118a91ac043246923b622188eca683111c9a0531b84824c6aa90c6f12bcd493e220924ea60709e498148c3888e230a9a7c44b269d320ea908c82a41310eca38425784ae48227e6c0591f9958ce21f845aa72308fc9c840898e460222532c2f514c9045e2668116ab8f47e4ae35283888e4a0aa57c305295d52f61db94bcac63010c9b9562f80764dca077c06d01dd033615180ccabbf0bd4aef556d808e55b2ae7c39b2b9d535e22394d6aacb1814ab2410581ce0412a58c3a12961249e3028926a3a347441f755b786ee56daaeec3792bb949363fb924c964b0c2459254a78e12529a32bc0e72391170e32b85c2959f1c8c56743158dfe0c52b16c29f054258ae3258234ac53156c28b5627ac46117ab12c4df23b9588e96f83eeac430f2414b561f860a0f52b0ec7952c1d586e1f79619a5be525ab0bc4c70a5d585638685ce95472a8c35356138882532ab08c0532a352c0621d8b00a80f093ca03560f89be052428c560d8ca21aaab05c5690926110c29756098b92077ab03c3170e6958162278436a89f233c41c88d1245e09cca279540a9cb1104a72560392a252ea992c483264914162828436ac03131c27f55ff827a4cf2afec4cf2bf7207c49f876e9253095449455f9886e4d7e1f2935eabef00f4a6555f5903e24faa1ec4ff0c7a50f2af9c25f0d0157c601d8205254157be380873090fb1084332485f90be21f2af6c3dd098e110c44855eb80a64eca91ad23507dd0c86102823b009a00ec1908074abd31104a38529988fa4a62190c8211072208c9178320a42309cc9085433a86622e29cdc4c711dd1abe1b8939a8d531abc21486a894cb577c5329414a59f0f8c03792cea767110c9d94ebd8e821dba486c90d1d79579e1a886630ed957963768609251f0bfc394442b886a10ac047928f0505578e37a82b2abc318bc59e55df8dde0ac2aeec305057f1c2415f55db8ff20c4491055d98a1e163aaebc6fd0e61575644482b2aba71d0496455d187721f02ae7c7cb2b9b1cf43d555cb87620cc2ae4c3b10d59571e01580192b8b4f2459e81e0ab8704cc05449ad82ca26b2ae0d245241a08cc1178421001e046a9f0c76f11e624c2981c44d27c24c0a1f8c5190b3a11f41f855bf860e1c340e882c2ab771c0cadd55bd80aa015c42255bb86161cdaadcc30b0e060afa9dac447276956de3878aacab6b253443255b38f2a19faad8c3e307ca54eaad7c7e1244129a618887ed14d156b60f98220ab570dec1e955a9815e515414b55a7a6220a5aad2c13d0131568e02382b7042e076aad0c29505ee0a5aacfc24b10dd56760a59588ab37051c0525599833a488a9e5c03f27951e4e3c986e6ab2f13842a75595856e08640ed559384965092ac8c2732b1f5504a2a8294ab130124ac4558d84e60a52ac5c42f0d61562612d80a4aae70f14ab954b58c9652d2ac3c03b22214a8602992a0ab0b0b9410f52a1a54224aaab5c06b11ae55ac48e84210d194d9e9b384feab0710bc01a558180aa057c055557f8e062982abec7d11a59244e00b8912804b00942e88406a7a700ec9e948c1888a2304580557b8d1e55e643b891eaaef019420355758b2617da9b6c441009a117c950d46b00e94896029922526da4a82ab9c76506bd045e18e8139023502a60ad819510aa214c4258839015e02a420e8009022d55c618382bcaadf04fc9b4556d8422068c0ed460f8b9a1714373460b8e4a248c307860b03fe167400e556b88a6235c467891d118a14c42968159092202f4205826d0bb21a4a231c55f08c555a621f843d2339559e14f839f112d55960f595638b2217929a7c163269d558622c806b0be6101aa2cc03d11a2233c46988b111764b54a2c83eeaabf10fc2305365812213a41939364aaaf17342e28fce8c9318fc324938caaab1944a4d8b43086d554e4a887aaaa1b53dca8654f38b92097c9be53b580b220e445d93b50159224e0ef801d034a0aec37344238c8a091c18e84231126213c43a811b001e533aa12c3c30535230e9418059284a230aa23c4cd0266045a8d6c13f0ac6131c8d653078482191423092a3a6a61992718c03d07d92d06a4681cc966710c433685189603014c1fd4aff840a01d203cc07921992bf612a809695f708fc04b4ae581d61292487c5c90d05242609e93248bcf) (ReplayFast.packedGroup 6 0x3bd43b184d91dfa161428945018a0200147ef52bb84a61da409f92ba8cbf1084458932f07d6197c27d4fdf91a248bc1ed86450482506ca67889504da0c6c2628fdd098a3bcca6e84cd1dea5a3c7734fdd8482234496886450cce1d6c18d88d9221a3f7418e83471dce5a840a381590a2e156c9b44fddab3a3baa6fcc7b70eb1140646883db0c8a225445883ed25a2090433384ef0e7e1d6c23584c507de168437b847d2a1a236488688d725da06ac6cd8d9d1de61404ace85190a26219c775812d0ab60f0c43796d1033209bc7ef4df584ea08f414b4def847a08c26f6c591273e178a40bd5e5072b240c49b40f38c7e22c4718922f25a20f6c12082752c5a506c11988a1112a199cad08297291a002c3a083950e3211aca8d850101e6205a6f4c7132d99378e28088ff124d371e0f280c883fb00f4a3f41e583fa079405f8de283cb02fc0f24d998f3e202a0f2c1fd2d1201c46f78ddf0876117c46888d7119e22ec0f28df50e2722c491d92d107b609d4a018fdc83cb5a246ef843b08be2344458923b119e231445d88d725da48bc9688d990e26017c038868528064864b6781e50b4209b46f491e302b25b5a0f2c6852d12377c21d845f11a222c491d8dcf11b2443446788bb11ae4bb491792d11b321c74389872100be01c41ed86450482500c90c96cf1122199c6f6859d0b5e1684136827104de1cfc10d863523c61adc0ac816b1bf2371cb7184d501ea03ec0f241fd817e07f29fcd3fd23c65ab49fc41fd83fa3de2b79c4c728615bc61c081e0addf000c9069446addb1334a7356eb896e2a5ab74c3ad06f60f32b73c34d14c95b9602185b3049e4742b71c3c90b06065ab70c2a50552078215ec1cb060e0e0415e41fd817e07f2b6fc04329955b762ed88a0adb7117cb6cd31105295b5eb05849309a20172b6ac92b25bf4b7cb1856d385ca0b4c08041fd83fa3e0202ec3f707f2000402e83ef07da073437b847f26115b4611e9424ad93103c0455355842e0844175421d8afe5b020fed35507b601c4b648601043a10ec0d5845f11a2235c46788bb03fa09b47eec91d25da48bc968864528365b3c44a800b2b6a3f7434856cf8c8a090490c941b052a5684005819f041e0fec43288fd168130be24996a8927f0a3c1458c2e83fb07f410e80710876117c4688241119e22ec91788d703563e0c91195b500164eca134c0e305d507f602f96c904365ab48f18159043a10ec22f88d9221a234491792d1008e191412092190cce16742bf81fd04d2077c0cd94cf1ee60d1c9b441fd8876117c46892d12432167432288cf07b624fc0f082a5056e07f47b7967527f63df249fc43b08be23442bf92d10c8a090433383db112a48642d085af11b24434917802f0336533c14f831b06661cfc26281591b865b3c7b784d5099a043c40f8195127e0f2475e56cf82d604a47be814929ba3dea437c25310dd5b36976843f2b6a15b4933421d843a3ddab65d23b087653dab64d67b1efd5b1e46892d128055b0e0ae96c09fbf0bf41074fdd8a4a0fe27ecd3091681087605f821c9f37191412293328be3169c32282411fb200148e8421d8be2114c02f8f9b1f3a08747ee94b3081a3f7c203843f292e5a9e2ec969b91ae2474450421d808616b410e83ee9f3717c4229805f1f3652cc20684070bb24d0c46888d71162247491d8f9f087e22827cdc5f11f3659ee2d3934311a24b4490c4f9b9f36528e91d80430b66093c45994a323a14d569a188d111624b2691d8f708be302fc2f84fd9a8064d54a0d421d916608726f9c3b1050117c62f88f809be308f4b5348a18c965a6a2f8c5f111ae4d0a2f8c04700be4b8cb61967b081a086c04588a108a6101407384070be2191412092190cce16743ad810105a20c5c18782810c76494c35e853b0a962032450c45300be59ec2068405008e086c04580e72d8621d497184a508ce023c1f18453080a2b3c01a819b07b619141209219244608d433385af0b4237cc6f88fd90e821404365857f087a53ec4a788a1119e2314b3a92c8a5eb056497a56c5805e076ab61d4b32cf55b06098936882df05bcb5fc27d24a559ee97194031efd4b26120864508a60f8c0478405159e00d40cd941b046a09b4138967b25921d8ca56568988a65a22b5ed2e324312c4e1298b12ad772b3c01a521984824862adac63f123a4bb4971824104ea236c33386910d1e0a5414b95a12b9e56d4a6056b7899a5adab5cc2750d215ade09984fc884742641fa84228bdf008c0a380b30f4107f683785ef03f9033e07180cf0f415ad613e816f23c54ac6127864525615ace1e4856f032907f683780b903f95ac626694712d57539c46741dd84260772008d4710022233a958d6ab2d39499e120827525624c1c14a95a12aca499ca6056af828e137c28c56ad8bde07f2a61c2750482530ab55d35526655aa60ae84d30a5d108e0988422ad4f0f0c098831d052e570443c56a587860c7466656a384b6593ab50c1472d3f137c09354c3a7ca4d54a0352b184ea090431f83db08924ac434784cf09a2246448f92d1245e2164a0386652446568414a85af0b42067ca61820ead3b16cc1278664ad3709d43475699875a0f32b4bc3c905354a8e95194fa91c304fc2b191ad11c24da2b4ac8c712155a4e047805f008e4bdab48c12f027a41da9f6c1d927d94ea600d93a8a47f)) (q (ReplayFast.packedGroup 6 0x20b446288bb106a21d497685a10b5e169c342833302da09b48f181590196037c923416d8c8a58847e082328197010457e88311166389471082551b0211fc41688c5117620d443a85a10b5e169c2ce868502b2032c86380df88865b5a065c1591c4e38947118e2104aa05ac0b6907527f20bb415b81e10336506490a826f063e016c06580f5092a037ab47d5f521954e7e09d83c3273e21bab00c5632c01570618e95c0acff1394b475649887a159496e55f5801257569a188d1105e51060208afaa7374e6cafe5225841a48929fad06f24a54c161e48198a5df0f9c0d28034a48f04bc863816b20e9085672b8e590429490e3048bd4a3a304bc9f351ad8e0a175288cd24715f9192621f8b1a8c8f191c3244fd9860a0baa7e0cebd0e8257d27a4c00b283137a622496729b8f1a843528634963718fc3474af9a64e1562571c5712dda249621f946e917353eca3393b290e716b411d967e909f225448c48278ec2514a396c2eb03ba1cb431a465f890615c41ed94fb11a2197ca6e452b91a653ea211c1f1044107961d583ce81e70eac140400983ca03cc0048dc68323575444f407383364c12004c4231de2432ca20908901f203fc43990990786431c00481912189002607f88732132431c1e180f9007a0f6c00488231042209c458934907da11f4039907509be051ca4285190ab616343f287ff032e2c6c322852b0a4e2242039c15d109d002684c90c7078603e401e89252222002c025800920ea137c0a390b708a60f8c84c83c3011e01cc86691d1159e4fd4092400982620022439c0f92b3a121c45c482b826237a47e096c28323158c8d6813f1e9101ce12984d68013057403981910012215442593e689af488c4368df48847432c7788423288203fc84480f91056121c26b88b5269222e484c83c315c621ca45cc25b218a120c1208af890e74464862482b8092115c01e808f09b221cc23e83ed116e22e443a882b22222494005804b20ea42dc0b583e32d4202f421b831b04da5922439c4d908ae41d40b581472d42029428c85ef0d5e02f2211cef10846432a427c1310321140630a840a8847510428084232111140626b88b5247a536c86244d7a5ce4312211c0f908ae00f404784d92b3a426412983c30262108c1f184370c7a135c411882725a222c49a483ed033211f42ad92ef0a25135eace9099007a2494004800b0262094c18e94cf10e6213c08a81590a02494a211c03d084622e44159111216d108e1fa803d07b6490c1f683ef0b5e168485b80532222208c410922f117653341fd871b08d24264129864508460c74a6784d7296a0a847ec5441807a48ec2d9824f040a22e491a882b28815bee40383d2adf3124c53756f78926128c53756cf875e1f02079c1e501e6371ab38c14709be0294b678518aa6b4ddc20e94caaa6705742698530a3a3101420585ed08313d5e2fa840a9e1b04c46f4c31d2ce10a6624185712cc5087621d94ca81e708747868f5705324d0c46888b125ce00f446888b107de168471886f711a64b5446b891d25da528c6f49151087e03ca14cd1d12a66081414c88b910564dd2a99d2e5229d474646992d523a2234445892e7229d3d5e9a1821d2a663c34a9a806b1ead5bd643792f5032d5b3e11c92ee9eaf234c96a803d124a002c46888b11c6211f446c910d245e4b44a5182411eae488c8495535843a54cc78694a303fa421aa99cf0d043a4d0c46992d52122474610293749e1b087478695332a6a4742b66c253284947469a1803d0c8a09048e888d10b5e168446b92ed123a234c96a88b11c624b44a29864507b659b4079889509de435aa9ad535268556d60d2859aaa6b5674a998f0d043a00f446888d9221a234c96a922f2a6a03e42bf892500ee002ca0d826d051a494c0ac8196aa6b00f446888b107de168471886f711a64b5446b891d25da0fd407981fd218154ce786821d268600f46f4c8d325aa234491780f9124a01dc005941b04da0a346f4551b8d6e163aa88c72f0c693d5e07c892500ee002c7ab54538c8a0904333539f84da54d27abc6450482506c333826d051a1d6c8f18159032e06442ad95109e1b0874786939f1eae514a9cfd39f28a7525c873539f91ae4bb4ace90e72142499e1e18df49fbf09d46f84fdd83fe0782786c21d1e1a4d0c7abc8d111620a6697390d4845708ac14c4f0d843a3c349a14f3f863a04c45ca4f258afe4da2786c03d2b3a42841e188d725da08f414b826d1bd3236488688d325aa03e42bf8925032e012ca994db589b2514a10ec21d1df2528c77444fd8bda102a10ecef909fa4d0cb36821c9b67094c3b487138c7e199a10ec1ab11a2235c46788bb043a0f6c322871329ba56d477d4713a5a2500c7a88db51b6637a210ec8d9221a235c976959d0e2610fc21e8f3f1e4a3d5c437826d24a605640b5821d1e191c4eace81ab11a222c491782410e2611f41f6800524463bea389c64511a24b4412086670eb60f6c44a84c52806233c45d88d725da144c2ad8efb1fbe366c6ce871324cd13f627e93428a0309b46f844fd9df2140421e843b083a2344458922f265e3f749cf83ed000a506c1368ef31dde3bd42bc84fd24a604cc0b58ee6a73f120c7794fdd883e234496882410cce10f4458922f2b3a4e7c23e83ed000a533c7ee84d909be3c8418e8f08a73f56747efc75b1dd6) (q (ReplayFast.packedGroup 6 0xb746d08da71b56067411d921f1b6e22bc91a8c1d0b3a09d49be8dba915f0b3c16e82d905b6368411d819d243e36dc21d88af0d66117c732944d11a122be11d819d0876010c15288af07de06d464348af916e22bc43a88bb24460fec6dd85d92c192bae16782db2f46087c16c82dd054a2bac6d08da7033a08ec90f89c713ea36dcbb0862314052baebce8aeb138d2bb61e189f081fb031cbd297a3006e027460f80fd1b4208ec5764c1f85b20b3c15382a507120e443c583d495db0b6416782a7054a0f346408da281fb5e8c07e8aeb840a385207ed7a31c360b7416780fd05b6087c70a82d9059e0a9c1528aeb033a08ec91a8c21183e2d442ce833f0316062470b975d18460e443ff83d495d72bac5768077036e477abd1c08d05b60b3c15482a500925e8cbd392f7018e02ccbd681e303b608942e497a4af5b0b6416783cd054e0aac12f80a10012048c7358e3b2f530f0c79f57a7af46009cbd3825f2f515eae220944f12555ea621682d9059e0f3405080c72cde002471d8e6b02620f0c4c757a7811a012415482ab006a0b6c16782a503c6076c11286250c5629e2bd1c049011a0b6c16782a9054a0aac12d81e303b60894312862b2f4629e401a57a380920a94154825b03b6078c16d82cf044a17242ce959d2f455e960048e1aaf47031c03580091ce63a44740843b0af24c1abd0c0a116895e7e0a29448ad7b482c7cd546188765af4a30579d84763852bcdc20d254106060c0818502fa2e9a0c0cb1903022b7abccc0a116f939966dd82051cc95156a2a886e98670a9c1528c23014230ca66cc2a7054a31dc6668cd91992028433c833f175d540e1399502af270234bc9579785b60b6416782dd1c5548369069795919e57a2bc9c04526415e4641c88cf29f1483641c920d1285512616c82dd054e0aac09194492cdd5e2e15382ab02b2056c0b18e3b2f163a22bc7d4672bd54c8615482ab07c64c82bc6c1472f055e2e272812a975f2ebc1a08b94af130524bc1407d80fa020497b57878dea3af2bc2c26101495e0e26f966eaf0302840ab53b18b8e4ec2b5dc20900ed3c867908f1e9f8301ac22983e3011e10647e080252d7500460998010aeff0034a734769827e1da2bbec5950bf108ce19d8232aef70eec92942b98572172c00e5779807e517abbbc13b2eeb20dc04c55058b8e5412b2ed4dd2cb951be2bc946eaee705ac05e541990ea5062bb8c75b0a055dbe2c28486aedb07f4769576b8f121a0ab46c19d1f36533c136831b2d1a02f2443d0cf0eb6221abb4c4e502d604923b4c7690a055d9e38482c4a78b00049d9452b8a564f12abdc64b2af64f92295c8bd0a555d9612282491f215d8e5ea8b5f036a2e42bb0c9eb036a27fabafc6df0f315d766428c27036a32c2badc0e7095158ae0ce962aaeb306d453257579eea5d5601f9084aea74d4c46d4e2d848a06ea715ce2d1c560baaba8c0432c7d5866b0c923aac770f9c217867f2c7619f2ba7c4831ef553462b494d0ae6b14243404095808220bc458809507de0fb40969734ae9b19543de574b827a4342ba4c48b2a455d1e3ca80de8f2714ec25247818f021e4ab35c5792cd55d160979072ae8704f48625741974e2f3c3e58bd0ae7f4d6484c4e5b827a396a08ccd711ada181c62a4115822a0464007842104695cf6272854eae77512409456ed89064352a23c01d27525bb24a1c15b1286511ab9cc7891b695cde1f783ed2e6b167423e8b32a7b34f643d0573388761172b98d05d296640eab97c13d21355cb624190c4ad0f162c6524f53ad0e3d2c2b58f52a6b3160c85241418ad64b7204dc0410282026c3b29358ae5705747ff4e0b9c12382c373572988621462b93c43f20b909e63258278ae4b10342025661acc20fbab91c7770dcd5c863ca8680ae3f1e54599571da7921cd437f81e0ae370ebc356571987660492b8bc14902520dc4b075715862e4b2a13cc04104f15c4e15282a903b55c462868486ae1f52cc807570d8252034c37356ada4421cd438085189fb30a947ec406980d25ab2b85c7f727915c266c084bb25b9366636686d70e3e3662b83c4eb086d5c163b18712ae07192448e8e4991ae525a723ce471c920baa6dcc92303c1102603284089b6f36e46db82eaae034f74250840aadff1d8c33456fd8b66169c84744fb898e13eab55d6ab292d5bb61b68128adaf050486c4f21898e3c82b47c483217134b63e38d2ca78316749e055f587fe246a49ac71d0e3e204213cc44d04f224d404b54c9a74204aa9c9c097106a20b443a8839272650629fcc74326114e7ea64845ea48f23e4594880e9e8759a47a1521585a6040a7e0c06b080930be02085130a2e11f409692aa8d1b1c5c38c868c81bf137c0a4851680bb5a24750400980120174065c09301910176afa80090082017406f80cb228e1d7e9df93ca81bf57d406f90ca82db15a461740dfabea01742d9908880bb0024b47825510320024afa805d2d1e010457e883510ea4bb497185a10b5e09546c0848308fe43347108e2504ea4994437816c80bb0024b47825500ba2062065c25510310176b4780090b4e011c02f95f5219252cc10d804115fa20c44598e251c4242dc12a8d8110664d2441688bb106a4bb497185a10b4e1a1493280cb21320fd49cf875f09620172065c04115fa20c44598e251c4209546c0847f0906) (ReplayFast.packedGroup 6 0xe2a03ec08f00fe20bc468883525da2864088810d00960a9c152878b00fa1ae436d892b10420a5c14a83bd071609743af83e300d6114c97b840701020322410c82100fe20bc4688a1925ca2fd2410c07f105e234403e81110f1653ec4199349106a4bb450c810d059e0a9c1528821025a2c141c583bd259a0a5c4f48457265a4cd2582c07f105e234407e807d0d7224aca7d883510ea2864088810d04ba19bc5828ec91cbe27a49f24b05811e115c26c843707c639cc7548eaf1caa0104b1f49e984ea3b22410c2a7054a0e346da83bd1d9209d414b407f81fa0444086809927962084096812f2f12307c12e8e3680fb04443c58a1901fa01f4086865d009620d4419882f25da21d491e88d129f62d1403f8b0517ea51c421f89e91d292fd613a8ec4960b0434088807d0f1620d450c8875105e2344a7d8b450daa1b9426c8585083b122c289407f8f8a023c15382a5052e286c1de80c9071a017c09692f7083a01fc2c28b05031e33925a2cec904ea4f9463f825d1cbd286603e8111009619445a286b517ce251450c978902d6208441788d129f64b947604be7809603125c1c0a701892d165c182d9059e0f5415382a502221e541c6812d1c66043407e8b4501312e0e410882f11a22d149728ec6968b20bc9954aeb88c251c42c18ec694330b6416e8459128a1ab43d9817493d304f40209534928b4ce48f1482181fa0444086882091134c44b10441d86661b5437282a7054a2e0c50c8ccb1436334c6768c7f0192031437a874106f6017c3b68cdb25ee251403f8889160a123417c8ce280fb012c6e0810d04da1074b10887b105e044403e8795104302649e5812d1cb6097460f441d822201f43ca878b0eb604340258df71d8e15e409e95a5106620bc91e88d109fe1074a38407d85b6044416c828104da012c16782a7054a01f435986b507aa0e2c12e88211cce37dc97f8eca904309b40868aea80fb03f4088810d054e0a9403e8099279604b4097839104ba396cbc18e3680fb01f416d811105b20a04328826d021a1b8c36a82a7054a20d49768297077a0e2c12e85d30cf51d7e75482071ca901f616d811105b20a04328827f08b20434025807d13d256cc12e8b4510421d7c6e98e4f2ef239ca5a2c2db02220b64140865100fa27a433d859d2b660974136810d059e0a9c15283d5071a04b45a28099106a4bb4b1082951cce3a6410296391b7a52cc7584b4584da04340258df715d7160cb10931108c901f616d82d904fe023c02582cf15d61f141e483d514be032403e8d2a95d715e416d82d90502194413f8459021a012c5758e991ba62084ad28e73105e10eca3c4aeb821a012c6e08579269527a616d82d90502194413f845904da04340258de51d02010404b883525da5884763882128be3a7a41bc83727951d7e088878b0ca2043402582cf2b6619ec12e859d0ebe10ec4f48dcb008659dc6f387b3115616146da96e9101d27a602093d1012e04b4a6c475f8096376c72a80410ebd22be24196b690430b6c16c86e505ba2082088ce170096044413182d9059e0f344e288af0189271602580c8915f0f0c15482a7054a011cb498a2514760d04533867903c2021c52741118222385a410c5ed283e3252088c04b021a0b6416783cd07864afc4f880c900fa325a086c23f01fb012c6e040b7883a2392059c25d0b923cf2058ca33066a291a025c04b016202fc05982db05b209fc6fd82731c2a011404682a9054a097c0ed807b010e283c97b40b3809602c405f9793008a0b6416780b701660f3407e82db05b209fc1538ead1c1239b42208273289e5a94a388e3d2f1a3a7a07ec2a9054a10eca818e111c02117c46888d725a24bb490c96cd0b3a3f7205bce551cc65eac6ff40b3808a1b8c36a82a9054a096c0f181db0436173a058c04b017e0b6c16c827f009602c4059804304760674bc9808d01fa0444139810d014202da086c2d9059e0f3416e82a7054a51240b8810d07863334664833f16f904361538e6d1c72056c9a08bf5021a2d12088c2d9059e08ec058804b01fa0f3470083c30222028415394491e7e37f2088c08d192e27c403e40fd85b60b6413f804b011a09846fd8273016f27a403e8c78816708ecbc982db05b20b7473980bf1c0a09fc139978b2426210497680b32f3e09840b88bec81670b6416782a5079a39ac1e18291199206d466c40b180965e4c0598e911ce6191421d80b1017e3812058c23b033a09ccbc58059016102ce00494a31d5a540c708407584e64ac2025c08d05b20b3c15380c70096027c05080750166367c6d3800904c20f34bd48da281675e8c063804b0142023404f8075016608e416782db043e0b6410280fd04c20f3405b8e39078630ca07ed7a5018d02debd180c700960284046809f00ea02cc1028239059e0b6c10f82d9079a385c15382a5063a30cc5a9834b186102ce16c82cf054e393c71b800904c20f34bd48e4a80eb0a9c15581232cde02cc21692f68097031cbd1808d05520aac07e8aeb006a02d405b80b31c2a5e8cbd2808d05520aac5758035009601ac4579515059e0b6c10f820500ea208c41092d510ba234c11d8c1d17ce023415482ab2f4a2bac01a806b059e0b6cbd1821f184a104c1538c21138a012c16c82dd033a06ec13a88150b3a04449be8e471d5e17bc9048e28915f0b3c16d821f05b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c3e48be2976b2ee45da4bc7979a2f1c3048b58922f245c6b44d559aaa13d427c8d649aab354427b8d54a8f30694373546fa8de04fc09890fca8df457c09990f4a8b309cc6f8544d875a05d25f2c7cd17c93d5e03784511ead51260d181dea83b10b428a54179f164262638c5c90c752ece5d98c7121412ece3b2876323252ec65d88bbb09e62eca7eccfd921ee04cc8b84fd9827e04c488e45f9a59e17e25edcbdf17b62d7a6b6c3ad02e1154e2a98b49213931a638f83af1fb105c66348170922f245c6b64d958f8e319a5dccb570c122ee2636d6d71f092f7609790e896c32f743028b6096c72d8c3048be098d35cec0914bc598d231b46ca4bc389f213dc5414b4f87520caa5a4cb49169e2f0c2948bd0969f148c2908bc496932d2c5a4851f169d503e3a083a1295a253c120940e9c1307c405c8e08a8270c4c2ab80832b094fcea33893a917f058c2b184c7117d4f8e3508280a77f196421b53b18086584a9d7d613274b000495d5393aea6525a9c8caa329394c5e01e93bf262d3b1602c84471d891cc639891f90dfa19ea9bfc441289e11829bcc8392f29004e917942104ea004ca0d537782c639521aac1cb06a94dc628584868f771d3c3dd40b7890602dca65536f87b623ba9a8c6b9037948de0478459246d4d2e18896aca683143c1bf879ca6731bbca0a940f126106f60de93bb0f06171c34141bd8cfa19fc2e385c12e4506e60de800503714a9e99692a71e294cb610382051e994cae2d985a923214c769419379247534f6893831d21d5342e68583351a794bfe29d94048dc31b8436e84ea8a07120caae85028b3300cc0d486e10dba1664b834d938a7e05d2635c16302b6447a634cd9318d2180c6354d938c12181c6c94401959e00d420080ed095138b616f82d1043d230632588c090c738b44319218a5bf1104906477da85651dcb99466d8efa19b43c795f8924b539c4924cfdaea6557a3bac27d23c51dc6239847102511b0e6bc8823116258ba1adc609036a334a1aac307057d0d163b886c30ee90d0e1a1833d06ae0d545cf434386862e241ad8cfa86870d141a18b9297f7341467e852917f533c61ab834519e14a6e377929b28294afe19b8351069233ea95dd3db28ee53ea93fd27f25530814953c20d211d49fe79182071e1d38063e78e0084270d04bc34069842601a2927c0912c4948d61ee93ae928311344a0521f84765662643c5c5190d338e1888ce299971bec66540fd808e03f215cc219057148560209754a2d3038ca5e4e4b81d6392a64ac4511929444632e8b2e9fbb02449f9431f853e0c7a0f7d3dd03dd3cfe224956a8c1718043054893adc2224a218c43128253cf6120931c9da31d3c21b4ecb8d36153a46fc15b0aea120c266937711ca5bbc46f4ec98f5e1a9a6e5c43b1b962562763c0590f661154762c6ad0d4e09b42ec93a49d8318fc224868e928723444a188ce9d5f4b7c22f4ead808616b4b304aff80762bfa754c20d08353a7e2e093b0990f06942f98c869af708146bd4e998482488c00291109d03081420d4e7984ee5282736c03d25aa22cc9b78d789ccf097c33e48c18bb609d44604e65954609fa731c5ed279a397e3538aa31685396e11c8d809cab1134a0e4e4b8a764dfa723c4412a1a0004a504e3da55224ea71dc8bb127538e6b7881de9c6f1a841dc87bc9c67543c7c84e2ba54e42aa714d51d2375385e382927f0ba9385612a90b09c235d3c7ba4e09876e0a1a702c7c91a7538063e387cd1a7937fe858824f1f2137f62ce97209bf75a2c28b4df784aa09cc9c94de78012030a6f2c4e50122378e1f196049bb715fc0544dd384c254926e5c83928dd250e42588391285370641c922c9b7b4bb414b4dbb82d615526dbc47d28d136ae2bc947111a24cbc96892ba9b4f09846d1c78b2a1536860a295889b3f017cb28459783ea165c2fd4ced82b650aa45fc44b092622fc49d4ce3900618843994cd986221bfc402873499a71f54b734ccd856252241074ccb85e60ad2641c62123f1320638c85911bc51b9637286d509092e566408c83172a2e2419b8b8a972b0d2419e8b9499932e3c19e83551731321e329859a98ff0b9490a4c7980a610eca2c845e986713649a891691155307e869813d1efd307602393e3011514f629e8537086d2fd63c4950a97cf15ec9824b4588ee03a406a4b058e021cd2575c23f2b4928660258e7893d3524c58049c580d6114c20342a985b60b3c13c82a90b92089243ac08f08b24dc48f14873a92e2344a2e922f1043001491142a985520a9412f93cf013a078a3afc20710e51b6e106936c84f30aa4152804904be076a088c23f04f10436328949a81fb0aa415285c9282d0206911827500fb21b414a404b85b60b6416782dd00fa38ac03e8be70012012c4e28e4f2d260f8c739955117ce2714025807d0012393cb49842d01fa095404c94d3025a59bc71d404b8096032407e93cb105e234403e8be70012020432282571d1a52cc4958e72810303f403e8be700124f2c41788d129f63a24040805f08ae02f40b58e3b025e4e4474a408181fa4f2c41a887504da3e6a03fc8d1119e20bc41c924e80fb012c062807f105e234450c807d010259b4230858304ea3b42040c2d9059e0f5403f882f11a220d443a92ed1432044408682a7054a5884768843f27ca2bac733879504ba) (ReplayFast.packedGroup 6 0x5f9c9608547096e28fa364c715148230c45fc8b8919f6331c67b8cf501b21bac0f483a30c0e30143e986c9285e1ca2520c6ef053a1c541598885148231045f48c2b15bb07b4b1f4a418dde0acc442829d0e2a29046048cd103d258fa520c6ef0566221414e87150e4a2ba40f5963f097e333a4b4c69b0d0a2c1c4b58add162e25a45818b1115de07a43038547161e30143e986c7282a0e542f145478d2e14f2180cc1706ca0ebc3f897e90a8e0bd41808b068a8f305c1b283af0fe2151c9608a4112d6163c2c6974d0f6e1af2520c4b70b1e163429c87b7147e5d3435e45478e9e1d4439d86dd182e0df41bd836506660ebc3f897e914820f54169830d17fe151c60293e11735301625f8de31621151e1d787f1182e0d94520874f0dba1d441ea82d317fe0c3460285471a39290652084bf12d14f8639d8725182e0df41bd836506660ebc3f897e915d2151c6f184bf15b9378e25f8aef160e2c5c30386ef0fa613dc9f087288a8f1d3c3a88715182e0df41b28333075e1fc4bf48cf5187a290c5878d21053a07acaf184b7110a3464b1f8ccf0d425b3c2a38436982f1fc41e94bc9982e05f45e44bff8d3652ac6f185fe95d3302c60284bf15d12ff6021939e96974d7c2e597c8961307ac38c8927120a559c06c80dd1612249c47f9273036a1be415a4ae7924e23fc9398b4b15ce2ffc25f8bfc96971be40da82b1067e2d2c5a684bf15b15fa61828375079d5f9e29c959883f31c840fc82eaad33188c20752c5a58a5a62bf2c6a703f21ab2bf1c13f1ee55dae2cb85fb07ce00d2995c44112861182905c6510d661a9a6fbd193265644ca26bc3c5047a135a362c6b92ed516fe12a82731bee191400280010462482caa045bb8b761b142df57e182c6515a661c241047e08ec7ce4b6786822d9a660ccc119855f7e32884591afa4d7c7e79236afbb5f2c91b4819847e2062bedd32327955f6622092daafaf235c2324d899b0e36243ea8d38876b0ed419852d9a5b24f2abeac5652fa15f4e12a945cafa34b6457e57cf8d66527a006c8390c7e2244006922c9b2309cc9254d8f849a517269fcd8f1b221f5469f533f8dbe1b3c3ab933eaf9b1e2c35c8682998b0b5416881789983330464f87c7193933063e787cb1981330e6628ca10faa330abe5c4db0866109c74f4c3389b216146198512af930c1418681e0af8f043c44857c5885e0984bdd867eaf875eec13094bcaf8300f4b1357bfa7aa497a764c42f07ce0f9421285cb0c2a3b2437357bd8eee1e0c9af573b84be56e4594973b14c55eee3bf879126bd5ee61e18579174d5af6b5e8294a88700f4a21557b847655eabdbc14b2e3d56ce16f82d104494f0602087952b6619ec11c93c095cb150c57257b583da1a2c0e657b3875a05e2204c7a500c61a4c21085d90a5a1244204548fa65e2254a4784feaf63157c26394e2a69b09549a657af80ca103404557ad8832558243bc877292d53de22094f68a8311d42a084eaaf571d0419157a78936102a5f1d7a717c61f445e657a78f9e1f645e84e6d809a39b441e9516af4b023402284008be309cc2f8406f80de17d4203557b84ea55eabd1d4971bda2c0203ec07d243d4b8e13b890b122a4b8caa988c710b2235c4a082970fa2557a072c0e502012c4e3228b128d8708243614821847e208457d579f883254f2bcec77f0dcd5e0e32885890b1e4d8e22a86b526c50e6614e8399242e5e0abcac7e129395e2e1888732af130c444028b04af0f0ebc5a1574d821a5d3429e4269876e09a2bc1c6f5069a0ac2bbcc7012c0d54061c2927ca8270c4ca0980830aae06ac1728a650c020892a1dc3812f014e9e38193a686171c0c18582c281db03b4a80437386e650eabaec7bb252a19fa6fdc26102961e546fd46878926108420f85652eba23c4296868729f6519c1fb575d91aa53eabaac50d09095d4e2858484919b18fc22688ccacab01ac22996549c9339243894c4b98962b6c3e587d50fae363ab9dc7c714d54d3631f86651216245441c934d245a000404b49398dd635a43e3886b12724a3ab91c277089a563a673c7c70f92339aadec6770f8e299aaa9c43f0c7e242c463868d122a216441c8277128248b405782972b420e6cbbf85272b7a1d0caa95707887e18fc346883904ee250491680af052e568439e839b2efe149cade9552ade3011cb7056ef8b225ba647f88eb0b7939269718e4890db21b4149529b85ea4a6ab73d2ed2d2d5b5e0258e22ad7b21ecb52d22f2665513e220944f08bd5a461398e0cacdf09ccb5e938aaca3152c1dd80eb0f7e1b7c255563f8746036444756398a822d0ab12cd890f8e362ab06c3e50a2e12320ecc1d903921c3415293ed086a54d4b02c75926bd088616f822098b7316c27c8c6eabf30eac1ea54d9847e5362accc3af0f7d562e1d787ed07a95576aae8f74ab0b5a44ac18f7aaa1f011ca874d55826641c25d8cd551761560e0998f6eaad708ec8a3555d827a42aaaa8c009018910d621a9582aa6b10cc2168034aa3b0114a9255159c5a0f52a87c2112891543602280a4826f436409b8f84a9b308ec7cb54d3886a1a02a5ec42f0d012f5eb26965f0aa92f4e13a924a86470e7c1914b61868e3af25aec08501912d6e5ad8b6117ad2d6e5e98b5b0c062d725e9c6070c122f4aa50c4252b15524e2e486349ad30bfc0f4820e9773)) (q (ReplayFast.packedGroup 6 0x1bfc6848d6b053a0bcc18b82131a620dcc62c82f1036a0e648fe8d730c3235bc38c81eb2bf2338408080ff0a8e01c443294c086e70dcc1ccc213133634c21b9d5e11ae5084e3818d090dfa35dc37482ef069a0acc179821323fa0dcc62c862f1ae50dce44288fd06e63044179821323fa1bf46bb87031a120bbc37f8d6b0da606d46b986191ade1c64ab281eb07e60e64a9d80dd1abd0dceb8a82f28427084c608818706e5084e37486fd1aee1c0c684834d05de0acc40e89490f8a0bcc18b87011aae1b54369871d01c60f441098d171ae60ecc4008d67095a357c8f0953b0a924f74203920303f225a462c43d18e02355c37e8d7709e60dce6b388011ae50bce3808d570da62c9c17983d11a610bce1798b270e02355c402837287a312c40c18d5f07a23042179c2f31a622c9c2ab81831821155e3808d570da612c46af83d186aa0dce25d8d6686ab03ac3c942f38e06342459386fd1aee0c448fa835505e6222c40e88f712920f441b98ad318210dcead5837287a3180437f8d6b0e0634243808d570dfa35dc3748caf0cc606dc2dc85bb0d8e120c3b94373964e34241798885113a2ef4bd58d1706b70ea41ea435586660d0468b83a907a10d3e32296bc868b02e4062431382662d8215ec0b904fd022669880891a120dcc1a28caf06260ccc1a78d7706a60cec5de8d1714c20af43678c59051a4ffc670434fa94e0d545de8c5906721a5a189c345195e022468483731aea359c189838326f60d6a189c345195e35d40448d09062624c44798d311ace1f646bb880d0dd642941b483811a2e2ef427b8ebc868b0dcc6ba80891a120c4c49888f31a62359c3ec834f0aae35dc40686eb214a0d145de836b1a2e1d04120876c868b13dc1a2828f0cc63164adf8d6a8aaf529c574434f86a20d3c6bb94a717790dce97e8d668627359c5218d311ace1f641898c5906e60a3c657431389660c4c6af40899aea359c044835b8972355a189c08324c502266ba8d311ace12fc59387d906b612cc6af80e7282a2b9c37782fb011220744a4818d0aea2ef452085571aee203462c8ebd214a0a3c68b836f195d02263008a7f056206ac1038c59062656b4044435b9a62359c1ad8ae9831a2ef21adcd7505f61bbc573893124e60ac40d584bf164e0ab43ec941318b20d6c0d88d731ad632bc33a80a104cd2b9e1a5834d177a29046bb45d78a22175a520c4b91aae12cc288870714810dce25c95e51aae35ac0eb8b24823f047c1d9837286ab0e0c1aa4add8dda1ca2524c1cb2ae1290e25f8b268a8f035c0718547111d2906244846f1abd266e4018d7286b734240da8d750c120d6c6bb899b14ca1f146b982f7051a35bc670869d051e32bc33b86bc93370d6c6bb83350692345c65786af12d30a346704875860a0dd41e64697851a345c3578ce08a8f0e8c60844a78dfe338a17bc2f70b2207ac0da86f90562221444588fd11ee249c2f285b9051a18fc222828f23b65a543334301a7ba102a033c06701790bce17995e282f30c041d787f1243a305c1be837b06ca5fa438f96d707aa0c342a3808d04c2096c35e86a10d2e05e42ad84a7024e49c48ee88750b1a163c3db851926be11f4385899b147e42243de89690b66432a4b4ca2f12d2277251fd029216245dcb3791309337119446888cf116220e429b90b112d74dfc7f3453787da010c843906d19da3f8a253c5372f0d05e63f88c170a8e09841d797e906f605e4180809f0d821af434b869b0d0a02341ea8311061a0bb416a921d12d6188c253899b085a5e1ca4d8a410aea28fa520ca4123a6160451f4a418afe28fe51f8a4114862c2462e8af3096e318a521cd85166e12dc6bf4a41982a2b9c5f54a3f97922ce24cdc69f075e1fc41ea831105aa48742a892712b320f943679748894f1a5cb1c927123ba129a4b5c7f10d7a1a5c350808d075e0f54186921d12d658e49388875004e022c063496b8fe20ebc1ea8311243a2c7a4b4c1b5137205f44bb47bd930a262c0da899a8a8f0ebc3f883d505a60c0406480c50a8e5b3c1408d9e8a8f1a844a24301982e0dec1b287f1075e0f5416a92c70602151c0b897b300621514938454786021a841d787f107aa4b1c16a921d182e0df41bd83650a8e1efc2a2853f0a9659fc93885170f7a265c4ae84b513311ef6ac2826100121d3e6aa90aa8a9b1be40da8ccc8a8f1a7c34b87b726ca05d2180c3af0fe20f54188921d182e0df41bd96cf0f7a54a42a385450a961b3cb06891a82f3153418083af0fe20f5416a921d182e0dec1b289690e9e25ac0bc817501764d924b5c3af0fe20c042a6921d182e0d9429f87b70a8e290c25f896a92d31efc29f854b12d22c3c2598b0c92d312dc25f8d188a9b0ebc3f8830107aa0c4490e8c1706ca2c542a687bf0a7e152c68f84b51a35153660b83af0fe20c041ea831106ca292c963875124e2151e3a78751075e1fc41ea92c72d9e153421b4301982e0df41b28333075e1fc4bf483010a8e1cd467c8a4b18163494524829d05e6578c4428a3f0dba1d443a78a4119aa25a46918bff05a64b32520c7f10d425b3c9fb8282947f38dc3de8cd50d36348c4b4c71915b91cd618892cc8d930c4439a45478fe2305c1b283af243a0c0458a873916150c061d787f1243a0c043de869b1c6e1efc60b837d06f60d9419997e907aa0bb418689690d92) (q (ReplayFast.packedGroup 6 0x36ee53d8a7d0faa1db45274d8f94f629f43e38a7e8bb70f8c73a85db1d2d3616111822505ae183a2a4c549141935fe69189e49aef0f9c019801f297e35d637f85d29ae729cc3018a7a9adf2b2455f8d6d8c0e27826b5c42f252e1ccc6afc6ff0cf5347e68f8ac29aaf28145008607138d34963e58a629a47273c3ea89e29a3f2b043ea8a5a9a3b293c53d87d514f9346e5668ac90f9e297a68cc9e1036a28ca68bc57b0b06460a684cacb15921f5452f4cf999f22a9a67dc43b25b533e656587d3159133de3a38acd0f9e2b22668cacd0f962b2a4a1c62714f10dbe1b7894301910dbe1f1836f2185305611f804104e64ef2521c4470b7d045618e811486df433c66890b500820dbc025843b299633dc12a8a43125615fc46892e1105e22c423e94c707de04b42ce90d906de10b41f383e50a325c7c60a4cf793ea5c240428962999f0c34afc4c2f94f6305e2598a6e97ff25bc25f8a7a86df250c7c28ccf085a00c41b78c1708fa5c5c60b8bff2169305e72d90b486df420411c90b52a3220c44599299025e42d461790d9182e0dbc11c90b52a3220bc4688ccf085a33dc1c385130ab65ccc8674cf7885a14643ca8008985f250c276814f17fe264a1b7d0b5199e08e421683e707ca0f8c1b78eb11d66410c8d7844119ee46e43c092dd0ab630ba67bc3e306de410c8d78239216a546441794e486df08e485a9519105a20e40208ccf19ee483ca15815906de517c88d4cf7847242d4a8c882f11a224ac827436f885a0dba0c2c185136e063c4d84cd5827e02aa667ccd5199d338e38481e099ab433c6688239214a0f0c09d809910664d2441a92ed004e109414b826d017a05647924cd192863e12667c0c51287250c8674ccd851e29e4664c62b13c132be2168031131e0d64bdf8a6698bb0c34a8a4c59944a0d0451d4337866e27c419e8a24866f0cdc19a89ea830b06140c18a56928742d462c8caf0d821af43428943199242924a1c3e3195e00244a19043238e3174a5195892281250e62c8caf0d7a1a1400486c1009610b41f3801f07ca10ec22f88d1119e48bc4588839199242944a1959d0296549411c8cc70f02146423e83ed17fa001400092112039331e217842513231c8417182e70e3e4c024a1cc59195e1b0435e86851992429421d845f119e22ec41c88d725da0024019801f199a331c4c880a5028a0ddc4a1859d03c64e2c6674991885a00c411c80a106ca05e414b812904da52842ec861b29ae264482c81332011333662c8caf0d821af43428cc9214a00240638ccd19a2274410d808312de060c0c7877d199f333c8344cd18876117c467883900120a34147921313ea41a412d8ccfa9464072666ccaf0012031c62c86c10876117c46788390c6202142c78ccd051a484c7fb4ccd92c2063c4ed4cc986660f0c1e98cc7949e4a1c318861b0c5a29644e78a5b14c6205e40b8926995f316400f8caf214a0f4c1e18cc90876117c468922f199a331c9e780a5131e08e433b813f14ce454c1a396d52c5647b435991ee998f32bc1e990a50786331a666ccc90876316422f88d725da23444588caf07a642941e18cc70786293c216801f07c602944c782390cee509414b8a670a322fac1ac847d165228947188bfd2792103c5358a630c0224e2664cc59195e0f4c85283c3009610b4016842507c63acc664866d198e4f3c28c8517228211f42ad80432cc533261f183d3214a0f0c8dc813f131e331e050823d13e132be025801f07c6374cbc281451c6a5f0c2ce90c3128710ec22f9627007a436477e9081017e250c7fb4c59809632bc62c8e352f8932be53c8c59195e00240638087010a27844bd89bd0142280c147828914be4a3450d49bd803e00c4052899f02fa06244de8a5f06ca2f246b64caf98b20f8c8c091a30876117c46992d5198e5624657913b206a02fcac38f34998f02841208a02995f0f8c8c095892cde44ea62ec441029605148dc920d221d316685283d30786297a620c43b1b1d30c61f1840e949b299c51b8335149930ae53795b112dd305e1f190c2982b3b3c3c04c1195062a2c605c3e507c612fc25989712a762a02604c7050b9d3016249855d15212ffe24190d897f312bc25e897297d7263c51d834714cd075622b808f09c64efa0e2c1c503aa00d25e4c2d525712ebe0329724973f2ebc19a834d173d040e16e82cf02052ef604884df27992e6e369975e96c322cc469973286df00c4092836f02552ce6243847a966f0aaca9840ab888601640b180ab27be4da2593c315297d2c9601e9634962f2564a3b949685570aac069860e962b12946f29326962333245b74b0f8b923dfa586c12d121a139c9ea4b0b82ae2edc2a3c547027604fc7bd4b09afca48143534b0780922c0e02380c895e71fe4bc54aefae5a42a2574c4e10c1d2b9e271860e95a709cc8194a4384a24292520c90d176d266e16f85fb154525a622584c71e79226e12a972304ee000488c42c98b22216c44d82c903991e4e3a386fd0fc21e623b6c30d25991c0e1bc87fd060a0792364c1b30cc61bc430495e5126e24c447b88f30b721b1ca904697aaa61c4a2abc6ff0b9d152650f87d51439151eb9797e31f490f4627284571b750926124935d15f90e6630a957481c7039c071855886e71c2c93042fd85fa083ca448cca8427266c10986c885e72014b0342138e06) (ReplayFast.packedGroup 6 0x10948278a0c90db0f3c211886d0e6318b452743cf879e125c12e8423052607641b78e8f1d1a423cbdd8731144a06d452c86751aea3422398c42303b20f3c24b82611f6210b401883690702263c094812f2201125e1e78423052607fc0ec836f13e20a245068a5f2dae125c74797bb297a299c6bb8a630f8e4504535449793e25b5c0ff886b04763944bdd894329790f3e211829303fe125c4f8873110d608f41e7486b8066007cb0447318846125c4f881d9047a458224bc4970e62098a1cfc39f11ee0374166473188461cc424b829303b219740d581d714b216ec47d886b241a28344b08a631ad201c40644961885e258439881d70cf6248c30c8d96a41b07640d5865d08461cc40eb8a590b7623d447e842f12c219ec1498ad314b6249c34286bf1b2f108c39881d714b20a4c0ec81ab0cba16ec52d88fb10d607fc1f193c914c618e417f94c100e21042569c3e707c61a746cb4731892e0a4c0ff8033003e4a1414981ff06de10bc019801f15a6078486c86750e623422569c263092f108c52f842305260dbc569849714492fae84c831d21f52b4e33a8a590cee097c0da8ad3224d125e211867714ce19d452c86f104be0a4c0ec836f07c656e4b9d8a631e4a28ec3e9829f0e82295c5f583bb0a7e2f4cb2894ab0d0a1acc5298a5b190245f424b919897d728ec2168031136204ac0508beb131e042c87a51efaec206c40d98a2ea38f0c141614d1d949e34743138d08a347189c53e49439286347631186211a39250e4a18d08a2a71f5c3ec8ad09aeb10bc1f3867f0cf609746ba51418d421afa7d2ce1f1f4944662578a90a1b300cc00f85c903c13e967d290948527108c1498703139e297c861c631149d41a63839752a09f02f45054f2594c629acade8a5e97a70dbc5338a630f8e1f4c535952914ad2b4e53380a117d632bcb9d8a24941709d456949618cee21b652f842387920dba1e7c23b224d0a4e381836f085e10b41f28423061a258414983cf05c60b641d783a90eb24a7433d86310c5e363a149c703084625845e98239077a10b41ec803107c609741bd8365025221b489790eb199e3c9489c82750c9611141498a0b13125f1c43c4f25885e109435986ab0c2e19ea436cf250e06108c4b08bd306ca098411c830d077a10bc21683e5004e10941ea95f905b20ebc1d68759017a4a7433d86b310da3ed46c8903290db487c13a886c9e4b108c18682e307a92f4e217867f0c4a52f24b0c423061a1c0c019801f12c20f3c1bf837906fa5e1479296d70d6619ccbdd81e31d2e39445e98dd69e4b10bc33e85c91e4a3e9670d97ba9e4b394411d8a0292c30b8c16c898488471c0c1f38033003e0f8c4b08f2513c25b5c35986770ce6271c4ee81df2bba272c0db8e512f760f3c16f85ff08453c964b089cd85ae0b3c4c2d7bb07a52586381836f13ca2784359898513c61f1c3e989e713b60ebc3e0853913aa4b3418784b712c1261638189e113ca076432e842f0c32188418889df0d0227742c886f10b6e23dc4a3898508460f3a4c2c31106660dec1b28985139a1d043b984f9160a274a77ec9e1061a297a6b5c4af14a134962578a528e070764857442393be009c21283ab075e0eb44e489e7294202f43458ad283b30f9c1f1860103b235ac6928efd0cee1c0c79284230c1229d490d89d08e070f9c1f18ac1140a17dc90d869d13c60a2450e44239ad63bf433986772dae0764300842f07ce00cc00f802d084a0f8c792860908461c7c3a38d432f7649f40f187031e7b1a6c2fb470393be021c11144238ce619dcb6b836f1f4a1f3c79e904f13be108ca5086be88470c34019801f0e06078c211504f87ce0f8c39085fb2f76402616992549f4b0f9c1f18ac52436279a79ec3e707c6296c90d89ce9e4b19ccb6b836f07ce0f8c55a87210bee17ec34d97bb05a60b7c55e83cf0f9e296277ec3e30c020f9c0ec8d6b1a4a3bf479285f70d360dbc2078d8e9e4b0f8c5608609156a5a6453a4efd9a4a35ac0ec860106de3bf45608d1f1586277c3e3830d259a2b1277ec3e707c617dc1f383e324361a6c4f189e50f8e279a692c60107ce0f8c69285fb05a64b4a767c9e50f96279a692c60112461c746b596d703b200cc00f8a311d9e19dc339926d0dfa5eec0ef8a0113be2bcc0d88d2514b53b3e30081d906de2b0c7678ac50f9647d452d4ecf83b22b0c6b58601085e3b3c52d84a702f21a02767c36f07ca0f8c3eb8aa123fa57bc4bc8a8709622a5475ec539094538d621783e7084a0f8c4cd4d6b8c0207641f383e3157e17ec1698d6b1c6935b66b68ac883b30764300842f0e62076471acac90e4e0dba6ddc71f0e8e4d7a0eccdbb03b2180471a8de31ae53ac621784251cb71db418695f90d6138d6af08dbb83b218041f18dbb0c0a103c5394dbb8c020f8c20789d09a4b0d2489341d98cea17646dd86011aee355c1f386bf03b2174c3868d250c0e28d46bfc1b1210934961b7872713c5331e3038a7a83b319d42ec8dbb0c0235dc6ab867306de0764a508cc71afe0a242a44cc7aca60c1496644f389e626620eccdbb0cea594c2ec86011aee355c339836f0d42331c18281e506c60762663cd7f0c0e2b446928ad483b31804016802700620f8c0ec8cc7047e375c6c780bf082536ee339836f062a38d43008de31b7538d6300836f1b1e378e1f180870825)))) (q (q (ReplayFast.packedGroup 6 0x461c283870066007c37e862903c60f8c4888a2d146627ac92690b1158e21b43308967139605148f790eb225e44cc898818308760042488c385070e00cc00f86fd0c52078c19982ef0df242c41208a0313da2b1c4e391ef22660ac432288850cce227448894b1247a537a314c3e70b9e175431496528fb71bf40ec87970e8e0ab43ce838514720e1c50480330e4a0dbc00f87db159a25548588ac7265e52fc4f397650362051487594df22651f5e37e81d90f2e1e741c3874706de1f445048acd158e0a3c4f342ad86b607641b7898f131a26644d182ad0fae1f444d289a70dfa1d1c3cb42ad9332268c15693c913150ab64cc89a3131a0d6c0ec842f084a0ab450689a50f3a1bf43cb93650e9a0e2485890ab20e208e426684ff11ce19149784a0d931a276e0ec89cd90d60dba4e0c761215526664c6835b131e0dbc3ec858f133126361ad898f06de10b41f383e5004e109401889c1139a268c3ec87cf1332269c4cf871f050a481c3a396d7017a04944c1878126be2ea4384898d13160cd487a815b203d27361ad898f138207641b783e707ca1c744e689990fa2269cb6b87810f2527361ad898f138249344ae850b132610b41f283e32d5a0b5499384b1132d27061b7842d07ca269428c87d5134626f6380848a930f2b2456687c71595259670d878092c300cc00f870519c523ee1d5971a90d742ac3dec76121610d6e43583bd085a00c41e9835b2b560d9409487bd07aa0c3c4cf8efd253e096c4bd9085040a26f405f8eec8f7b10bc01384250f790d6e435842f004e10941ad83d50f7b0eac1d783ad0d5a1ef21adc3d306b60764019801f05ae0b3caca88fb003e0dfc0528cc312c123ee1e9801f06b600ccaca886b03b22594a9288fa92cb330c50148fb86de21ac188858f19f121ae1b7801f10d623ec1e98965014a54941bf898705a60b4418689c105021a842c789429383163c1b78d17131327f44ed82891425261e5e4836f085a0f9421283e3259a0f544a183ad15f2162a4b2cbc907a621ac1ad81d906de10b41f2842507c656ac1be817912861af44b283d5075a2be42c6496586fa05e4217842505a60b4418789650d62186c6c7496584fe02e44b289870f8e27044bf817d1349261e4d18985937e05f44be4965934e26040be89c291f721ac1b7842d00620f4c47d95ab06ca0df4094929f134a268c3e38179134d23ee47d95f905ae076443583d32dae0dbc17f8a0512c2281c3e38a090d421af24b0c3e707ca259247dc1d906b621ac1e996d707ce0f940138425018a02f41d683d505ae23ec17f8a0512c2281c4b2c37f0f0255744c3496186de1f4c3e389fd141214fc2c648fb85ae5b5c217842d0066007c1b2837d02f21d645a5826690d70c44afc835b0c3218b401384252b160f54a5083ad017a21aa440c53f155121b670a8dfe879f0f9c1f18f3c86b70f4c0ec8027084a0d6c1bd837f079e0c341ea95f90d8221b21e7c1d9079e42c43608703940616de55b866315950f3e1f38033003e0f5c2e782bb03b50d6e1e790af004e10941ad85b70e060f54afc886d875a38d43ded04f14351c0e1f383e305a60c342fd8d6e8b6f0764360435b92460c4494b835b07210f3e0ec83cf0d82267a1e7c1d9006210b41b28129215e1b0494f9589210a42c41eb85a9156d0bfe12090b0856b38ac7ba42938e0e122a0ecc703056a1acc0ec828303b216dc1e782b50d660bfc1b78a0b143e28743e387d31442284c1d796cf0a7228441ea830f096e25920ecc86d0b6e0ad417f829303fe007c01381d906ca0ea41b394bd014a188c1ea830f011603220ecc2b50d660bfc0ec866d87562204afc41d9806210b443682ff0b6e10bc15a96d70d660f3c47d836f05262584336868106f604a413081ff03b2009c21280bd2a520324038929f0f7a26944d189891272269a336c42f085a0f9401384250cda0f5416b82d3253a0a043ac95290179258635981ff003e009c4a183af259a0b4c187828102f252f44b086231a2e022ca9280c892c3284c14489fc9287250c4b08ab30f8e2aba4b0c7cd0fa62b5a4a1cad115aa1f2455548fb90da16dcb6b82ff06ea0c14a5e866d07a921b61e982fe90d7282c507466d885e10b41f282e3075e0ea43ac929c8b6f0ad435996d705fe108c14981ff06de10b401684250cee19cc43595dd23de394489891392f7619b489391332c66235c9768df4879f5b5c17f871d130a0ad417f84a706de10bc21680310d020f4cad5836504c204a49a5858f1a2e56144cc42b5885e0ad433d85c705fe0f941e788fb0b6e21b494e45b78b6e0f4a47dc2ff05b20f52436c42f084a0b8c1738d7d1d2e0a042ddc275143516de217867f06ca10b493d8758892f25ec25e8a88879f10bc33f82ff084a0b5c167935f07a60dec1309365253e267a15ac2ff052607fc15a886b139a0bfcaee8293140628cc14481b11436393c72897bb03c90ad617f95db05fe0df4804829303fe19e40ec865d07ce10941f18635079e17fca2283ab03ca5fa41768a33156e06d437c85bb11f6207415a43cf852607fc33c82ff075e5fa486c8ab714660e7e0da908485ff108c52f8293084621b453182ff0e2a0dbc24b8f25079e076432e86770cea1acc5338a5917a61f4c37589b114ae250c5698e372ba2296c3a9853903d6164451d8a530b6e0a7c1cf4943804e) (q (ReplayFast.packedGroup 6 0xd6e1f281d98e1e1232008c36f03b20044096850b0e9e0dc44cc90b106b6270456b435b86de0dc41ad80110f96262c0ec850b06de1d3c1b8835b19a21ef455d87db146e00cc00f831710da5c741cf8ece86b70044096850b06e226641ad81d906de21ac53345578cc2297a1b8c3710a161c741f383e50aae142c37e8011025a076421680310f321d340949095026241c24e6d09520e204d47ba496ba16225ac854474f8fb60d6c4e6874f14ce142c008812d03b20dbc1f383e513322ecc1c692690e02294427c90aa939b142c008812d03b210b437e87471b761e5c4c6c2cf2d591d3e2858011025a0764216898d2ef214644e68011025a142c4c69779085a146454690ab09ea2abc440874e931b2634008812d0a16276c4ccc42d07ca26f428c498d8022262e0c4897e92cb0c2cac493a68fb74f2428546638cc62e92285c011025a0d6c1b7850b0846298c53387c70fa629ac52b888124020044096835b08460dbc2858a6714c61f4c52b87c714d622040ec90b10ec21d8c21687db136214fc2c58519002204b41ad850b0846299c1b78a630f8e29ac0ec90b10ec61d843e98a5711021f6c4d883bb0a7e1efc36788a787ca122a3edca3b025a10b41f2810b21ea43f43ed838c91170c1c1614881885a00c4094888102490ad6096842d07ca0ad43edc9210a31142e1b787db114e0f2415287091b760044096835b03b20dbc00f8a6b0f9a295c44580a507061e74530850b12da12f4528488b80620044096842d03b2222c094929e92231c1c1f28484914f0d6c2118a25114e121c52884bd095e25b4ad88a52914f0d6c008812d114e425419f8caf14750dc600890ab1aaa07643ce8011025a10b400f803102520dc4052955c914f0f9c1f28e1f12c91f6e008835b07ce0f9453187db122228d41a58e1f1c36229a488c01106b6298c0ec83e707ca0a944458a4b0672387c453c7812129222e384874d06da1e623edcac90022222c3a687da911707643ce80110066007c3cb92890e122ae451a87db06e2078c50281b721091f6e855812d085a00c40948d548fa30f9cb0a47bd87ce1bfc31085ce8e632a9c3ec8ac880230dbc1e480108e4f2a0c55584bd095e25d4ad88a908cc7198c55987cf1555198e3ec87d115a9198656687d1154d155e3c082cf24410ab653981b387c618b4207401186b607641b783e7036600442ea83d70e0a3472008c011055a0d6c52c898b0cc2299c287851114ae294433189cf158e155a331c35b14b2198453381d921625b5c0d98011055a0f9c1f28663070e1ef43c091ef1ca1198e1ad82ad00221984533851114a2143c52b855703660d6c3308a67055a00442878a570cc628940da912703b21bf43cc874d147609ac19b466386b607641b787092b721e6453187470f9a29aa330c1d921620d6c331866113e11be625e896c8cc306cc00882ad03b219840d982ad03b209aa330c14b04cd06ce1568033003e06cc33086f90e4e0e141c381e28df30ab401981b3003e198471c833306b629640ec90b10f7a289437c873114c6263459e47bd870a0e04533866313e11cc652c81ab07ce00cc00f83e3144a0784aef861d1116296c47b86030b2216f2330c36f06b6198453381d921621d8c84a472786b606cc1b78d090e4e4f2448847278066007cae2466183660044156835b0a1e144452b8a5114be0d6c019801f0cc212e4531926d1b7119861ad87310aaf12e453141b380220ab41ad81d906de0f9c0d985570a1e1c143cc8a570b9e1d1c53587cd14be1884531455786b607641b78d1d14ce42c43b183e722c2173c37f872714c506ce156835b03b20dbc0d983871316347436041b386b6076417f89f080230ab41ad81d90066007c00881b314ce1e741c283870aae076c0f192a514bd155e1ad81b314ce07643ce838713e20e145128e170cc229620d9c35b03b20dbc2ab81b307ae29643de8df683670dbc0ec8557114e2ecc1ad89ff0fb6296450389cf036a06cc4cc4a078c66293a4ffc36f03b2155c4538bb30eb60d6c68490c306b60dbc0ec875b2162348c4ff8d1d14b127fe33181b5133327c41c08a248aaf0dbc0ec8bb30eb60d6c019801f0aae34244cc90c31a3a38e24ccc36f03b21d6c1ad86c11a11155e1b781d917660f9c4c5898d0aae0dbc0ec898b176600cc00f95e11c712636019801f0c4218bc71c498b86b6297a488c36f0066007c68e8a4f0c660782008c36f03b221ac00848a7a26e1d8489947d787ca0f8c75e4011855a07641b78033003e00443eb879d070a0e1c453891103c61c149528cf70f2d24460ec879d070e0dbc4888a050fb2163c4fe49118c52093c85848a78fae0ab40ec879d070e00cc1c2801106de007c0ed8e17114e0a3c019801f03b6272c33089dc914f28144e387cf1412280c14288a68faf00441b791530b1e2aba386c70d0ba9004615680110fae24444c583812b71262e488886d146e07643ed8abb073e27924aac70109091f6e1f387da922307641f389110dfe468c2e749118066007c9e481e110db2cd453e47d7802200cc00f87d710da078c0ef89230c5e2b2a436c033003e0c549e481da8faf07641f3830b0fae1f6e37f85d48faf004455d8a0703b228dc330c1b70c53090489b4011855a0764019801f0f3a1bf43cb874d070a0e1c3eb862903c61f6c0088ab7145e27fc5638d7f13b9) (ReplayFast.packedGroup 6 0x1bee38a86fb152212fc54c471592ea25f425989728aab10b41f2842507c6128c99380eb0aa91bee25b84b515551bd625884ad12e91ba66b98a748d971a2ca5d462f95a22b7455d44238846036c53340d781b6035c56b4621959610bc33f8a0307ae1f440d58a3306ae299230cc3e70dd21bc437585d5157114862908a9c8a930d3419d8a2284530b74114453f87724f8a29dc4b9181514e613097b688d31bec159444386a233c20b6c44302d903de40380f687470c44ac5427b8ffe4d02034c27b00d10e8637e8af286cb11d4572406f88a201ba06dc75b01b50c8e2238ec685db0914b46428189b6591a114c2d52e01085610d821483d3201ca93410b8266237a06ec71d1b31036e1b7810b01b6250c67c80dd075e4b3416993e303d21db416687d3131107a606e836f0216036c4a1817919f1036e06d81e904270f8c0bec0850821036e06b80dd01b6084c4c0828102b200440be89a704520eacafc82ed05a6002413f4229804e10941144281ab5605f44d34213850203740bc802701b6056421280dd0502084c114c0bd04510b362348a1c8453007ca9340db8502037406d832311021db41e982132b56052411482cc8647036c08580dd01ae2b544c089c3075a0f541b2832319890d960b5858c81b7042c06e80d701b62b544c089c3075a2f240ba83238a7612dc54e42ed81ae03741ea830d13ce0b4c16b83d302162b54b6b81e9085e10b4019801f07ca0f8ca578a392b560d9c50481db0eb206c4340929d29da423c3038ac481b70a0406e80db075e1db45e482132b56364c166c9a913560a244d740db81ba0a0406d92cd07a60c140bc8390850307a41f18411050225ec04281e885030a0406b8acd0fae5baa158c4b712f50ab600480c68503042c56441e994f2042c06e836f03d21db46c741e981ba07a44e8817904261ef44fa42298a7e162a109d2cd05a60ebc9f141e98216363c1b74191a3de27744e581b7138d042e06e831101ae042cac58acc8217037406b87350e72084a06ec62106de108c53187d314ae1634211836f14c61f4c52b810b144a0bd414e80d714d614e429f8a531362037451d8741068206420ecc4b712d9037606e842314c61c541b78d0901ae29ac1f383e50ea649a4a088e370d0a1a6c2a48d1f074607b41668903297212bc52c870b14a1064621180d714d60dbc53187d314ae14e4529853f03225c446b54191884626c4531810b144a0bd437a8191131d042e21193c914c6042c52982fd1ad5042e1f280d7084629ac9e48a6306de1f4c52b810b131e0f8c29c965123c226c40be896c8217108c06b8a6b0216294453187d71a49042e1f2850d03b1038e0e783d681b70ebc55840d788460dbc3d180d71286261c07187c714c60ab41b787c70e7a036c1d48a350dea00cc00f83d307aa0ccc1b28367061a281405289a313c6076c15881b1103a3dc44a4813d04aa1dca06dc36f0f8e28d439e8717085a0f9c013842500620f8c52583a107a608a41bd89a30252036c4f1830d0c3a3ac4afc83d5158228741d6868b137e02f40858273200d036e5e483410dea0bc41408a1d03d2036c1ea83ad137e06460c8832281b70a74168830f12fa578c442963f01b6223a140c2f106820a741d58ad32bf22b0418781eb12fa578c442889d111e0c8c06dc0db137e2a6429d817484530dbc3e38a4b179228d41a083a10dea0a7439e871707ca0f8c5028229143a0eac56995f915820b4c176830d061e0ac414089e312fa221434281eb129a1eb4447851d01b612ac54c422986de1f1c5028229149511a6502828913c50ac6176830d056206c44f142ad81ae108c1b780e30f8e298c156837707a50ab6182836f0f8e268c1ea8bc9075a512c4c240e386de035c3d1894315a20ab42348a8d01c616e625e897e81c710b4212944b01c61632234c7a32dae108c53382ad0e1e587c217842d05c60ea4b0242fd87ca2482156c0d706de1e8c4c382ad05fa18c46c742fd86de035c3d182fc855b035c1b787a3055a0bf66188d8e855b279406b8ad1146e1bbc17a836f0f46261c1f18601055a2aec0da8d8f0c362b0c208859100e25304432886711fa23ac49385b90d0a197435e42ad81ae0dbc3d189870c46363a07bc2df05a60f5206bc36f0066007c31080d7055a0be454493c905fa28dc37d91f519b2180407b8a7c85fb0dbc06b82ad05f22a2437986210066007c8fa8cd90c0229e407bcb350c3e07841b78acb0f46109421786a70e2e1cf45198ab713c22afc14e82f1036a16440f580f72b622a5c234881f110a23d415887630b7103de51982f1053a1c5c4bd8ccb05fa424c44287a701ee223a156cacb0f922a9a06bc6210e7229f417782ad0c421ce406b81e585f229b206bc36f0f921884188871707ca0f8c53891f50c0218643178a7513a207ac9e48a27053a0bc40da81e514de4c9cad892ff01ae25bc4d98ccb074e485a0f2c1b505e20dbc3e48a710de21cf423481e5103a0ac419996fa83cb164438b89050d965ed414e829f141e289c51e836303c918862118a5f0366293a17cc3e513790bbe3a7862081b32a1450a89b9156a28bc4bb83970e3207b414e82ef05f2036490b47bd8512283a310c3150c4235da3a7c6750f7919861f2850d12a9142e1f383e314ea18744e8439f87c642e400f97852b124354004908b2cde3fb21b8c4b114dd))) (q (ReplayFast.packedGroup 6 0x9ec0f482850f2a163a142c7ff07a509ee1be83d283d3007c3124179803e07a40bc82cd050a09ec3124285859a1f943a381790e3e2624142834911020bda1a4c2cd0fca5762142c2cd0fca07a43a3952b0fae0a1454487930e190cde19b8a3b0692288a166c1e5059a021c0f482ac859b26fc166839f06de05e438f8747131207a4b298285003e1cc4501837f014a330a1cfc33302f21c7c3a3898903d2594c1c4819113d618041f383e50f8a1f843bd87ad04825e5a166c39f0e0e05e41f183e7050a07a43c989eb0e3e1d1c4c49653071218d48fb82cc873f05e41f183e7050a07a43c989eb0e3e1d1c4c49653071218d48fb8dbb0f325e5c3f3896e87130f9c8d6428582f227ac38f874713120794b6b87e30c5a250c1b7828507122ca41e983b5073e1c9a1dac3371316292a1cfc58321310e2614281790e3e1d1c4c481e513d618c431181910fc60dbcb2996d7128618b41f383e50f0249bc39342858e3e1f8cb6b83e707ca0a143c0858e85ef0ed41c4428582f21f8c0f4801f0f3a143c312417983d227ac300871f0e8e26240f28033003e1454318861b0c4607843cb82650bae05e43ad87a30e3e1d1c4c496d712860ccc142879f05ee0f9c1f2878109060e7a17bca2914a22a1417b89d28f3f285c4ef828d14b51e5e019801f0e3e1d1c4c492c28baf0e1caa5451583d214540508de70a2a07a44c687470bae1e5c3f087e50f3e079228ac98d0f2e1f843f281e507c6145438384110f3f021425d45158fca07a43a3842d07ca1e7c2458514931b1e5c3f087e50e3e07941f383e507c61dec3c68411010a1b94b428971151612fc541479783d21d1c21689f90dfa1e4c6dd8797070e26324fcc36f03d207944fb808713f20df4398858f0e3e0f9c1f296d70f0127e63a3879912c209920f4c1e507c607a4043841093ef07943eec3e3082107a63ee96d703d11f763ee871f0e8e26240c8867713eb346455b47dd8e3e1d1c4c489eb21b21e8c3ad842f07ce00b421289ed2f7a5eec6a1836f21120f8c841908724de0f1421d845d11ae23743ee49ed8096395a4f5cc3103c9276e33b86c0938f10b421287b10a9d209641290988fa30f5c3e8965293870514bc242cd93160b324dcc8070e6926de4fc8963096227da4dac2e305b25ef2110c42d07ca10941f18af8839f0c347c381cf044115364d389a30f9e263a294c73110220dba178c2f10a99148e56a8abd14725d644f345218a462acc29089c28a47148c4db851f1369148e2918529152126ce21684250aaa153a4ccc3d5084526261f383e5137125be12089008ed750b492b969c8caf0284aa841e98e0a36ea0f2c1e903ca063a25cc4b914e1063e5278a71031e12e653d8bff14e20f8c25c8a6d0cae305a0c7c187031e26ccb8a896e83d307940f4876b075e1f9c90e96d7131236ea3b5c1e903ca29c453f8a790ffa0dbc3e695db14f51896052955083d329f406d81e90fe229e20f4ca7d01b607945388555185e200c53c41e594f207944e8850b0ed629ec0f487c5100e1fec3f78a4f14fa29fc39e89db0c4a253e1b886cb1332283a0f4c1e513a21dac53d96d706de036c53e81e9149e1f3c53f8dbb0e0e271a3b5c8012bc10dc606d87c50dd60f9c1f2894f11e60dc4536870b090a496c276865d0ed526661cd873d01b61f141f283e32b9e26643d449db87361cf417d80db0f8a1c941f283e314e635cc376892f11fa2534bda95cf0f52283c4ccc51d0d0a128c7048a6f0a5226ca0f4c7fb07ce0f8c30e83d30b1e3ac43ca86bc83cb007c0f28a7b1332276c53e87fb06de27ac52783d30b1e0df43ca800903d127ae3e7828d14fe0a1450749db83ca29ec53983e507c6036c3e288070fde57945278a7f125e0a3447e894d141e573c569851d14ea128cb7c95649333266453e80db0dd61f1440387ef149e29fc146828f0e7a0e6c50789f515a619d453a81d70c0e289c947834d2672334c49796e5129a18fc3d449cb87ca1c2cbaa4999adae1fec382867313320dbc6dd8a7f0f9e293c13d95512b120f4a4e3ca6d06e312bc25e8c2a83cb0f941f1880103ca036c53e924d244225bc16a932706e1270633986230b9d26fe37e8dbb059e56ba4dcc2a50e121b9a1a4c34913d926c616b9658935f1d1c37e93869357155448886f48d5f1abc52349a9940a27dc25789f893330f9c33985d48e631cc452f498b89763044ad884b92231262638386fd09751bb637686030e51261e38e871f0cc52616486899292ab0b5c17183cc92930f9483449438e0e36ea288c3e50a2212320d8c1ff0066007c0ed83e703221c142ea8673146606c450148eb946a06d455c48df87ce0f8c3de85f6913b2b343458abe90db0b9c16d97bc90d72ae43038ab490cf0f8c30d840e90cb0f8c35c840e903f278c30189dc8e1b2b242578a9683af075c386481d885e19eca11867e8fb70104a0045498a9229323dec42f003e00b4013842500620f8cbf2976b0d4d1d3e06d87c507ce0f8c5198ac914ca180490d874e8f5b27ac5328a048e1b0f9c38645498a9231623d3c71d0e3e202a3b9c2b1152d1db63a78ac88ea72ae44bb84b715251d3e55f8603156d1ce600491888a770b5417282248977304429d84bd09762aaa29dc9750a7625f237ac73912e61bd44b847398e721bd425a8a828e732a4425d8a808e6b200c3f887158aaa) (q (ReplayFast.packedGroup 6 0x146405089b705fa1d4c1a48a8d14a22a2c36489d286932fe42588a9885fb25c44be84af12e50be607b81d8832303dc0ec851d01ee037406b84230d72002435b86010ab61fbc2c28191090605e406e80d708461f145468a51150a2a2c54786f1036f0bec394894b2b9d064686283e308ca233c41c90b921ae25647f640f7890e07941f1821308fa037406b84230d72002435b822102f20f940c8880d0ab614342c29551094622b43a981b701ee229a178d2bb28e643ca07bc01f014a08e4004817900661c3c0f080f706360bc422e88d1245e52d484942f187c6451c89e8fcd202106de1f18bfd0b66475c8d588c3209503de06b80dd01ee0e3485090992946420a0c8c0dd01ae108c35c822102f210b4019801f07ca1fbc28b848b0e1e0784aa886570296051c0c88ba9069105e64f581790c4607920bcc9eb036e05e4149c0dd01ae108c0f288131592084c3eb8772836f27ac06e80d7084605e440540f781ae03742a440dba3b2479c82e92df2241035e07b82f101b6079406b82130e6903de06e80d7052610b407b8517090d03de21780dd05260bf4385867b01ae03dc17880db03ca0be440483af08fa04b495a83570e06007c019835703c60d6c1e5837b1f3a330c0c88a0513fa021c10f84bf18fe06da1bdc01f2a4a121a1adc3e326b60bbc8e486fa86af0decaa542fd914e0a4a17cc2f905250bc606e82f115a22b2c149831110062c12178c0dd01ae2abc1f283e305fa2a6ca9d82f085fb035c06e84b3155d0bc625f897e82e30f941f1854b094503de21695b70a2e0d6a06bc29305fa03740f283e3081e1044038808701ee28cc06e82932f1207941f1840f082201c404380f701ae05c456480db0f8a0f8c20786010822021c1f28a6509161c2c4fa417181ba0a4cbc481e507c6103c2088071010e03dc06b821306660d641ab82ef239205c406e842f134628144e580a10cf655420b8c4870a1a05c44ae40d787c6084cbc483e515a225fc25b8a9b0fae128cbb780d681ef180440380f70c36188c5e483d301b6035c5618abb18d20ccc4f281eb05e228da17bc37b2f010a4e25d829301ba13cc17b849701b513ce10981e48977037414987ed06220ebc4cc42f785ee2b4224bc7f309750ed60f886aa873f0e1c54689a509ea2aba1c3cbc309e6264a1b7cc1f27a23dfa149c29301ba079410980d7100e201424b8ac885ef16e4546429385260792177c2d5256d0a4eaa785550de906de4b38963036e25da0ecc3e507c6262c60884bb155612b4a9d8a9882fb0f9c60441798c4e079208fc08704490376019801f03ca05e406e8293023e0dbc3318557130e2b1c31682ef06da5b5c49189db03c2064419b86c12f76420a08fc0dd02f207943ee8085023e1e244d5411f83ca05e406e81d9052614a43ee808702fa007c37e82f72dc209ec3bc811e85ef0f9c31385ce82fb03740bc829303b214a41b681e50fba021c17b817d071256e4135819106930d24135833686db0a9c3a6827a8693428484c8009289e402a17bc29301ba076449a817d03ca0f9c1f283870f161dec16c82db2f2e0024156827f010e25ba0ecc1e507c6076420842c390d618243028ac083d31c140f441d983ca037404287f503b10a4e0be837f07a6255416189b505265ef2161c17d06fe0f4c3fc80dd02f2079415680850e290a4e16783cc82fb03741f2817d052650720ecc1790e2905f60f283e302fa03740bc89aa82e312dc4cb411f810a26aa06ec0310586047cb8580dd07061c2416082d713121d340ec8779054a5ef416882d502f200240b842c3823e5c2c06e850f2875076608f970b01ba0e0cb2c836f023e0794b8580dd02f210bc21282d305a20c1468d89db0cee186c00493010d7906ce84c92dd1ee503760f28179023e03740d980310426007c4a49291014a1c242168d1b06de076416082d713121d343bc8129130a24344ae84bd1345076608f80dd03ca2524948817903b206cc68d836f0e120a941f383e50f161dec3918721059a173c66689a8836700c400f9291014a1c24152842d07ce00cc1f287fb036607a41b7854d0442077c16282c306da0b5c09487812b09076608f81e504262524948870912da29440ec93ab097a298a110c6311bc507a61f389c083b3084c9488709054a0f9c1f283e30fee298c0ec8a530e464c9c3bd82d50581037608f870903ca084c28895d90ffe1fdc1da95d90ffe1fec08f850f070a07941f181e901ba103c2088087001200cc152801f0442077c7648283199a2402110c3852ecd07a615289b12f79047e0f283e3082207a428781e502f210b41f3842500620f8c043840f1222163c2c487fb0fee0e7c0a881572f02594c08f80bf02564c3411082a72f7a0b941c486350bfe0bdc544411f83ca021c0f4850f07c6103c2c787fb073e5e04b2987ff025a156c3ad83e7023e0cdc84c804b0692167438285d50a0639bcbde439f87ce0f941c3878b2ca60e24a3d819113da1dea0f4c1e504260f8c0f4839f26e2264c4c7895d030612c44c192ff132d0e7e0f4862503ca4dc40f481790ff606cc1b7851507920e7a312ca5f031225ea28aca8f15161f3c52843b594a20e7e37c8a62869300cc00f81e1066e064484142f7885e10941f181071d8a5a3a0b8c17104421622166c3e3081e10440438634850b0f0c841427b8e3a1bf49af41e98ffe) (ReplayFast.packedGroup 6 0x443e281b6860f1a140be82b5070e23420dbc7ab036e25444be80f510890bfe0c785d903d206c40f8822102fa035c00887f104861adc18383bd01ae0e948c582b511a2235c41792ed29320a5c14d820505fd0e961de868b052e21ec1c3d22f27c90c1e19980d700221f1450483750a450bfe06b8fb51e6602fc50542b581ae0f8ca4b845f087645fa121c0d700221fc41de865d085e10941f1917d0d76461c358843b04da569c22f421f814203220f8c2cd031d06c619981e90bb2063c06b842f084a06c4121908f0c6a021c15a8307043e07c435585bb22710ad606b80110f8a0ad2121c1b10e060ccc0f4817d0bb2035c00887c5048618d40e582b58e9e2b445328a3684871c0c12d818f01ae0f8c8be8fb1048607fc0438e431e5d090e12d80d7085a00cc00f803103c238e41b48129056a267a0d8c1e902fa035c0088243211e06c435b82752271090e019818f044217641d2833303d205f406b842d003e00c40ef81e11c72096c1ba82bb06d204a41e782ff04860d5c345949711a24b4446d87130b221bc42de88f7128e0e1c38f848593ce0a345354387adae035c00887c5085e10b41f2935f0e761d643b787ef09160e1a1e7d6d701ae004421784250d6e1ac43d78e8f26bd0e960c782212dae07a40be80d7002210bc2168033003e00c413681b103be078471c825b05760da4094824305fe1adc3508e8f2c090bfe06b90b284870d5c21f94972dae035c217842d11a2235c417891d23b61e8c3ac82b526be02646eb41b18e32035c00887c507c6423c8978e4d22621adc21d913908be177c2f088d111ae233c96892ed123a22ec46d8713052e56848ed86f10e7a0e6c2de88f5129a223c3d5805b09320fe20bec18f0066007c11c817d0362090c17f85b704420d6e0ef835a871b093c129912686b7035c127862885ff035c858424382fa08e40d880d700220f9c1f282411d223a4c3bd823d214107a62ec818f0eda0b0c110881e8363035c008842f0d0219f450c86b50d725ef42ed8e8e82fb08e40c780d7002210bc17f835b05fe05f40ff8239031e035c008801f07ca07a43bb81b11ada5c4c2e48e8f0c1d06c61b880d700221e2c3bb818f03d208e41f2963b04864a7416b8e51057e06c21adc8650cfd0bfe06b82fe82fb08e41ad817d05f3063c11086230fa105f61ad817d05f208e40c780d700221f144f0862b0c422b220bec18f03d233240be435b85f208e40c780d7002210bc1ad867f13c218ac7468e8f2f79090e06b82431c9d0dc606b8fa486b7063c06b886500210be611c818f01ae004417c8865066f180406b8011085e0f9c1f284251ada19fcb1d87050f1607441ad8d7d0f7a5ef43f39269066e39aa1adc0d7002221b4300818f0bb65ef4167811e85f3180411c818f0fa2021c20c418f94f2035c008818f14f20f9c1f183710c3a0be430086e906b619cc0be435b86e229e40ff82f90c020f9c1f1861d0dd229ec1ad8a7f0a16035c00887c514fa1cf425c8807129e293a1b8c38d05f2180453c80d700221f141f189d114f6331c3048a7514e62b4c1e79575141e29fc34286b5074a05f453e873d06e252b21c6ca7901ae00440c7c8031002063a1bdc0d71cfa5b5c008842d07ce0f9401887fd0ef6258484c935f0786094c3a689f1147602849ea8bea86af035c85442598276096404c42f9871a121424680d707ca0f8c251837b06ae0f941f184a314de29e406b80110d6e22b422f82f9119d0dee53c80d7002215fc53887fb10021fbc1bd42f981ae29e400886b921621f141ec82f90ff620043f7880714fa29ec53f8a4f0dd614941cd83c329ce2c82246c38d01ae0f941f191852dee45da242c38d01ae13b424691850ac61212246c4ed0af212162c48a7088470a3453143cb8c7e4b8c332437b900e035c00887c506f50d6e53c80d7079600420c2c3e507c605c4a9d818506b6257a1c6ca7901ae00441c683cb8fd21fbc25c438d8a3a29e406b80110f8a26cc3fd8801100e0dee53f8a7d14f6293c0dbc6eb036d0d6e4ba818712d90d5eb7c917c85f3159453842b181ae004488086b7220506460c88a5e85275e0419b41e5913a286a07bc16329f9037606b801107ca1c1c246877926bd03661588ac881af035c4fb808703c9035e07b80d913d6037406b842305261cac1f2848b151105e63d8932705ba4d7a06cc2f906ae037406b84230ab60364217817901ee19ec1f283e309060d6c2518585001246d48e7905527e65cca1adc0f7152d0d5e17c847d01b227ac06e80d708460a4c395842f02f203dc33d87a7085a0f941f1880f0a26120c761935f0f62128c54b42f981ee079410984b112f5036617c80ff01b10be606c808503c903660bc80f701ba1c0c1f283e313d6035c211829305f24c9c172842f085a1cac3d382dd26be128c3d88759084a079430f86a71be603ac99a84850cf600cc00f9551014225940f0835714b2036455d435781ee16cc54483498906422a17cc2f901ee035c52f42f985f203dc4f042f981ee05e44bd80dd13d6035c2118293085e19ec21282f9152e12d40f28aa70c3e1fac353800905050bf621d973328ce0fea149c0f701ba035c211829310150be607b8191851a286a07bc9eb01ee18b40f240f787c6079420781e5044205e406e80d708461f1421683e507c61ae407b819105f2084c25195510b12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c21683e707c63a340db85f70f5e4d7c0d88513232205c41cf41b78162035c00880e30fe22afa0c8c0d90cba02c40c780d700221f141f383e50c02171c30a926915822b0c5188a450e820d0499c40e3831e084c071418d860a10bc33f83751039038e06c80d700220f940c680e30d7206da0c6c0d90162063c06b8011085e0f9c1f1818d0cf6088435a86b90bee42bc16189de831b02c40c781bd031a18540c88ac0837b0364058818f01ae0f8c2098eed0b9218ac30a9085040a277a0c6c0d7215e063c0088087031a201c46f8d6e831b0364058818f01ae004421683e31012144c35a90ab21520e642bc8aa081b3063c06c88670162063456180d9031e035c008842d07c6075c4038aa1037a267428b84f722f2460c4f48f2b010a1cd20dec0d70022201c0de8a01031e02845ae873483af02c406c81bd031e08844ef8a5b051a285c0588a5b031e084c4bc8189031e084c4bc8a01133a02841a281831375063606c80b1037a280406b80110ffa1fec550818d0bae26720c6c18d14b506f60c7822101ae42c4019801f04720be41ad419192f212f4543417d86fa0f3206cc18f07c6104406c818f010e02c41f1840f157e1854019801f03c2035c4fa908481b30d5c0c783e30822036406b83e3214d036621d818f010a02c40be855b08ba233c45d80d907ed05f61f2892103b102c606b8011016207a40be86b9032105f605881e903ae05f406b8011085e0f941f18e1b215e387c85397bd037a19ec05085c91eea5d5c101855b19f642a2101c42f0cf6171c06b8011085a0f94409841d05ed02c606b80b1216107a60f4817d0bb2063c10182210cea355a101c1e90c02063c19b8d6d03cf021c70741d7816205f42ec80d70022038c85886b92152075c1f180d7214e10ec21780110d72386c70f97bd0cf61724842842d0a3242ac1cf855b08ba233c41c81e71dda080cbab92db1ee9080e1f180d7214e07c605f938b1fcd079e1f180d7214e10ec2168e1b0022387cbde851921560e7c2ad845d0736234a0ebc18f07ca122c38582cc836f122c0d8c42f0e0e1c2c33d40e387c6103c0c740b1831e0f8c058969901c5064606b90ae81c702c432e817d01ae00443e283e71592280c0eb8a3305ea038c6b69415126249cc0c883890baa1c2c5448469159628cc199835904d6267a0c8c65d01622b240be8a0303ae038c6b689e103d628cc06b80110f8a505449b8869125e253447e82f50b3a06ac532820f00e206c43ad8669122a21640db8a5f03220cd435741b78bb2035c00887c5077a1f9c14b8acd113a1b2c36385e2836328cc5658359043e267a071c18f0c56038a0b8c42d0a260bda058c1e7031e0f8c208818f010a07c406b80110d6e06c40be8203048602c40b8865d031e02140db83c301ae0f8c531896d22220a5c25b9177205238ec43c41b7817e0f0c441417181ae00440f886b7031e0214101817d0362090c058863f07c619741fa81e90e321f148ae8e692132178415a8e492222235c46792ed123a22ecad086912e0e407c05f8fa128be4f140db40b1831e088405880d700221a2c24287ef04da035c0088027084a203437d8171209d090e06b89b90021080e0c7808503e2035c00886b7044206c48b1918b056a235c976886f13720e1a0f8c18f044206c40f4865d02fa176406b83e322c2090c8c386bb0d0a0e1c1e18b2e816306c40f485d901ae0044217842503e202c4735916122c61adc35387b30fca36ec84e8aa70f0a42642af915e816307c43ad81b103d219740be85d9031e035c00887c507c602c40f382210fc61ff41c383f52222117c1e083bf11a2235c96892ed0cce19a414a8643124e23f4481892f12a61bb43d48ad48163035c008842f084a461c73e918b0d6e1a9c3d787e7165226240588a5e83e31d6c0d8865d02fa035c00881e70ffa392484c81f104ca2bb20f8c0d7031e39f411096d70c7e00444b0935f0ef2460c97c837b1f55079e2ec81f0836307a40d881e704050ac637281d88407035c008833302fa1f145648a0307064a6c51941e781ae00443c6842d07ce0f641f284252dae1fec3bd8e8f1cfa4c2c74286b71d163a5c2af84c7124906c62ec818f01ae00443e281b103e2088417f8203070e0ac41ca81e9031e08840d5865d02fa035c00887c505f60c1c49788fd129a0c4c4ee89e5139207340f382cb0a7e52b44f3431383d6249c2f186410cca242c9228f9a856317640f481b103e2080c0c7822102fa035c00887c5085a00c455c89e315a228142d8892711d623fc1c0836911e6268c0948a4b06260ac21c3c1e9070e108c4f1438781ae00443e28387072b296440b89ce870f07b406b80110f8a0a3417d89dd0dda0e540e6420385fe063c2ec81b103e208840be820304da2404342818f0356035c1f194c5141602fc208420383620e9431f817d04061e8c1c38690874b035c1f1843f088a45da1c3c38712310c1e06b80110f8a18bc30c872884070bfc0c785d903d207c4110833302fa035c00887c50426080c504852314d626041c08189134d080e0c7821303d206c4199865d02fa0c1c10183e301ae45dc0d58a3f27ca02fc4388f2907374b54ac3420387c6035c8bb85e10bbe39dc32e86890c7e06ac0be871900221f141ec8fab279600fc9258835105a4bec10192ed1122186439e8297273606de1cd873d01ae) (ReplayFast.packedGroup 6 0xf9e05f900c8737487c77d43998afe422c23288d325aa561c779438388760e0c1cd841d241215e41cc8da7082a163c2438411090635421ccc43b07325b7c8474399a412233c45d88d111624cbc2bc865108761acca6584830002010c1f596b727660e6409f909d06da43a21cdcf7b125607f477980bf07350e0e21d83e707060fd4904841d082b233c41c88d11162011413080a5017e0514241853687eb0fd405f8415008624ac46888cf116220e41f6810712b2435a20ad151162e404a1c1c3e708760e0c20a841dadbe3dc220ac43b2dbe424c58b8401817e3f8a1facf97041e3f521c1c92b11a2235c91792ed0706487c86b4383870645421f3c43b07ce5b7c0fe8ee887cf0f9c49588d325aa489c77943e9878634ca1f3c1fd1e290f9609f909e87c7333c1ea83ad12890f6622a8d7d24660b321e7d40900690f069949196877f0814ac943a5a4ce449a1cfcf5f00b24aec9da84551f310e6e21d88cf10723fb402c9540873316741f497710cf50e56933900a871308ecb4b438791a248bc90f4383a4ce44aa1c0c56d2d8643c20e2c7950cf5004600881c483ab00440ea437d80221412076c01101d9039600880e486f70044bd24375802248da1b8c01108010db600893d686d3004429e410d802204321adc0111d3d0d6600893ec86af0044b49434f802255521a2c01125ed0cde008874886470044a4d431380223f72183c01124510bfe008927085f7004424742f9802247ea166c011086d06fe00881be806b004401a42cb8f661622163c24f069d0b0e2a28030857f0164ac842b580964fec4a242b184ba243a0f3c48307d5059649588d711ba234445887650aee0f140c787df0c12181c1f780010059047600886b3246e5f2c0f3400f84e60c742698165278e20ec425922f001e0472153c3c519310a8e13a800528350a4e11e828791a2233c91788392446002c916427b8d6a523a121c651048509ae3b2857726ce54b2121c6b5064508be65580a1176d003e007822e84671d5c1974221898e157c27f421f890615c4472421384ea18fca4b911111a24b4491782330e25083e43b921e84071ae49ca41fb88f2183a0d8c0110ca248dc3598459011a04340d897cb0bd219ec9ca9391241507d63d98b0880cf4fec03341f389b2520a0f4c5912dd22d020f3c263290d07961e2829a83b30f1462441d7ac4e4e7c37b8dec837b508426492d12842514c90c84cb0ece32020dbc2012f4506d6a358462836300443288459011e5f749ce41918da613aa0c7d331078a4c4a03ec275040a08ec03e418d83be00740d2870f0dcd06163258275109e018a0c1c2a1054620520c0c70f111505fe1c182be82f307cc30b920482e306040c3818302fe2b8208cc47508ee4f342fc40e39266216c37682c729710376a3b937681b3519499440d7863a43ca058d33b018900ce00881f503f600d2018c01116863b443df402d887654da013d4e9240a046200fccb319621814613401181ae0044016801f1002063c402821312f6009c3308a5f0312267a013c02701ae0044016801f1002063c109897b09622a22013c0d7002200b400f8801085e1fac212818f07c6103c30f86a70e5600c438e842d07ca009c01992ff09464c9c99a82dd05ca4d7c3ac8df303ca02f48bf9033231646549f995e8806700b400f80d70022200454b401f81b200b40c780d7002202c4313862d0e56038c0b8801f00662a5c55383e5095a2484544401f81b2035c00f83e3054a39ccb708e891c9e124c06e417181c600b438e80d70022271cb6b935e81c700b438e80d700220f941f184a302f21552058c02d01ae004405885550fda0612058c02d01620f944de86f481b300b40c783e3010e18cc20a4033805a1c740c780d7002200cc00f83e30c4e1cac0f0935f138e0364897913509262a5a06cc0d7002200b4395818f0c4e0f9406e848b01b103765158a93036a275206ccd19153e12b45424031805a063c06b8011085e10943f087f50fee26cc2aa80d90c3e1a9c01882d905b63a5474481e50a4202e41434031805a063c06c861f01ae00443fb87e10aaa26cc1b687f50ff21c7421683e707ca00c413d877b01ba1de437a80e303ca45a4290812b231e43fc84e8139133e55fc14940e381ae004401687f5085e1f84212818f01b2187c35387f70aaa26cc1f1919522fe30148ce40d981ae004401687f70fc2155437e871d01621cdc37a82cf01b902c60c78085083100b60c7842f07c60364071802d016219ec30a840e816300b406c80d700220f9c1f186b50d7217da016c0e3005a03640c780d7002202c44328812816303640c780d700222194058818f042625e4560802d01c6035c008880b0fae12dc54a40e3805a0364058837101c6296c0b882a5054e28c419a8a4482e302c407181711542036406b80110f0610b421297bd1b761c8c9858ac5152a147c74541718162038c56080d901ae00444a48a19150e5ef439184af1529038e06c80d700221c8450c97bc805b035c008802d01b21e2c3c487ff12aa0ac4bde402d81b2063c06b8011085e038c3f8867f0cf606340c881b7005a079c6b7402d81c610bc06c80d700221fc433d818d032219fc3f9871f085a0f9c00f802d004e00c41f185f72ed61ebc16d935f0362144c0b8839f215506de071842f01b2035c00887f10cf606340c8867f0fe6)) (q (ReplayFast.packedGroup 6 0x3dcc023805f043602cc12e944927520adc15d81df25de192c13a93fb0336516c11b8f6f063653220d7c1fd1ee906b605f8f1a81eb03d432e800921561974004843b07ba42ccb588dab20e2368484a40f581ea42bc07a81ad0afe060c29f41ad81f242c4038841104be17248559209119e234c45d92d5160201dc2ec81ff0c6e18e400e86b92791060e21d83dd0b9202fc7998f2b08c2234446b80fb25da3c046d092671e3503ee99793cf025a516c266863d09fe1d6caf940f5817e03d40fe8ef681eb02fc2bf81fd1256002446888d70b924cbc97680fb01ea368477d811da4ce3baa07dd3cf025a108431e95f30eb613fc3258f5081eb10ec1ee8ee728b63bca00ac10f018a06f40878387023a005407a857f0876117446788bb11a21a147c88dd51ba214f47d740f58afe10ec22e88d9221a23447c895f11daa093c6ea84d908b2023c91792d108760f74166863d0cce1994999819d28421d6c37885a304da09bca678c331b3e3edc0ac816b2dc63e2407a80fb09aa0c7a08ecf7f002a012c08e857f1f663d8432886b3084a233c232411d9f02033622c86510d660dd46be81c4802b24ac46888b125923dfc49588cf0d0a012c1cf851f0b3a04747ae892b11a222c402183ed08fe147c46788bb1072235c2bf843b07ba01643be8ced2426560449d94d70306058438d84b1095e07b40e688ff120a033444b8015035a06bc1e38302873f3e746e786510d660e7c1ba9505023b116400486510d6635f433d8795023910de047810d0011071608e950503890e1e0878f71070e3e0a0a1c5830ada3f6a087c1bd0286043c25f83f72cde230c84643f7897e043c24285230d0a10ec2bf845d11a2233c45d854d215a124c1fb8719017e380c21b454d8afe10ec22e88cf11762344af886851e5a36946d4853d892610dc1fb4523821e10042bf843b08ba233c45d8ee92bd6423225fc10f090a12fc46190ac897f043c242804b097e148c8179199287214da291c04b0a4650e428645239d1640b40d8919a897f423c2919136821f121408784bf2cde421225fc10f0a7a0234191863d048b12fc9c5410f890a153484295f1087615fc22e88d111b244347f3808d064618f405f922f25a210ec1ee819d048a50847cd8667299e09b43ad831b186659fc79a8f010792044c08781948a9b121429e808d021a57c4818853f817e3cc229ec08d0a3a1452242d503090a14f484796fd0a3d14f6b65804b0aaa3f8a242c53d0a7e15340fe84848a9b010c02585550a9a051c26f8fef29f6234445883ed08fa521428c858d0f123fca2a6c043009615540b98fef0ada53ecb3b88d1119e167445888c50a9a19443598423272a16341f483d3252630322aac2a3001115360b690048a9319449ca453f811a04340048ff28a7b012c847849705463f8a29bc0bf1e5d14a60049060890b121477b4523a01a39440d84515a1220434846439b80960ab406382a38ca21acc0d884591af9050e0a1839b162e0e6c10782a28a1b13cc77642a387361434151892a87370e6cb3790928737424caf895591df50bf600496191fc5050e1cd8143162e439a0a1c39b02862c5c859415fa8ee4d0a0a1c39b162e06f48498059257610ec0a1857f02be1ae45fe8db723e1057e3c480432e66234428f88b10b3a0fb49ca847d2e52051c28a4143808638bc02c80a709da0f7406380451ba60fa42bf877d2e660bf40ad816102be234446788d90e32147c4588839117644341f69213127611fc0f684b1095e07340cc88ff120a214406688970286205415781ad108d14563be815b20fd14161e983e91a510e6e282839b2be21454776439b83fa24ac468922f0736487caac439ba45e0e6a290c56d1055147e02196368a2b02fc1079032870f0e1c4954513a43e418a288c00107f2124c84645058a0a14367f180bf1dd114160fe908488471e541308dd3029600dcb9b43838b0615b48ac41bd88460e0c0de8b8288d30564b3344238a1a14141c181bd08d23d7c2118f6088d30e0c0de850d0af2141421d80091f2237546e88dab08d114361c181bd1ece00247d6450b994a546c6554505870606f425acf6b091f00247d94485817e3fc20dec4b5091e06f424285038af24dfa279c0bf1fcd108e2d98422890b15e421d8dab08c2234427994a3049e48bc21d83dd033a533c14f8485017e381a27bc0bf1ff913d689a8009202913ce84280091fc512d624784b9096912fe11d82732d4a20ea25dc27f0d5112e69bc938a896b06f405f8ff28967419c24cc0092341125e80c8009226d123e247944f21a9123e0de848d817e3fb2234c43b07ba118424288d08733029c06341bd873206f42348ee9087636ac2bc846111a210ec1ee8d9b1b3a121691792d1049e0674322921928a63e6ca1094cf28b6168c2d8875d04e213249f5446987323be40ded5f108d2482446992d5119e22ec58088d108760f7424280f900ee384c0de4235853e08d2242d2090547234491782a328fd11a6af89090888b256413b9454886f10ec1ee9421099e48bc968824f08760f7498394530c8a50845a085a30b621cfc984442f84ea506a216c64f1129108e90480432c450fd622a833707b10e0e1c183f508463dd2212c8c3276a11547d74423882a07c621d9471119e20e40f8441d879234e220ac43b28e2234c96a90852b0e3bb21fac3832155) (q (ReplayFast.packedGroup 6 0x3bb47578ee8857f1e2c35f422d9de651b484541f188760afa08dc117096242aa08bc117096207c208bc4b120e212e420a84b107ba10ec49588d128b6133446b92ed10963bb4bcd9495041a000c8599421022e42c484a93cf1b4e04b485a811b079208b414d44b981260fcc07a4415896212e420a84b109e512d61038ee8896312c404983f3096a03d225fc651034a115434082cd070a1e44270947903c512d621d907718f2117c77988cf017e20e46768fec896310eca3884b911a24cbc2bc84b1017e22bc7f044b181260fcc07a843b28e259e4468932f29b63b9a257c65d0012513c7f0449d8012528c7f14499a7624242242d06d1d5e41ea1cbceaf21a50bd6976856d2fad057e0af8cec836f31e401e94f7271638c41f7883d10721bdc96a88bd119e06dc6bc42b18562564a159d2d104825084a2984f116d90a762bc81b9878608f46558c972df6329202dc5a90876081ca12860d0372184414d82950e32177414e86ef05ea0acc1cb8885111e016c24a83f888ff0fcc111841308fe449c78883c3041a311462a96fb18a111fe9e982072b263c6a236d2ed2b2510e61039592884b104c79883d718a50fb61f68ff4883b31e40048ee3289e3d3a0f3c5a703cd07d622a81f487f7024c1f980f5082631e421d8f1f08be5b541e188d71e2a4bb49e7825f025a08f4933822f192e3d441e3c6b507a50e8e3af8f14873b11540d283f50f3617a4a0f41a588aa0692181c4e305990ad622b977285634c449a14243837a075e0eb80c6843b3f941098ff483af4d0cace88d725da00240eb824307860872121c8d325aa23449178f1b1d32458a10ecdf52165075e85083c3214237d424c41bd925656742e4825f0d8a0fa49e7812d11b2443446b92ed0afe066407c8efb1bea3baa07dc28919ad03d60f481d7002a03d407d8f7f170610eca38821d0d0a06f41218f60843b12d4587821d0d66086c2bc82b504ba02cc15894872f9a0e14a23858b2b062f2a15ac57902ae151c24385891c222efa10ec6b3119e22ec10d85790876115410e8f61299600041fd85d90c6a482c1d187b31eda163c20e421d84361acca3d85c3009601a410e825d01660ac4a4393a905760adc3bf86e7056a4ff424e8b38843b233c45d821b0af210ec0ab8547060617641fd8001043a3dd2181c4550d6618d49058a690f66163c164c3e9174d07a600a80f501f603220ebc01501ea03ec7bd418384da251207dc18301f6140c0c180fb0d0a07a40eb8243017e40ba0ebc43b28e21a140d5824303ae3cba0f4c183087651c446880fb0d0a0f740f486452842516c12188d125a236aca2982410ec213c427b80bf206a407c35b825b028a2dca121c3dd087651c446894210992132c322945b119e22ec91792d10af236ac90c9453048216bc2779663000a0004a67823107f60e74ae987190592227a0f4c183087651c407d865d1b560ab42bc8685035609040eb8f1b04b6104428541d787ba10ec46894210c8a4b4490c945304821d9c27788cf11762344458922f160238c40f4418381f6513c07d848d0d0a10ec1ee81831d0639fc795892b13d22344467864504824b449179421117652343339463299a1bc42c881cd12061cfc23688988307197400481fd1dc503ee07d84b9030647ac02c92bb23ca0db4121911d23da056c2c1877c834b138c32c82cc81f703ec7f894f31fe503ee07d81a5017e10eca38868503563bdc46788bb1602075c85741a5a9e611ba07dc0fb20aa53cc8294183a9e6435207dc1a5017e53cc0c18f4c81eb03d407d830309720c0c58b90d686073fb47fa8fe70af2557c468922f25a210ec1ee842f2842514c00284ef273d03ee00a80f501f60c0c7ae8dcb1f050c0e7ea8b171ecd03ee18180fb21c6372c7f840fb81f6439c90488cf107225647f940fb8b920f1c2bc843b07ba482446888d701f64bb46e583ed9fc2499c6d08fe4878f4824467883927163fd2181c303162e3fb2181d50320ad060e0fe919081eb00541ee80f503060c0c2bc8f832abe233c4778f7c8607005407a8f7b030710ec1ee83030af2060c1e383ed2d62557c4678425098e5dfc45c44259b5642746d080bf1e110fb6181818308720f1e21d83dd2412233c45d83c72d6257ac6d5909d1b4241e20c1c30307da10940c18537017e48247aa936f119d060e1f6818308df002485841838af2060c05f9209119e4dbc77a442587ba4824467846f084a23bc0fe919888df0f7400488ef2335109621d920911a24cbc1ee93cf0b9204b421296010eb657cc31e97b0884b07f485643ed88720f1e1e3978f2411075e01e843b254207ac0eb43c783fa46721cfd34311722344005922f085d0c0e181865d073e00248c794fb11a2235c467891d11760f1c05f8f2a878f10ec1ee94cd04ea508429291da873f00248ca4303a1ae0c0c21d83dd034a4f3c05f8f4b0c96117c2b694e311ae134c9768f0724ce0514790430380a622e486841ed91ae07169769266834b00248c940f5834a005407a81bd8cba06be0048f74831b11bc0c641a5802a03d47bd857908760f7402581af037a3ed47d98fb11bae3b5458780470436119432588d111ae516c9768f8924ce05ac7d08d9f04ba02cc0ef950f27520aec0d28df3299106f600a80f51ef600245878f7f1f06482446b92ed11a2012c933922f011e10ec1ee8ed31b8a) (ReplayFast.packedGroup 6 0x9b423491e283732d84b18416d82da0054103823b03e105b602d81b903e601cc01680152daa15fc23288cf118a05b2105c26d04760a520b6c651011e3eb419183751f5e137c0b68f8883e715fc23288d1245e00b4039921f1f0506e600a96d5005a01cc7b0405b8372016c00a41e9915607cc0ac84911c7a50aa0dcc0731f0200b6016820b125500b6a81802d037210ec495823f28ba23440028001245e488c45c908b0cba424c7f1808f0a2900b60dc892b11a220bc01681e9229d00b60dc843b002a01cc661945d1256233c45d800107f2124445c802d04ce18041f984f503e61b042078caa805b01cc1338cc3002a180435d81b9002a180421d83f31256517465588d1000a000420b8087245e488c0168c2922b61814a3041ed83da41b2159c6b52ab50a760398f5c822f01cc7ba401587e6045c00a427b80e63e1208bc11704df10ec020823f28b9075e3bb880a822f045c0dc811703ae424c121d497045b234410ec82f245e20820f3c0731f05075e08b843b106e045c0f380730876423c10e81d7226e4854be9421d887644cc2b8845d041723444178aea83d30954ad2908a83cf045ca81843b106e40320ebc04b019907360398f7e837300fc62041b780e63dc20afc65126c5045e1f98014821f10ec12a9774814b3b4c039d503022e01cc0a3810f00e202949e78414814b045c0398147021e0114052823907e602fc0af9503036e567410e90a120ce0f0c13a8b2e836f024c1f981b9070d043e0af811700e6051c08793cf03ad043e0af811700e6051c26f809307e606dc1c386010446043c35f87890a2e14646da855b08fa119446b88cf11a64bb445d92d5039a11fc4e180370d2a3ccc2958f2c839b10ecb6a8511273d043e1f986010826043c62a41bd828e137cba385170ce200a49ea41b782be024c1f983870c0206dc111841325e5057e0de80bf02be540c08b8073028e4f3cace804909be10ec7f38ff31fca191422f88d125a2514cb38875b0ec611f428b8ff7273e161400088b91fdd06f608b8073028e057c02480a504724f3cace86852a06137c04681bd08b20024166863d0a1a425485881cd1256083446b92ed2d99073621d83f30a1a386470e9095216224ac1e188d7119e44444f4946325da22ec1378271039a0a6ca6689050416125444b41bdaa063f9c0fe8eda82bf540c08b83f302be02fc26a83f68373180480b94610485057ea81811700e6137c21d83f303720dd41fb81b7125651b40af41b9aa063b6caf88fe2835b4e2c08dc84104e636f208bc11b022e540c246411b8972180408d8117045a01240d689c307f642aa0d6c4b9035a045c20e9192835b19740dc8009035906e608b90aa835b045c0b2d44f1fd9045e0d681b9045a0124049843b07ba0fcc08b8109037a02fc07a857928e2234446b88cf25da20e49c58ff304be4f3c4e1812d1fca0fb41b6823d1fde0594263827b1fed06f60dc950309e506b60dc822d01260fcc07a892b022e234445881e712562344300944f087601c41ee83f31b5606b412d8145081e0aca0d6c1ad203d06e61168049012610ec1f981bd03d215e4300845d0826045c063829d001259e412f89c303723baa14ec04908de270c12f83f30c02104c14e9094837b08b404983f303d2045ca2783f324122344300841308760f746d581bd04b605141594401a8a613c45b2435d898e157c9b38462845b540c1ae8fed017e0d7411684b886bb540c25c835d0802011405f843b28e22344458963111ae4bb4039820700b6564c81889c3203d10061ae843b28e2234446988b125aa58c49e98eec86bb100421d947102bf057c77441eda12642441b6908c82bf59e4842405b8876117c46788bb11ae206c97688d110ba093c02d410f841a12d2039c43b02be117c467883911ae4bb446888a5245e4b4408d810f00e607b40af4073ab3a012467681bd07865b3409881ff04a601ca0f6c4af20e106f632e909500123f92039d219063a1674a67807306b9043e1f98093021e06f4af88c79210906f61f98093021e057c32e81b707e6024c08786010876117c4678839090a33b427741b78c02088c1568f11040e10920afc15f096206dc63c90b100e20fcc3008413041a31e408d959d00964f3c12f80c7037a230485941bd97ea142c1ba85230b9a171426d84dd1f9e0b9c6c241b78962057c0de81b702be12c40de846e836f06ac85881b71fe506f608d959d00e20fcc21d8537037a14f489190f703da117a29ed09f1fbe438a29bc0c704be4f3cace804b05460dd45fa850b0826136c26e850707d20f4c3078d290b063b32258c15f00e20fcc08d80930876043c30084b1090a01c41f98093021e08343008223082631e429b853d1ba600dc91290b28a7b08340388601044642540988b57014208f4612453798aa1ad42918261184a08ec842452387d2148a292c3330786148e1e98c4482bf057c77380bf2a063f8228fd0f51d5e43a2242c48520e1142e328973506e913de1e1823d2711090e80c96d52061057e0af83f30236105412186012b3a023427b846f04be02fc775841307860c7411e8c8f24f2325a27bcff31fca14846f88fef04ea04347fa4243ab3a13dc05f8eed1dee0e6c12144f79fe63f947f894f31fbe3fd220ac09308760fcc087841509df02fc26acfe32daa3f9a258c43b21623abc63c8f16882b)))) (q (q (ReplayFast.packedGroup 6 0x4734aff918683071974087801503064114aff9028830719740878183047e005428641838cba043c00a8183047e13bc00a96692151060e00a90c50cba043c1ab823f07e6103c26a84590126005427d85232b4a15d441a882d10664bb49a4923d08ce060c84c45238cba59a408744fb8b1e13ec2b98d6089df450c9e1918288cf04f473b8e7b0f8a19446be865d07e60ccc14d8b090f661ebc8c2860f2c022424af684670de6193432793ee83070f0c0c1956e832b04f4ad2883510664bb49a483c9052e4fc40ca44d582fa13bc35a865d021e005426a44ef8cba13bc0874515847e3602288c25d07a514369cc8f431e5113be35a8015047e4314049801507e6103c27744fbacd24632277c58f090e13ec27790ce89f7097433b8157176113be2bd8ca489ab135404984ef2296450c8989481027a15ec1e4883510664bb49a4819502b22514136823f052d13ce0b381692a1e41bc9aa964e89e308fc57d883525da206c14a86090c0a182c65e44efa0524f0c80844d5849a4f0c9e58207231a5b9c41a44cb85ae1c7475f8d5d2bf212e611f8cc0896b1a842a28d9e896309cc11d958e895f005484c83e9035911feb25847e892b33041478d4b1c0a3532247c377075655b413f41ad847a06b2246c56319a91216275859908f200d223fc6e109d61b4c2e9436986d200c2237c7e52939046e08d9540885b399435542bf857e2d0a1eec67b03230cdc0c8879a821f043c1ee41fd8d6a023412f81fd193211542c544258d6a19d4b43410f821e0054865435383c2165c5e241fd993e325c940833724fa021c00e41cd810e325a087c1cd021e0fea0bec0152191043e1ba865108b200541f9810f213210b423780bf0826088c21290c903fa0d4c95487b52f022d5c41284e9065630ec19c833f068e311461a8c57060a05f21a9c223011e07f495483530cf20cdc3cd86fd29d111be1ba865108b2023c12f80bf0cfa527c15485cd066e09bc3cd442d821e00541f986b5085a02fc20984250cee10741a9c22318ae088c84c83d32f022d5c1a98c4483fb07f47944469806a10ee23c80d4885b1ad412f83d3017e104c1f48c96821f00541f98261017e104c08784258446309420ed2a91e523d140fec75f1e25043e6d38375098a194400a81fd021d10561b687bf02d21dd4011c02302450fee00a8f7887f30b3c16d82252e250fb622c808f0d4200c41dd80b0870f0dd40ea8ae8839b07341c343dd802a3faa1cfc03d28660fba1c3c01504f708ec84441cd839a005413d8fea857f0b7c9028aa284f700547bc873900e208e422c808f002a0aa432882cd098a09bc0fec1fd218909be32893cf0d6a542c3bb8da71afa19f430784e702a107f69e7812d002a42a401e90c90d2a07f4411859d265e221caf941fd807a477c34a41e7847a42620e6c0151fd6043e00a8ef101eb02fc7bc40a584ba4df2039c4591cbe0dd200ad503021e03d40e6812d00e64a7c7f380a5002a095421d97d31256001400088d1245e079c0b588b92159079eb4f831b299d0736039955c821f005408780a4802b0054052843b036f08fc439412b86ea031208bc117270502ce5f18ba6802b03d485880f50166012ca8180a5002a10ec0959095035f0944bbb412ba16619441fb85cd0b8a387c7f38fcf06e9045e15f964c82272bac8ca40b381ea029449588d1105e02ca07ac26f014902ce57590aa814b079c58b80731eba02940d78073016603d47da839f1f5d03d632e8008816702940d7801500e6123c0598fb51f5e03d42e4868711724d0c00588d111ae48bc976891d04ea499c91180631f4208e4be68fb681eb01cc0d78fb50ada10ec7d8846511ae2474b6e40b3814a01cc24781cd07ba00540f385c901ea0974be680b281eb24ac46b92ed00e6499c7b940b384f616340398143002a079c2e480f5035e1e5412e80b307ee597c9e487bb0a2e0ddc69f87a51ef902960398f5d014a19740048116814b01cc7ae81cd00e63dd421d845f11b2443446b891d25da234491780150c0207f404780f509b201cc2478457059a18f4587804b014a011c10d81e70afe371413a923524ce3dcc3ca825d01665f340ef950f27520aec15b827b03364fec1e48237036e0c6c930812b0a323dbc09681130329079e0d781e6839b07341c3963d12550e1e0d7807308760e1a1eec0732ed90a763e2858c835f01cc0628073035e540c21d845f11a2212c039801501ea0f74328804b1efa0a741ba84dd09b6137c1f68f0d1b8a3dcc30783f784ba5c821f6c0731edd0f7626c83751eb903d6a8180731eba01cc07a8f7a8607194435a86a681eb0c0c1f980f5087651c446b891d00e60e1eb6e8f82860701cc0d783f301ea01cc2bc8601081e121c7088d511aa60a8635a858e846b0a8411a418382b2060c14b42b389a210b214dc25d0565099e35a85488457169c24194f48417157c27d41f3a5aa1a520f8c01b2a5d06e632a8302836f192c13a92350d2213143d18558805b192cb5c4015802a00b40db403380665daa02dc22b0535005600a946d00b505b6265842c80b701cc5c181f304ce00540b6843b0ae2117446b92ed0372016c0168073040e0e240f88fb71f5e082c0af4267805a02920f8c05b0ca205b4016801500e610ec2af84c708c606e446b88cf1ec24bb4462805f040e07c435a83891f6d07c622c823b052a) (ReplayFast.packedGroup 6 0x1acc02986510152010c1588455034a35f416684e1253a19ec1ce878307a615fc1f4858f1a710ac6b0994f928ee13ba054d15d22f215fc13983c3027e02a487c836d056245ea27bc579030513be07b91b0899742ec07bc27301ed116e444845a895f160c2b691c085d33a8496f8e3e8563058cab793df29f901fe02982b100fe44f481b91a904e60ba488284af1f7201146d38dd3235e46941e485812b8512be02991a9040e3642174c20700a612146c88fb880ff014c03f82e9201e43b4251c57f08ca056c13994ff119d0ba6158805305d240f42bf82070476119446888d7105e4bb49e596971ec6369c82142e980a60ba485e407f8562014c24284a31f26403c2bf8465047e09cc03f44a380a6121411d84a31ec612b62bf97da89471104242805305d23efc01f945c890b01144e142b180a642dc029848d090a0ac4807912928b243b2158c0530562014c246848505d245ac88583c3026209cc6ed42e98afe119446b92ed05d1123611d823d225112160298651060e0b14242900f225244fc1e1827302c656a2242c0530ca20c1c16284850563408481e820705611216328830700a642f402990bb040e09ccbf042c987a6163416442e9840e0ba2233c043043d10de35a865123ba114423f867b0eee0fee24284eb08ea3d5a1cfc4411d5d093612697d8868b4814354432d80a642da174c23b2b190b1621e84412075079e139831d03cd09ee1338bf50b3a08e43ed420b91a24cbc10541e7847a04e4ab995c11145018603080d1006906c612e964e821f0cdc93e40cd8efe13aa055c4df06e9014e00a8651019a014c04693cf29e6097c024812d021e566ca92832317ea426413c81b11c8a444c88d81f30ade02ac7ff41b1819a014c13c94f3021e012412f952517ea0f4c00a83e90ca20234191959b03ce06c213cc049011a09e4154807b0689079e84c872305d20b5c17186cd0dae1c7c75c817505820cb40ae8bfb17e20cf460041b1819a014c9e794f3021e012412f952517ea0f4c00a83e92132194404683232b3606c40f381f386ea555c28541e7a08e05cc0f3815d17e106c6053817302b608f45f841ad8f5e2022029c05307f50336066839e822b15740b18bf281eb069494e937c819b014c00a8115019a137c1b68375202203d40d8417d858a1c3c3c78518819b0054844865100a6045406683fb011a0c8c00a83f303620dd426e81ad213209ec197820502fa3adc88982a3063a088c117417d87e60054066805307f606b40be41b1802a3b84a1c9046835b1e5413097cf0446107420981ac82fb0fcc00a80cd00a604541fd8feb04f6081484c824b02fa391472081b1270a088c2098b57014230920bec3f3002a0334029811507f63fac84c827b0076388c7138f0d036221340f9817c84f70dd426e832f213236c46d78f0503620c74111841d045f104c61d40cd822a014c00a8651019a023402283231ba6426405f8fff208e15a441540cd802a3d947ca8de1019a3eac3af8fca822b09ec08a42158dbe1dc406993d8822b029c08a80c681fb08f407e411580a600541fd80451ba6426408a8163285620fc478823d01fa0914210960a822b005402983fb008a374c84c8651011a0c8c8a29113049612bc0ad81311076212c917811481fb003c877409581260312029c093018a0e7c029809506ea137c00a84930ad223b487d40958ca2023c19180152309014e04980c507e603f4207809500a60e7c049801506ea10dc26d84df094608541ab822f04c6505c1f483d30b1a4ad469384ad1a5108568a294d121dd03f604a8053073e024c00a86b301fa085406283fda7460332131c37509ba099c35a85c50b9a5f7a117c37509ba136c04986510f2a09741fb8bf50cfe183c1f684ca812b4f2c41888b32c620054864839f279620c4459804107de16740d580930ca21acc9be93c104c5014e00a8ef122ca0054778839f002a08bc02990c9002a31d49cc88230472094404a87952131014e02980150ca2197434286010d664f0484c825107f9085639082e905c61c7472c8215292503f607e89ec87fb546472193171b0220b441882010dee22ec96a8ded07fa58421cfc015218a0e7c00a846721510e7e00a839f21890f660d283d8873f0e7c087848d07f653cc00a908906423bc2246c39f07f600542469075099a00548548133285233b2246c04506da270c863848d213113562b08fd0873f135427d84ef07f6043c3598651002a3bc483a90a9002a42241028053244e0e7c411859d114a19ec33e875b04c213dc84c44fb89aa13bc00a90891de200ec1b6922b218d13be00a80f581ea3faa26ac10f002a53cc7bc44af80b200549ed8ced2225119eba192ac84f70db400a88c3218d060e0b1956e821f005486280152192043c0c183fb182a08be00a90a8830708bc1f9840f021e00540c190a9002a09ec35a83d30b1e0fa42ba8d2884f736840859074845f0054854875f211106b613d8c248307043c0c1801504be527c328867d0b9a02342e28eb507ea472c9e7812d00b24f6c0b1883f26925acc0d691d283074f3c09683f308ce060c209822e8307043c00a8183035b369c84c83c30359119e08780a7018e00540c18da703cd060e08784af04be194433e949f279e043c053801507e60dfc1c2956d240a10b422a858b219e0f242bd8d38821f197408780150306)) (q (ReplayFast.packedGroup 6 0x42ac0c790b480ff00ec11085ad040a01fc9b6905280ff3fc403f90da83b31944090867b025a02349e684e508a2012c007802f0f061c241c0858b07a6088c0ec82091892318461b834b2e7d07661e9820507ca47b40ec9170815b11443288d7d024202349e684e709d21394025800f056219f4b45859d253a1c143ad93a10b261aac13697ad015a0bd41108e6d0496408a158c121011a012c007832f0562383c196c0a106590cbe197812108a219446be808d279a1394025800f0cf6069c9d087830e12398c11180a12ec5069e22885f30b36069c216432f824202349e684e508a2012c007865101420cbc33c802f0f061c241a78381a4ee17b413e8b4324150d3e1119762805f11446be84e90f364e843da85f30b3623e4355802f0172048a197c121011a0284328804b001e19ec1588e0f065b4aa45af4221a552510a056c6511afa012c27393a1253a164c355826d065a110402680ad107620f499792d5247246641109190865b40ac1ae902c85eb00ec1f788b5247a1d6c11090db0d863fba178ce2d26ad0ac622886510d6635f42e385c104f74e849e641ed98ca1f2c63341cf883231520dac6510d6635f4166834f2a0a099a0d7c57d20b104f62a5840a825f12442964121801e032207ec4170b0e314203fc1b51af5003e00780bf025e048407e807f211252cc9e190c8825f01fc7bc412180fe42a207ec053216e01fe00780bf00fe003c047865101fa0484055810d1ee204f4879812f2a7e09ec4178383261d04f6020843d0ada595c0d782b117b9048603f800f01fa3dc449694d924b103f604780fd015604347c890eb226a10f409794fb0ada595c46880031096474207ed133268a2bac7c8407f801e02fc2568f7500fe52cc3af8f7e80ff014c2568f76801f01fc090813d177a031404680451ba6043484c800f202203f48a2400f83da0484062813d00fe2ef4a5982f1039e023408680451ba6426482491d50496003a0e7c07f2966048409e8bbd018a023408681ed05e2010c0228dd3213216b40e790470496081c0dd95091e19073e0f6807f2966048409e8bbd018a023408682f102e64f3426e80451ba6056c2d69099065e092c1e18207063a30045f48c07039e2fba178c043008a374c84c8fff222a092c1e185ad040e09cc0dd885f052104f609e8121218904f609e804503da0484178832d05ea43bc0859010865b04b4bc2882485eb07b4021807f0ca204f404691dd098a50d2178c13d03da0484242836d213204fc1789011228a058c2b1936910aa4cbc99242f1824204f42429099027e01fc328808d23ba1314a1b81ec827b07b4090807f296604f48a18fc72786473209ec1ed024201fca59813d2bfe3f2a09ec1ed024204f4178933d1f2904f6090813c85e307b42d693d102423de209ec13d1ef107b6854812180fe52cc062808d008a0bd409081ed177a374c08682f120064094290905a85e3087c80a8ff90a42402a10fc0430b5a4dcc1039677116e11b484e41ed82420bd403f8651018a02348ee84c5296607b4847905300860bc48018133043d0bc6a59908f0086194404691dd098a1214812813f043d07b603f80c505ea0484328808d23ba13140f6857f1d5a11948098ff911a204cca1341ed86da07b480a90510af23ab20f6c43d1d5e3f8a090c2f500fe03140468045296611040908bbd1ba604340b982f1211e31ac0f6808d021a2ef4a59911f008a374c84e857f2a925b020f6c043021a15b4b3b859d04ce0fa41e981ec85e301fc0908bbd018a02340868173008a374c22082f51d5e117c467883905e20004b13859d04ce0fa41e9838303da056c0b190f283db1634606412185ea01fca598121211e010cb0990d283070234196412188820bd403f80c5008a52cc03286850242060c28e8eaf21161104757865d25be07b20c1c441011a3abc22f88d9221a060c196c26107f5060e0c1914d070244aa0c1c4410af24b7c28f818321e5048622082f500fe1944062808d23ba01142288065090a0db4757845f119e20e4462832d229a15b4090432d85ea110422f88cf1d5e042432e868503da15e44628839018a0db4242807f0ca202348ee804508a20194090c58902410bd67f3807f018a023402294b3065a2ef46e9810d05ea44048b0919918d604c42b6895710a65b0217ac08d021a01146e98bbd094643fc17a83ce865b031403f94b3065a46442bc84392656440221cc579296612141b6919922c2058c09f936926922354af4432d818a0cb424290ab0af24cac83843fb8ca24774228847f0d020cdc1fd432d80fe0314328808d23ba1314196946f08824d0c46888d7119e212c9768839079e056ca7043cfa1d610e487a432d86da0f3c46c910d065a44cc89a84f7224d0cb6062807f0ca202348ee804508a2019419643cfabd253ec8c7432d86da16242bf846511ae233c9768839118a048421c909c82431104262808d0ca2058ca7e853104da1e8ca2286b50d620fa41e98c0d02420f3a158c04128ba589c11c8dfc8153010c0544115a13a02a6af3937280ff0cb40298fe900a601fc13994f9119e20e4a7e815b02c643b41b6913e80ff0314022808d009601fc35980530ca202a41308da7090a54949be97cf0b1e171c2e083f502e6045402182b0822b45e48bd823b022902a6062807f0152023408680532f22132a054c08d0096) (q (ReplayFast.packedGroup 6 0x5fc8dc91b3027245e20bfd0bd25ca2344458962f214d04563c886e6815302a40078ef3001e031c0078121004601fc02580a904c203d4328808d08aa0b3427081a52d1259542bc85d90be61b9c3c8965f0b3a119446b881b1dee081c30640a98096008c03f812104c202a407ac651011a115416684e10d6635f407a40a98242008c6d380a921a6045417a803b0d8616b40d79660822b048401182611b4e01fc054800f265a434c328808d08aa0b3427081a500965a24b2a85d90be61b9c3c8965f0b3a1834483881b1162235cb1783c0815300ec00780a9022a08249b68fe700760a6208ac03b1fe2541c9b640a9801e0484011807f0ca2023422a82cd09c20694130804b00d65a24b2a85f30dce1e4433f869d24a6150c0fb407f801e014c03f8eef001e01fc779800f0242008c03f8da7011a4f3406a8f530152045477b846311ae4bb41038388822b3d547568f2c80ff014c08a90b9022a0484011826100a601fc9be859d02fe0b14102804f164a409c02684b082ff09849be86b31b4e194422c83751cbe162c2bc81790c2a0814628407f8242008c6d3807e822b04840118da7011a4f3406a8115215605fc21e839682ff47a48f281398b063ab208ac1210046369c04693cd01aa01fe007858b00fd035622886510d6617b472f407f8af2098411192a90476309a011c00f0046031a028c20b08c5013e190903a804704841ba802306da08cc270808d034a014c03f804b091a003c32880511e6e36b478e8f03063a04e402786b3253a19ec1ce87831e820f141e98d0e809f088c79d8207009d0146090837500460db4119805300fe012c246808d001e194484b820500a2441c8bc94430ebe0c742ce91b30d6619ec1ce878323720f140bf82f11a1d01461028053024201fc025848d0046425c1ba84e1011a06942628459001e194402886b31afa4a7433d875b027e0f0c2bc8f4680a3088c2098c25014204fc5ab404f96a60284610402380a601fc0078023009e3ce478e85211e05013e029807f21721944029812100fe0dd42468023001e03543599097098a013c8bd852121f1013e2bc813f0786081401d944311ca16742da85a5090219ec3ad84ff11ce238c91e88a925aa23541b0835f15fe53ec157804f00a24424752831e81ab088c2098205184a02845ab946f043e3f62011c05300fe0dd4262800f00463cdc78e8f27027e119a011c07f02420dd427384e900a6012c24684c508b2194406a86b31afa0e8c94e937d0cf61d6c84b82050786008c8d8856d2629008e1e1813f0af213fc47388e925da4434148936904da05648f180a10045035601d807f02420dd42748053091a003c32882230826035410283c30a4a309462286b50f6a028443a8b4f16ae30d419f8c3a81ab459c8ae811522d501fe007812104fa0db406a81d900fe0d941b6808d279a1314025838104d60ce635a834a84d7092c1358207031e1d7c79a426b9dca3c2c7ad813904d50356007812104fa02349e6836d00d60cbc27081a500961944b2a940905621064a9e85430942494c34e832d013e0352158c6b5056105fe6148c4301422d7c19f8339068e30dc6248c6f060a05fa0ecc08d279a114432892770d66076213ec27d069d069e04693cd09ce13a422886510d6617b46be8e5f253a069c33d40a99e6a3d6c0548f5887472ca4ae4832a834f1e0c0d393a087033cac1d18f4c86cb3b7c78d839f1e4509f6025827d06c90dc632886b50f6a41021b2c121011a4f34035832f2d121144007847f083201bca9e89c50b3211d41b2837109d6494c367809f0d3a4ee213ec121011a4f34025800f0ca20e04017c08d279a139c274968908a2194493b86b30bda4a7413e94870cf6482c19580a1005e10521c0c57f0b12139c0468223083201bcab0953d138a31440d48b1506e24a9c93f82ef013a04fcbdc402f811a4f3405086b50ca219e43c1802e81ab0354a9a434f801e031a1a5c4510ca235f404693cd09c206940af87b30d4e5f942f9827f0dce0eac3c18d5f101507b60f68c4680ff003c03f80c683ef106493a41d98bda0cbc0fb842c815b05bcb4484510bea1a74033407f801e048404693cd00fe01ac19781d905ca048403f808d279a01ac19781d90d6a003c11180ac85cb595434e92530a865e7a0ecc00f024202349e6807f00d60cbc025865103b20754158832d05ca08e4954946f1fb216b4a2141d9811a4f34035832f08fe076404f9486865f11442f6920b08161d442a0432d8cfa4a2cb4542e584460cb2158c121011a4f34228800f0ca21ecc18185f307b21e0c33d86ff101214d4bcf41d980d602349e684510ca211fc21b83dc80ff003c03f86b304461ad4090808d279a1394056c58b07a64aa4b3583e9188d01fe090804b08a219446be808d279a139c274800f015a01fc2ce929d0446076415887050e1619fc11c822125520b9417ac32120550b9620c8c5709f2313a158c1d9024202349e684510ca235f4025807f2742164c04693cd09ca114432884e7085a0b942528f5683b3003c090808d279a13a422886511afa012c273807f253a088c2ce80ad03b21c14385867f047208849548c5b21550766090800f011a4f3427484510ca235f402584e700fe4a74bd693a080ff048402580ad08a219446be808d279a139433d9487047207640d393a10f06398c03f92a9212a) (ReplayFast.packedGroup 6 0x8cc1789099214a160cba084b506090c7e2a386b506da079a18ec451031e5afa182cbcf171e2e641a09099213a10f422e88d1105e02640d98fa081af19442c497830f6602e406b4167824e04a40b3935503e10886110974085eb2eec5cb834117190bc65cf8b8917260cec5c542e599d2339c67542b195b63654631429980ca0a62157cb59179e2f345e88bc712722e0214cc4510d3647fc205429199c20a2c698427d88a2126c270840b0d361562135c23d214908be02092aa84432ee45f28be0843f138c6fc420b88a21a6cb1c840a841303bc2c3413d88a21a6c09e41f782d21dd20f3c5670591076669f8e011b1a1f2c69d41d78e4659f2081c1032131073e2289689132106ee0eb9397101506d60da8d0b1a4106d60da834d068234320daccf5067633fa0d7d7e504fe1ab20d4c8130f5e4e5a0d3c42b0d59062e29d818b0449063e1dd83b70d59062e90183b483073f1c26a8fc882730d0c5bb8b6716d104c66c58d870f9e34e2090cb5f24862f7a081d09d214a15ac05940f58ca200ac1ec40d788a21a9c1ff855881ab2b645a384bd169902a64d08995096e256a051c4190809013e636804e80ff0d445e0402f805e322c2218d03067a344203bc07727a242d203bcfdb1f6e3f5c5928ed8809f2eec5b68351174100be1de92bf1915008eb2193dd24e9003e0118053216e0484046865108a24f34017810d09b6003c35985ed24162a8c02781b4801f0484017808d279a1374328924f001e09840a587952e42016e02d833100b60b441d4926b0725016e1c8838f060a49aa007c023001e3bc4011800f024200bc046810d00b601dc20e91312022451401e934e80ef0c847f5405b8046422401780232132003c20e822300b62fd411e83e907a6308a02dc121011a4f34328802f249e08cc0119099001e107411190a900b61b543718ebb1c82174c2d6831d187d016e090808d279a1944017924f0466008c84c800f083a088c02d8121005e19449278023001e1074111841900d6023403795612a7a2d5c0d48b45014600d202dc4192d12114404686512ac230ec6a1834718ad00be090808d279a11440078651005e1acc2f6920b1546016c1308da726fa0354b1c83690b8e03d427084030912040c313891a80b70484017808d279a016c197806b03b1016e35984510ca217b4551808d279a139427380a9009f0b7416d8c94805f008c844802321521d7c8644023809e014c01781210046016c007839b225d013e007802f00a63bbc029802f0046048402d800f00760234086804b0546013c102839b269e409a02dc053005e421c0178121011a008c086800f00a6194402d82612a4a5c8401b82230b3a104c03b96832c4e3c9a03bc65104c25c842ce8077041208ec612405b805e003c0298eef069e003c0298023005e088c0558375046601fc21e80d704123abc098805b22b904c601180ab005e014c87c40d786ea008c0558233001e014c017822322d6442c18e8205045d01fe0908375004602ac119800f044600bc046810d00a6427488492a900b70c74117402f82420234011810d0096194422893cd09b600bc35980d51afa0d6c133402f8242008c328808d021a00bc02d82611b4e5494b9080370b3a01fc21e9627210901fe89a83832cc1016e017800f1dd200bc090808d279a1944011924f0466003c111810d2552035c02d91271a7a310c11e86b500fd016e21e808d279a13141ed803d08be589c46888d70b3a4bb413388952da242941e4805a81af427406b90f3047a3084050813116a500be007802f1dee1d7c776402f801e04840118223005e194413097210b3a052c03b8209007608ec0dd8b5110c220a446b96bb0316119203bd0af040a08eca21402f824202349e686510046493c119800f044604340178077041204e411d807f830601fc1e990ff233e0f2418e8c38830742949ac83c9262904e6104803b0b5a510cb13843d0496427203bc02f02420234011810d040a08ec86d856d027100be0908023001e088c35a802f0412073a017c08d0ca2493c086802f22c246642909100805f2fd411c82670b3a0882011c0530046421c090802f1b4e0984025808d279a01dc07a80d480ef0d3c011800f1dd2008c84581210046012c017908f2d1202349e68261001e19442bc846500ee235c0d284e1103659542ec85f325521834373859d013b1e443404077824200bc6d3858b004615e4007822300d6119446992d5255201dc0d3857908ca235c97688d10af227640c1809d031d069e23288d325aa01dc4ec88d725da23440a2818f96b24234a6e818900b500be0118053005e421a0bfc757065500be025812104fa0db40bf802f03b105fe090827d0096008c007817f031e3c547878edd06da3bfc19c81e71e31063e011908b0046423c0bf812104fa4aa40258339035e08f40d7818f203a069c89d41afa016449c0d3c03d0db505fe0118121009609f41b6808d279a003c11982b107a605fc78c8f151e1e3bfc3b283c5063a08f46888c8d0cee343a0bfc02304fa048402582b10ca202340d293cd06da003c111823302fe0b94196417f87a605fc954912b21e20c741e18c3882ff08e4954857902730fa498a40a9805e069c0ec402f811a4f34035802f065d01fe21e845f11ae4bb4a124023801e014c0548eef01520484025802304c201fc07a8da700a6))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c168875706610706ae38a5c835b00640158b2702ed06465e58bdf0fb22eaa09cc923257a007209bc5770ad608fc7e940d587665afa03bccc103b2312c24a828f1c021f4c6a7404f80ee04dc8404011801e00449e7804f06da0542027c011001e013cbc993cf011a4f34024825f190e1144328826f02a20f4c2c5820909d2173419695f300fe021cabb85670d3a035206bc6a10381013e007804f0b9a00449e78c8704f2031cb4480d681eb1a84bbd8b4281af06440a8404f802202349e6800f04be4f3c22886512be619f43ad83370d6a01fc93e95b3167a52dc47c820b009d03560e08ca4809f194433e86b507a604b40a883070b16035406b823d009d035e06b92e90fb21f346508d05067a344a06bc23d193a324c19a8c8881ab426484e835d2135004606a83c7002102b6228806503ae011c990803503f64f32008c0d50ca2114447d935b001e00442e68aad01920194023859d190e055c1e982ef079a031413d82cf042e0c440ed808b090e02b462680f50b1205d492980d70fce57d435340d782ae151c09c88090d4a2f6c1b79160815b003c062845100ca075c2e68c87015a4e8459b80d70359040e1ac843b2799034e06982ab0f5e06ea06ac0c9001e004406a8047054a17346438157020608241354103801e03140ab85470192004406a80470b9a0b0416a81c9274e079c0628157044202b40f140d58192003c02380110b9a321c06a86b504120554641810281ab151c0ab8bb7018a055c2a380c9002203540f3c00f06ae114403281d703cd0356064800f018a0d5c04781570a8e011c00885cd190e1944148867901aa497c1fa8b950b1242642bf8bca852303240088651018a0c7400781570a8e1734110873705aa09ecb4580d7248e2f2c017857f213109ee02385cd190e071c10481e284d71ad4228806503ae003c48680c503cf0e1c0f34103801e321c2e6845100ca075cb6b81910cea1ad4062890d011e0dd41c380e90466162c5ca81028443204c165880a8413114403281d701224c840c841e3811e01ac234837480ef01dc86741bf80365b120c5d5b3061a062a0c8c09104f505c65bc8b750f9a2dba074c06508a21a6c17d840a80ff19dc087801c80df343c68083411a8d008e03780228023003c00881710192020c03f8677294a007203fc01101d205c40648065010a49d48fe858f08a255dc34d869d00de003c04181d702ae151c06280b100fe0ca41e98bb504424294bd4912480ff5b5c9fa83d106120c5c92e807e82e300440648085161503a6008800f190e114432886b51afa03a43c1877714c20324023806501060214b7081e12aee49d4373802b023103a632894ee815b1ad40078c870192011c06a401182ae0042027cc91190a0cd464c40118ca2013c0748677001e00440648047042e59640f1802b23ba021c22895770d6a5b5c0b88191015a03120b8c0e908a2003c00880c9042e019404395770d3a075c10896d727ea0312074c011009e05c493680c9018a0194043927508a255dc00782172cb20844328808f06ae0c74901964307a6151c47c84a101d208242b3949d037e2c44081418f97562e7419a8b9082e30044027800f190e03240238087148203562288091264209aa008c04f08a2003c00886b50cee007493e8337003200ac0ef4011809e0044aeb8011001e013c064804700ca022c24384510ca2035493e87470d4e0ffc2c7891a81ab003c0648047009e5bc40c7801108a219440f881e10056068c8ee819108a235f41e980c506320c749fd80ef05d5004600780c900ca011c045804f2de2063c4868291274e596416882d5252211443288d7d0f06321c3bb86e7090e03140478011290e4ea423d80d702e2126c0ba80d480231944008847923b90a4600780c92de211443288d7d009e1e0c64387770dce011c0c7925f121a078401581a323ba0f6423a8291135e0e843fb87370d5a0b4413f80b90aa62d24aa6857f218d0a4624385891235063e6438451012209ac087809108a219440f893d5259e0cdc1d18123031e0b0c15e86ac84d719446be87830eee4e841d1970c84a3119484c404f82ae013a0e0cd290516337203fc0912dae321c328871127424772027d48b0d6a03240078305274e013c0e083d300fd070603280471492070404394d324ea02a65a2803480ff243435a8065001e011c045848701520a44135829900fe0944708407f80fe2e8a14cc3c516d509ae13590e516e22dd43048b5085232434852831f05221a745ad909e85230a845be828916a902a6243890d0d6a194411c831f01520f14aa38ade815324348728b5b0d3a0ffc14c832101520a4411991dc86432b7c57a8bac85230cec148429996c62f62148cb53051a2dea027d48b0d6a0f4c18293a729161ad422880c90532292404395770d3a1a6c0278cc1064234bc696829086430a2c14887cf19bd0a861458b850faa2e1a027c04f21490a6618293a729161ad40648065001e011c228808b06420a8414c854701621a8411042998532151c110432188a242948728c6d16b61a6c1ff858f178e5cf42b3431fa13242942be846511a220bc04c8f7285eb0bd468a8cf3068e341a182c00f0192522c35a96d708a20f4c2a380c5063e0c1410b80872aee1a7434d80ad0162162c19482f1213242942c19740860b151c35a83d3001e007411c83750b1e) (ReplayFast.packedGroup 6 0x19446a191dd09ba136c7e7860f04ce57cc34082330b1a008c11c80ad0b1a06d40a682f10a3627347c5847d1b02050a056d099213a5cfc128843d11a206cc4178fa1139a026203bc451002201940eb800f0006321c328806d87ee56742e68fcf025500665e495b3061a480c72d4011801e004415480c88023000c0078c8708a2194400880192582350a00cc00f0006194400c802babe60322011c70f22d900660078011190e17347e7806c80230b8c228865105ce5a2413f8d588007003c64384510ca2004412e8003008e01940eb80ad053648fc00c858f004602741ea83af075a23ec0748bd704fa0452011c00f0536163c023825d247e114403281d7190e008c3dc80e900561b9c24d95968057097415d879107160ecc5eb4023801e0a6c2c78023042e011c12e923f2a1e114403281d7190e0bac250822900561e443bf86e709c206b2015d65f1d961a0a011c00f008e097491f950f08a201940eb81b12752077c015802108a201940eb80c502de4fec17580ef09424942010c25d247e12fc9e740198ca2003c00880ad003201dc04e829b0ace162c001807108a257e40108023075a02c203bd3cf06fe57ca010c09d053609740d58651003a4ea4491929106c60ddcaf9965f0d0604a49669585055d006600880ad000601dc00c806508a2021cabb9275004211d4036d3cd06ea040a010c00f008e097491f845100ca075c64381390d3a0084007804704ba48fc228806503ae1944af980c5016213cc06a806c8033003c0088077015a0b4417080190536000c066848701c90336007825d008e077c01582e10ca2129423a91dc80ef0044056800300ee008e007804704ba48fc228806503ae4d5410b8c870ca2021cabb92750046127c09c869d016202346d095f3019a4f3203bc00f0022097400180ad2a1e114403281d7008e48fc0d882eb00ee039c9284077801e000c0568011008e097491f84872a1e114403281d703620bac00c829b0b16246c056800f0022097400e80190536159c2c58003008e48fc228806503ae321c32880eb093e04e4449877f2be6597c05886a100ee1d64872836b064e56145e34019801e004412e80ad05360062074c6510efe0c9410f40d1826e08fc0c140ad800602b4007845100ca075c32880e901ea028c08191dc815b003c001801104ba368c2288651015a034410b81c3199e0f541d783ad0d625afc0628211042e01941bd811f08090346007801104ba368c2e680ad2f16000c02384510ca2034417082d1075e0eac3588065090e040404583ff01c906be0b1972a81a3003c008825d0006011cb898da30b9a02b4bc5858b08a201940eb8bc907aa568c187802b279a034430781a788ea0466238891a81a31b7c1139522815b003c008825d000603440e881c30232069c96080ac834f1dfc192838a8233003c0e184510ca204643bf86732c82069c0564119801e09740e181d107164b040e94103811a0312074d79306ae0312068c00f002209746d1858b0ace0344339813c81a3003c008825d0006368c64385cd008e08248fc80d105c2076c2b3858b00ca073c0748103071503a6228800f002209746d193cd0006527c07482e123f2011cb89806503ae321c32883b1064a1ac4307811908e203962c58101123503460078c870b9a011c10481db04ba5c4c228806503ae1944072877f0ce6590430797e50d5a0bac0688331035e10ac1ac9644835f194405f81ae81cb003c64385cd008e08240ed825d1b46159c2c580650382073c0e4810301da121c072891a83b70194023825d08a20b44ad182b700560c640e093cd0efe13ac23a925083a74f343ab80ac839f27ec52a828f13ad070612e81db071600ac1988757279906b625080d11671053eb128d86827b34e465a828f18c104e63288d7d0d0600863c8979c8007003c00881390536163c001800f002209746438651027219f434096d70f221dfc01081cf0dcd0086228849b09c215448ee854f004204f209cc0030192003c13c80c701eb5a241c340a389c22b9a04ec30d036101b60a7838e8033248c59e801c8007003c008825d1b46161c04e8019001e004412e8da30666194434280c9011a4f3c02480c7279a04b41b3837f17925e1caf9949f03c6167425381c300064ba42c18ef12192083456d87c90fa631ca001c06d219e000c6338c3d184e318c63286eb281d01b6158804f80063bc410690c880071194468884b009e5984001803d1dce4f9c77a404f9dda08348574019801e004412e8da30b0e0274007801104ba194400c86812dae1dfc036865123ba0dd404680c28033004404e8019009e028c3bf81ad09d5028e04e8019009e10cc007801104ba031c03580a30dbe11e41ac80f50715028e008800f04ba027400c804f018e01ac219845109d61d5c1c58359168a028a07ac0d50661013e007801104ba368c2ce809d0ca24774046804e813b003c008825d190e194404893cd039e139c27496d72742183c04e4019801e004412e8da30ca203d434096d70f221dfc09c8019279a01b627586d908ea106493a8017296e01b448982b72b6607ba00cc019005622340ef95b3293903d6007801104ba368c228865101ea1dfc583867307f235f40e0860f279a06b623a979f018d03d6007801104ba368ca4f81ad279a173406380f503ce01dc0e981c30a76078a0f3c9230e66)) (q (ReplayFast.packedGroup 6 0x3c0308e6700da0184001800f00a648c411c825d01d601cc04183c51a8235143048c48810746a48dd917d1f7e0b140a0406d80a6000c01595d7004501863288053000600ac0118673001e17142e6806107b2023c058406180a6000c01580230ce6003c583808b0146040c93681c3018a02349e7807b010e020c17c806100da143c58f41038006014c01580230ce6022c0078679023e040c06293cf0a1e04848d784af0279048609e973f078a08f464d411f8ce619e43ca81038b16159c09e40a38006014c01580230ce6031c045c65108b20dd415f8b0880c3162c2b38d608057012c74d40238006003c029865100461154030802b0d6a057c3d988fb04da2c24bf286a72be6099c14d86830b2e17ec11c86dd06563e1c43a81e102ae011c20b82f5009d00ae030800f0ca2022c007802b00c2008c051805f070e5ad416b83d4819b017cb5a809d87a602741ea408b8a221a02030c02308aa000c32880610d6a1ecc584867a80c3008c08f808f021a00ac007808b0ca20184af9800300a60dd425a858f081e03a408180cc823f003c32880612be60312045c65100c219ea03bcfbf236603540ca40618006103c01580230006003c02980a300c219d41c380bf0e3a1c7c75984b91bbd018601180a30056017cb5a808f021a003c2e685c5008e115400180530ca235f458480770f6e03a4307806101165b4c8fc858f004e03546c440a3804603141b6800f0b9a171422a800300a61944046810d059a069427080a31c160ba474e40b1818a01de328808d07b100ae00786510056003c0118077011e043400180530b3a0e1c6d68e751d3a0174759803d0aee598203bc00f0ca201dcaf980c280ef003c01184550ca2030c04682cd1322028a011c65100461ad403b867a813708e4bc08547024203d203bc00f0162011c04d80230d6a000c32885c50b9a071c03b808f08b2017c1318375006a35f408f8b0882530b7c1d783ab068901de00780770135047e3a893a108f213aa058c0b101350456a7480f59f7e46ccb34917c8163003c12f80c8815b0b542548b388137542c0114061808e085c0e1806126a900be0188caa8047000c0078053005e011c01180f52b3a097cacd81150046003c07a825f2b3a0f4c056973f01360f1411e80b0815b008c00780f504be1944af9959d0b9a17141e9858d293e026c0564115a35e47048528521221d03d6029800301ea08e407580230ca2003c06281290cf609741e9811507da047c2ad840f019904a61ba84dd0b8a173433a97de823f000c011800f018a00bc1ba84db09ba1c743078102822b014c00180eb01560dd41198073078a163469c81b507da248c0ec41039246103c59e91fd183903d60118003001e014c32886810b3a17142e680c506ea3f3c6ef88191ce902c664f87d3193902b60bb81d90e3e3f3c17f409b8ca247e43404023805e000c00780530ca2008c04693cf04be57cc05f858b293e16742b380f50136129c1e9848f01620b9405682b1051232e465d87c7196d02b604380ac81eb159c8d791812382410c9d296608137008c00785670ca257cc2c5800323f2103c6b28d290faa358a011c00f01ea09741e980f5005e03142b3802300a6000c11c800f04ba03ac04d858b022a0f1469c810307da0762081c92302062aa40da4115a2ba42647d1892d22cd040e1e28725020607fc0f2887f25da232c46b87df0eca11948d241039246011c0f085970b0e07b469b86051a6903f66ef8e751d3a3a847558ea7008213c4b1a40f5804619443404031847a00c2077cfc5047e03aa018c23f1f45008e00785c50006194407780230cea03140478459133600c2037c3c500dd008e0778aa9001e17342e2859d005e011c00180530ca2008c062845900be162c2b380e907da266c6c483d5243a085cb6440ef8006103c001805323f2162c2b380ad01d346bc8dc8fc5125a4602036c47700d900be0178003082603a406440eba35e3f148c09649238103a6001800f00a656749e7825f07a6031c1ba81f30a0e1c7438f80cd1d6503967de856b1f7103568d485772365026e7df91b3237645f404d916a80e742647d1909d2c924572027d16b1f46492478e402f801e1944015800300a61674209802f00e6162c02780c70ace0dd4bc380ac809f003c064858b04be527c9e7812d011a014c001859d00e600bc20985cd0b8a033438f869f05fe00c49d095b30ace013c07e40cd811202b4700957c81635e1c17f40ad9ace35943e38d6280e746bc8dc8f4123022c948e0402f8006003c20985cd2f160c54017858b0ace1094628828f1a5100be0078651005e097c33f402f8006184c32880730185008e491978b005e0e2c011406d81da12aa017c9232f1600ba011d0991f46459c84e915d008258d2001c00f0006008cb6b84510bda482c3a386b30ca22a8c6be85c9190e01b411487b303ba18d49e486fd2a725e9c373406d8d66114432885ed1546482c6be85c924ee321ca4e846f2f2a1f9c6e381a90432077424f83008047000c3598651001e00462e4867a8007000c00892c1021900460078011008e000c5de802305ba0b6416d804b06ae4c8475b8e411c1a5a440bd827f1359008e0118003001e01b41318bf500ef097c062406d88a2004403281d7001e000c643865100da0f4a011d2c100ee1144008806503ae003c0018bbd190e) (q (ReplayFast.packedGroup 6 0x42f200fc00f0066014c001802b00321ad4328845900461e2c00f80270eee0e8c73380310f12103c65581cb212e055c2a3818e804f007c013804f001e006435a865100a6000c01580230f16399c018878901ea011c5e285970136077a027c053000600ac01180190f16194400786b5003e399c01880270f12104c08a4033801e006435a801f005f194473380c4804f007c02980030056008c00c878b0d6a003c32887e1004e011c01784590d4e165c9d381e0805f003c00f8027008e014c001802b004600643f086b50f0656ec39b81e105a60b442cb84ba804f014c001802b004600643f087f70ca2003c35a801f1cce1e2c3c4875b018611643da97e50d4e511401888f90bf609b402793a703e20dd4209802707a205544868b97171a0cd45d0402784da42f437080b9024604b485b80271e6e49247dd402786ba42ea00fc053000600ac01180190f161e2435a875b001e19440fa801f011a4f3c096802702f200bc0198067018e01ec02e82f880cf4f3c04686b50ca21164355805d016a0be202ec5c50d6a034c0a8402f9662009e007800300321ad4029802b00462c1c33c878b004e00bc207802080673a74753835d1d4100be007801f00a6000c015802300321ad43c4865103ea4f3c096875b0165009e001865100321ad4029802b00461f845848427001e1ddc38e860f03ea19e43c1878b0f124e9c0df80ad0e6d007e001840f00a6000c015802300321ad43c58679005d006602980030056008c007801f00324f3c1bf83d28033014c001802b004600643ca83d3003d008601382d30041006600f8053000600ac011800f018a023c02e8033019a003c02980030056008c062808f00ba00cc00f845907421944209807300c20064033405d801e014c001802b0046007c0628459011e01740368067061a0f8a036c4590ca223ec04e40678cee00741bc807e80c3062ca74405d8ce6022a019c6510b8a173433983d88043068c9db401f801e00cc024806104be007c046810d00a6000c015802308aa06e49e79501003a0db402e80bf0106008202ec01f0066194422a808d021a003c0248061279e0db44c8802180420542019c01f00a6000c015802300661e540868031081e27cc33b8a768067007c22a806100a6000c0158023001e19440648047018a023c02f806d01d25ad403b8033015607541ba84e10422085c015808700ba0224033405d9cea3a7402e892d1bbd019e03386e70bfa56d2055c211042e017cb5a806d011e011c22a86511afa4d549fd8067010e245c2cb921b0d4a03b436886dd0ab21e6c12e948680671154055867700fe00749d4836d070a00ccac28b5a81572f141a9859703be097408740779f7e08fc03b40a3ad1e3602044c6770da21e4430e8031194e32b43018ca881070b5c173822480e746a479d91c31f7e0354232803925ad01b694b926d0dfa06c40ea879a803f003c03980610ca2399c024825f279e023402980030056008c00f926d00da1e54acd850b0a12143c92f8173018e0bfc04380832382410c8528c03221d020e068973f047a03f2036c00f00e64f3c0968053000600ac011801f24da1d6c2c580830112104cad9949d0ace01b2044c00f00e6159c00f808700a6000c01580230eb64f3c096865100c2399c041858b04be49b406880d71949020e8d791c106ba46e2039c053000600ac011801f24da018432880830f2a01cc047845901560dd41be80ef0a12022433b81910162505c25781308113014c001802b00461e54018808f0ca211641be80a280e7020c02980030056008c3ca801f011208e433b8073018608e407280ea8113014c00180830056008c3ca801f0112030a051c6510cfa003c02980030056008c3ca8073054e03f41e2871f0d3e1a6c4f795b51a85020e02980030056008c00f926d001e020c11c825d0cee03ac07d858b014503ee0758073018603961e280871a55020e2c580c50106007c02980030056008c07785670162014c001802b004649b4068c08700d9028e2b380b10261020e02980030056008c077801f24da56cca4e85870826020c068806c811300c40758073078a0732036cd631a521f3c044401f801e018402980030056008c0368677003a028c04693cf070a007c22c850b00fd007e029800f000600ac011806100da19dc00e8923014601249d48913011a00cc9e783850ca2031c07d959b0a12143c0b982ff059a1a8c072801f2e7e03f425791ae81fb0f1464e87cd1941007e00f8e2917e50396072823d2e7d03ee007806100a6000c015802300da19dc00e80a3279e1d6c04683850b16159c03f86a301ca07f4613828d18f9039649f80fb188d02ce8d491bb06ba46ca051c00f00c2014c001802b004601b433b801d1246244c9d48651018a023c22c837507da032402392ef00661ac413680a3006201fc07580730156142c1be8d4302e2377c09a8e3e81470074491870900560fdc1c280e90b16159c059958501fa4e82041c413194a32b43ec8c9680db018402980030056008c00786511cce01b404784590106028c01880eb01625f9435385fb0da21b743cd80ab06fa053409881912e8a0392058d49d07760ee44a240a39cce09741fb877f290e0074074858b2a02511cac28190810711640478651001e399c02980030056008c491929703e254e4168949d0d4e2c0c019406d8ca2) (ReplayFast.packedGroup 6 0x4dfc8164055a18e01548cc8009289e416a031d44f2059018600490ac80bb235c02e88ce80ab4374863808300c6018402a80c7289e52cc044807b081a011482f9015010a567410d857f0b3a4274bd78d610c760f0c39582f31a5501ee045857f00f5022ea51919c811308e4129951d213902169c9905c810701848638015237a513c81d406380c2018c0634073849e16cc1e54063a18e0184039806280ff09dc324407b849e557c67e88d111ae233c2d992d125da24748168e872e0e1c4a039c40d0b1215fc6b04063802a46c48de85032075018602a90c7001201848cd80bf00c6567484e83c31e5a00548bd857f01f24d0c46b88d925da4434b7a4063817e3cb4740913480c3002402a90c72336463c030913500c655a46d5909d04b6463c2bc806f8b12090465a4063809200548bd80bf1e5a01ac229918f0af202342f68589081603e420d8acf04822cec0ff8035196a04140e3863480c302fc7408f2c80ab431c02a80c480bb1a5c976891d2e0d015600480c9002a45ec7d794b300c500fe01f857f0499014e12a863f04ee11349a6889b245a25044ac8e552b421a3c0f5956500aa0e9c9c0401f9086233200cc019218e1f1400f80530b060182029c0190f8a000c2c590df0b061f141e48d390cda09d4672401f8032000c00f91d91f9200c61e4802b84ea08fc10e9346803f1f142c1801f00471634037401f8032007c3ca80232652234441788b101123df2011c0190006018c7d7401f80323df400c90ad00825d2c06c40198f8a0064029801f00460f4c0154029828e137ca868029018e1e840b480bb062500ae3e283e92132000c01590cd0f4a0172015c7c500065d7486687a51a91008e3e28084803f014c00c87c50006008c3d2801f005642641e983e9006201763e28d490f824e3c3dd805c80631f14001975d1a9100ae14e9746803f0064015802300f6007c3e283e90f4a000c018401f88921e9412e801f00e63e5203dc0230f4a1f14001975d00f60f4c1f48d4880f73de400fc3db003d014e00c87c50b16000c01187a50ade014a015d0a900331f140018083005615ac3e2801900c316346fd806e803301841e4802b0ad61f14001858b00de34e413080bf179232d403d8da118ba19b400c407ba89a30640ae907e80c30f24015856b0f8a000c030858b00f60f4c063804529f6235c976807f181e05ccacd82392c4209cc7fa407f82c63fd2030c00300de34e40638bc9090a5ecc60c815d02c6401a027c8d7119e2474462804e805710f403f806129f6235c48e802b0f4a00b2044c0412a32531c11c812d0d065a2c1f8402ba9f6234441783c90ad61f1400194410b1a1f14015806f1a721e8c3ca9747029e3e3c188815d07aa0eb460c40618006031400a90b300c208b4a7d407f8f8a000c2c594fb00fe23443d2882f011251047c1408982263ed2042c58d1bf5020e3d2858d00ff15ac3e2805280f7052c130950d018d018621e856b00c23ea203bc0031f0501be1e983e91a710186230845300d61e9421e856b119e018479f88c504da17649298533081501b600190b280c755a40db919c80bb4a54168806f284619ea018c275006257446a4900900d9007e22487a50f8a000c13a823f00c6007c02e84d304ba43ba039c275003d01b613a80f319dd018e224818480c3114c035856b08921e9446b88cf1e7e247446285d900c6102c210812e80bb5d7465f40538056362c1de92950e963622018ccef2d9e336a00fc64b003e487a015cd8b2d9e34e2011c0032199007eabc8690803333941448c60802300e40208f28801f05fc62680910599000e02980030032003c2e486b30056008c00894f3053600c422c86511afa018400f90a6802301b400c80230006014c01586b30ca211646be8061001e023c2e194f300ba0f4c1f4858f00220c1c0a9890d00e62e9c2bf91ae80e719440a9890d03221bf41ec405d80320174007406d8032008c001805300561acc32884591afa003c2e185c900da23ec039829b00ee1e0c3bb87ff0ff21b9c9ad81a706e901de00c800f0006014c015802329e61724039829b0d66194422c806d11f635f4030890f29e20f341778f8710ea0c44a9c858906e22ca46e380bd019205d417b816680db0064011800300a600ac359865108b235f4030800f0b86172400880730f061ddc14d86e700da017c10d858900ee26bc6e38c71017a0214a02811906e901de00c80230006014c01586b30ca211646be8061001e01b410d80730b92162402380110f06170c3bb86e705360e8c3da806929e60c0ca2288110e5e187ca7581f904d25d6c0708a6102ae2c342a9954d169215fc8d340738032008c001805300561acc32884591afa018400794f30ace01740ab85470591004600780190ca21acc008406d8032003ca7980c880cf5a249fa406185460ff202ec5c9014901462278228809f1124204403380324eb2017c6450491009e2b880b68047003c00c94f30189008616291a7089640da00fc0a31eed006600780190d6a009c01780530006103c00c802b0046007c1d0878b0f121ad43ad800f0ca219e458381f502523e1c01091a922fa46cc8dd848300a1009e00c8053000600ac011801f0fce1e2c35a800f0ca211643da8b090d4e165c01380472f920f32013c0030032014c0158023003e1f9c32886b508b22c241d0841300c2)))) (q (q (ReplayFast.packedGroup 6 0x1c5c38c86928257180420c4109889e0422094c455093617b47c64123acda532a090c3db292e192ca3a411faea23d7a08cc12d004d04561ed845d11a24cbc266943d28b5044e7f897511fc5043e21f95f6821b04b40a583e9033104269308404820b0c6ca1f410382b64c0a068cd7101a22c8a07ec6812c9a075c9dd40fb80063bea007c32b0eaa003a07ac43d0abe585a079c55f154a5972077d79918ed03b66d98277122a216443740078f8a1adc0034011887a0042075c27520c503962d996fe81bf15948ce40978bb22282029c25500a6025a06acf57159e4b3a069c44f2aed014e41a8053105902de289908e81530054a278f6280df00547f440558ae225aa012c405004a02a2011c0151f85007e00a90c080231104b934007803e42c400f801100aa02dc00380c70046034cace806f1e6a3a0489d406fab3a0ccc00a843d09da03542b694fb11a2235c46792d1245e2474462806f0c8a090411a930728a61bc406e95332cea1c5c39e83e107be57ea06ece8121d501beace8f011e4e01bcb54845300d6124420585d90bda228479940d58f1a567400a843d011a137c2f780df2c1e156c23088d1245e035406c8453059a18f4120801501b210f42ad846111a6232446b891d08fa4a8c2ce841b03fe081495480f909861c9431a85d90bda228489c40d99d0244ba06acf271e2201bc90f845305da3ccc72584fc81a7008c05b801f00aa031c77680150ada53ec46b88d925da44348539095019b0f0c437826d24a605644244053a5da247441c8052816f001c05f80cc800f008c02a801f002202dc2b280071eea10f423088d1105e095494f8098800f15947ba8109087a1184468922f25a220bc19984ed04aa5f440028007260e4994159802f299e1bc43b78271255e574a067d6891ce903360118055003e030e2b2896a816f008c02a801f087a159423088d1105e3dd412c9094816b0684afd4023a152007e01180091fe6015400f8565087a1184467883901ed026e2b680b480470ab4aa8801f0012004402a80b7018615b4a7d88d125a2026c80e959d0045026e00a90431d5a501c04d40c3816e007caa88011008a015421e800907b6030cace94fb002a235c46792ed019a3fa405694b3019e1914b398ffb24ce401a067d59d028e033c08082d1198a1cbc18796a1271e23e440540cda9f6234496894031fe1030e05b849d003d02de02a80b1003d0276a018f6881374194a59906a803f432c156801100aa00247f5801f0136567404e40ad84365eba04ed09902c60f0c9b5409b813600240d7809d001205cc06683d7016d0276225809d09a602b204ec8c32209026e00f804508960024061809b198a4b2c06997af03fe056404e827328ad034e85b931d2111026e061800901360336a59828302c609cc5fb40a38c7e1daa04dc01f028e1e84567809d02c6304c05185b3013642da061c009003e0f5cb7e80b7198a4b2c0ac814717aa2cfc0c4936a816f5bf40b18c1a803f00240664011802242c400890d5001200447f98055275e007a05ac0dd08c9007e8658011803e004485540b3a6fe409a008c055098e00442af843d08c6035446840ab9d0244e2037c22307ae01ba042c0bf296640ca037cf1101863cba00fc0110012007c0b2404da89e40e2010c45109f9007e0558011a1524314004801100aa007c0598ee0803f01541ed844b098e191412082732632002c4b44011a152431401080090022015400f804d2132158c12d806e809b02dc7f5401f803e4044042904929664134224804c810b16cc021820710c5007e263844b016a52cc04283db2292007c9bb40b587ae5bf42c4855d1b05022e2068baf2aee50241bd4021a18a002402a84c70116008481b8163015b4c6c139883b015d022e02a8009117e3faa042c5b307b650c2026c4c707b640442d9943080230214008804d01130054853404d810a01540088009009a0f6c00a8fbb0abe0392042c01100aa022400480d304aa0224004801100aa546441688bb010a179c044c01100aa460c7d5917704aa02d4ad2401181160224004801100aa02b47b380b18aca4dfa056c089002202ae32f805481170224008804d00a90226008805501123eb423188d10abe10f426380d48113004402a90ab087a157c26384632fa223440039420809b10f402097d48023004402a804d081a52cc04480091ef20954a8c8835105a247441c90cd1fd61124006c0d9001902267d591832316095426380c52b4a158c4e2953d105a176424880b0809b0154854800907b6022c7e58f651f8e169c22596f2802301540758011009a3b5a008c08900222bf441888b301564b9c05640899f56022481440eb801242a2074c015217d039600a864526fe597481c40e1887a15b498340d99282149c72a40d7802a3dda06ad4210b122a92068c4b71ab502ce86280b31fd501367b2804d01a102ae822844b0155034e7b28fb900b203467e389691ec902ae0558fc6819b022c7bc40c38b52544a05bc16311c102d641686452bd902ce02689688163112446288c70a5e4bd476040ad81123b82055c5bf20890296405858c8147124c89e409d8472094ca8e9098813701640b193db107620fc96888f110fa582a045cfeb0113112c2df4085a34a4a0c8224083a89e3fba02ac05521b901860ad96c080ab431c02a80610afe01ecb63846480f7) (q (ReplayFast.packedGroup 6 0x8400f90ae806b094c84b40218192031c08a80390cba00ec028800700d6008401a80492b3a00e412083d30b1a00e432e857f01f20fa458c8c9923c202845cd828080931634248801f268615fc20d80f9119e234c10288c5119244d4260843d08fa5aa4a4280dc806b00ec028806b00422b3c248801f007219740038685011a046446888cf11b24b4491788c5221a038c0248035033601a400f803901f203348cb80ab2dc5033601c80f501570564929826d283501a68c78827233d014600f8015026601448bf80692b3a04aa034c01f01b1014600f803b2ad204cc02881ab2b3a01a4300801f002a04e401c4069803e00e48ce80df22c60504a7d403b819200ec06340518c020474055403b80760454300804b026a06acace80cd2d1201ac04684d9089e0b342f6816f0b8601a40d2802100a20bac24d91c50b960ae4396869924a602841aa8430819b15fc9a188d111ae2364968922f25da2474886801f00720054066812922c504d608a803b0c020474055806b00421244740808d09b2113c16680390afe4d0c07c88d111ae234c46c92d125da23248869453098204d43ad847d02965ca209ac01f00720334893411d803e005401c824100fa09d49a1841b2e0604749c9403b8076007c01c865d01e715fc4b540e39d0204d201dc115003e00e40359689009604cc2f6893d02de0084028803b00d2077417580e301e6457c2bf84650283235c46c92ed221a033209ecdab027e1e1a079c039048217b497288d125a219145899219263e167485286b72a21038e2e1849b04b65a8c15c862301e500ee0998135040a00ec01c824f022a01ac010849b127a05bc2f68685089e0b1c431826d24a60ad41aa854b0d621aa432c86310c5a0cc42bf8c63187a4c5462f8c670e8a1f3c0719602826b007c84241338c02007c00a8039026606ac09a843f027315fc232813791a2235c968922f123a048a09ac01f216504ce0558e81003e04cc89940ab803e02aa099c01f04ea00e4120843f002a4b949c996db2e0604764688201023a4b4437894528257007c00a915d078600e4a8f8275222104a621f8123a432514c378842f1142067c08ed6ef2ac5036600a80d882330464003856708c904668ca84632339045600f80888073007c01c8088821b08ec14394968103067411d8080807300e400f8eec81d709cc07540fbadb2119201cc039018d03ce37387b7025100e600f90b10072007c0364039809603ec01c8003009204347e0810d0c96007c13a843f279e04b40358453009202349a188d111ae233c46c922f123a231488688a10bb2102c2488acf006a066c118823d01e656740a3909d032643d2079c43f0afe1624079918f22be5aa46d090fc81e7172432593cf025a097c08c97cd0d7203cc84e410d887e045400f843f279e04b412f806b08a65a249a188d711b2247488688a10bb2102c24d9351023a15fc086411d8afe04648cb80f92609046685a80f917cd00e600f803921610456a4b88d7123a22842ec96548073000c00f81151f6a00e49a28afa822b10fc00f81b71ee903ee00f90b1003e421400f800300fa42ca065c5790ada414200fc01f055900f61208c7a806f10fc73c8001273d009e13b8e47002a10fc1ed94971cf25aacb8188d70002015c48e9627273e25042d785a12ac611ac9fc401f803e00547778003003e3bec0138037007a567400f820f1dd100f60638453006e009c046801f007a137c0a38029059a4f3c11c81bd0ab6119446b92ed04ea083c14b83c31e1d00f600f8275007a37c4775403d803e3b9a01bc01f1de6009c01e843f0ae251c4468932f003e532c24180372d6e270c773403d803e3bcc00f857108ca235c976811c804f009c00f80fa804f090c769801f8246032408c801f087e5f042ce803d273e11f429c812a803f04640658003003e009c1308015087e5f042ce81331b42045485c4133802a01f48434115802a15e483981330229009e00a803d000604ac8db802722dd04ae00a949711ae4bb493390968247046400a810f80064302065c0150232032c7dd8003021e3f0a08cc1190006048c09584231166234cb36845e8247048c08c8003025604d402493cf04be566c09b90a321be148483f4137800604dc23e94690afe119446c910d021904de01e966d273d04d609180032126428cb36845f11ae4bb41df412b8006048c0658f828247031c21f97c10b3a046401e939f08fa048c29c80c8824701ac229808f292e235c48e88d1245e10fcbe0803d273e1bdc08c865d07b6048c09a81ab0092097cacd812a821b03e40864135826e08f411d90828247032c09b823d1ee504660638003024604640358453011e00f432e83db087e525cbe0939f11a2235c37b922f123a043c09a8139035601246d0812b84ea192c45088950bb2131423589c508160b345a28435033608dc14f812b026104e603e908a826b10fc01e939f01965d3a08cc135000604e408c823d22e5046609c8135027a050401e8119279d0506001823d047644b209ec0cb000608f47d34139826a043c11e909a8247048c86b4027827e009a09ac135026f00f432e83db087e525cbe0939f11a2235c976891d245e487c37b864b026e11ac44a4137a45e09d4b1688a1052a181409841358246000c86b4123807a000c0914131825e191c44a86910d1e1d0c2c8938c825f) (ReplayFast.packedGroup 6 0x566c11c95448047001c0118497003e00440048007002a40fc2bf8ead0a5252cc10784b280470134220801f005e15fc23088d1119e48bc41c8023296600e400380f7006900e6003803922a900be0278007005e4352027c04d089e008c027808d09b20b3431e844f003e1034abb85d90882001ca7c88d7123a5354a5990e68047001c0088023073e4382027d5510021013600380e88073026c8ad4035a43e47ca017c011000e1262011c007212100860038f80802342c4003c0070022004e0499550802315fc991800700223f9c010801304aa02640968afd000a569412c808f003e017c00a80cf0112011c0258093216642ac94f9095268607dc26f864511a24b449179219006a00bca67859d01aa09b418d8067056e059a010c007002a007c04480212966004c026857f00f24b62010c007004212b484740218afe001c04090848027090c0034011800e00360538094800f007c0108039001a001ca27805500a20fcca59840d017e004414180230c8a090406594fb2546234496894530de2004c042905707b65372009c2410c8a2344917823525a2514c46b891d25da09d4009842f24ce1a3402784c709a2133c05a4023803e40b4b98905107b6032c571955f0046090413a900111a2427449292d104b605142004055a89e001c010801f001a00e402894b3017e3fd400f80bf2966004420683f309da06ac300863f1fde15b4a7d88d111ae4b4491792ed123a1a34120827524ce4c1c0099453024658b402785af0b421344afe4051a89e0224004806e800f001c010801f001a00e400a805100aa0024b9894fb11a24b4402e85b324310176b87901a80ab005400f808501510146010800d000e0144004805529f6234496894071fc50156010800d000e0144a6184f480a30144a7d88d1245e487c1f3801e80a3007c05f902c800f02c4003404d803e44bca599138804f137c06e40078042003401c801f000e0134013802100720034003804d002a01d489f404d8882029c00f91351d0e093c00a917b296610348ce92e304ee027438985d90eb655dc213804d231e116c02e9470809b052cb14807a800f008401c804d003e001c013d4b30882117c46888b12476398472e802722ad001e0108039009a42742208015227e3a8c039824f237e001c25791c108c24d4c072404da13a0e34035400daaa200e4010801f1f5e10f4a7d801511ae233c7d4891d296610347da800d1ec200ee04b89c48073008401c8009007601347f88021007202c401d404d8b4e038201dc009010500e60108f75003e02fc0618062804715e401c4021804601440108009003e013402a804500fe113c5d78491015602b4078857900764b92055d4a30a063f8a03fc50300dd013601180510042002400f804d00ca113ca59840d080e1764a2780ab20ad013600a804c80ab014401195510043007c03f8571004202fc00a801f1f5252cc2068fb5138a10fcb53955e8043007c2b880c500aa0194227840d080e17649bf8021010901fe00f8fad0afe00548bc8065089e52cc20680bf080e465481585d92abe58f403f405180a202cc00480cd289e3fc2066c22b25c902ce0118051001259eca27905280ab0054059405180a2007c05f8f7480a3008c02a90aa8077234c46484830981008e011803b019a002400f944f00de52cc1208ff1011a0c8c31e80512685033600f80bf01e502a605f902680d709cc035403b8046007c7ba8009015252cca27967b1ed100d615a814902d60414b4f4023804600d401d8009289e3fd2035c86f019a21e2028d353248100ee00f80bf289e40ca01ac01f007656740288009006a113c120944f00d61034abb85d9015709d4b81406ba92e4e4c46b85a725da4094075886e806b00ec0288009006a0054ace944f0426408201ac0152b3a00d2028c03b2b3a007c05f944f203e15fc23288d725da282c437403b803e023402584d9007654740a58239017e01ac0288065089e075c16680ab2aee10142ca849b0f02196c28c86cf021102ae00f840d0155014600f951d047202fc028406ba89e083c806403b80760024035844f05fa09dc72396190c7e007c022908f081a55dc2ec809d281608e4129959b21d101ae00a806b00a103760a3851680a300540289619201d014604e8719002a528c72980268077007c028803b089e02fc20695770bb20e347f3809d887e09dc03f891f123a216442188d7052e39540c3846080770054035915d002a39c400f80bf0afe409c23292e30075014600f80bf071a014480b939280a309dc21f949727265b6cb8188d70c0a4bb44379160804703740d5802307e6014430095510afe3ed4232843f026d01467c1843f0c7e0144004949711a2235c968891d0d1a027413b8e4701e9037606e80fb01be3ed4a518f9e81bf037c004961901c503eeaa8857f1f6a38ccbb28cfc81eb37ac01340518afe01447d84023804600547d48dd91bba00240138f6281c737346e480271ebd037e21f844f003e1034abb85d92af63e4206ec023002a3e4c7d48dd9001201cc7b140d99efe5d447b840cd907249147a4951681575bf49c9408184ae107c96c406b849e094c8944069817e007a028c46511ae247421f827511420904983860501f501261038080804310fcb4d955e803f007c0108eec801b20e4006403bae0a0172010cea9004100e6129813c8043))) (q (ReplayFast.packedGroup 6 0x9dc34280a7000e028c00f8043007a0172021c27700cd0106243803f0906028c076802304ee1a14053805d003a00f612d82830079008e005803f0082008a01dcda100b900ce0ad96b7281a3952016d5ff007d00163b4802d11c600149b0402d8ed2091ca0c88e68047012c019803b00a500460058011018d008607c801280230004022808d0d0a008c010959b047200b402e8dd300a2192c981824502b2058c02796a1009a10342278327002255dc2f5865a805b08e40a3833304ca00740ce930309ae058c01a973900710086010805d1ba6014402f81030059008611e83c3066609d4342828300c203bc96280650041008e13a802325620072011c44d0046093cabd966f0bb24c0c0238163081a034c02140018092005402a959d00ba09dc00093cf028e37c40174001ab3a017401f80010095019e437945110f10006129800080930074024805480cb056c01740018c7e4acc92080011b82242a003c00715dd018e003841c80c3001c9c2405f800e55aa02ec0072131015600390c880a3001c8a3404f800e46aa026c00723ad012e00390ca808f001c8bb4043800e461201fc007215100ee0038e248073001c8634037800e433201ac007219d00ce0038e20805f001c83a402d800e445a012c007216d008e0039130803f001c8a1401d800e422200ac0071fd5004e0038ef08023113c26c82cc801b001c862400b9ef2001e00395d50019001e0038003001642ca006c00b001a001c0018024801b001c00a800b8486007c00580bf003e002c21f80130afe118446b891d01ae103401d400b80160034062801f008a008a005c01f000e00440228dd300164d0c46b81c51fc9004e00e95d5002601b4003401d8026001c001801d004b007c05f8f82803b004c00380158006002c7fa4013887e06dc21f801d0026005400f80bf0afe525c468932f11ae247497688b1245e0f6cba78f7f273e0fac6e18dbf1ef600142cf85ab0c9609d40169267024205b4b5b823709924fa4a584015803e00540238013003a0044011c43f001615fc23088d725da23449978007020e3fb4b5b92671fc2270c7f24015803e009400e800b0225004e00e8023005e007c05f8015292e00cc46b891d25da233c02f808f008e001c1ed843f00963ddc32592671142114c0908f730bb2131412e89c508160b3404380130caa3df4b3a8f6f2c3a0dcc0c64033ad12377a017c01f0046011c0058007292e235c97680111ba6499c7f24023803e008c012c0bf01b20072011c01d0016001c001801f292e234446b922f25da008c0228dd3016e5d441ca40238016047c7b4401d8486002c7ba80691fcd004e003825d08a6023c00f8047009606e424d860f010e224a008c00b1eb900367f3800b801a00440038015001600dc9e7825f0046004400380032182007c10d80070b9200740238034801700dc01c80070006008c220845f00662344458800b0b3a0fac24190d68017007c0118007000600e401780650882117c46788d107b6004412f93cf011a011c053804b0016121408b8025010e077c00e85d105760e1420595f301fa18f424d88950026131c06d400b8046001c001802f0882117c467883911a248bc0a882732a8202bc005816321be379431e8231047a428a019c007002200dc12f801f2a3a00e4011844108be00bc46888cf245e22c441c80330b3a0fbc00095408067007c003800300460044023950f00665df4214863d2aee021c0ef819b214609cc6f74039800e008c0364037800e008c03b4035815a0c24a5381012c9a039c5d74023804600d4325827707b600440d58441000e1974a4b80371cf2234446b800b000248bc44a891d046e589c235829f0dee04c201ac441292e234446b88cf245e247441c8277006e39e472a812f001600040ad961b0b3e16ac3258121052600b411b846b29621d0c14f93e88047029c04a93431eea029c00380031416110400f88cf107202bc0ad8023090a41c2011c29321290086bd08bec802720e422080070006479c0b18273015d004601180110042110400380030afe004c96c804129224542011c023006a010c22080110042001c00194cb21ad00d60108034804700440108441014e001c001801f232a3ed489c92df28e2011488188d713864bb48b18a0b2b3d00460118021088215fc00992d90021008e01080a7005e00fc01a80c50882008401c857f08c2235c9768007003e01146e9839f0086029c001804d081a008a026d17501d6567a01fc441004200e405380070006007c7da9139233a01146e9816322c60f0c1258a0b2b5100e601084d9088200bc227803517060234166863d0afe1184468922f033a09cc11d8230806b001c0019092805f005408780068043029c04a810d005e00841a48036805f00840868441000e007c7c89133008a4b7ca3890eb11ae270c97683a48043029c04a80208047022c21480070afe589c2ce82030b1a1412010c10d292e235c976801f000e3dc40228dd3050a37d48414013807e4212008c041000e000c2bf96812cc6589cb2b823908fa1674096813b2e3e44b2003c0110026001c00880091fe6008c010802f2b3a1104003801121aa53e4b0988cf0002550a017c007214200bc220800700225bb486a857f2c2604fc975800110865502017c00721420f0c00f8047000e15fca7c88d711b24bb4886806120fa) (q (ReplayFast.packedGroup 5 0x3401b8fdf005d0006003800d066600a400080050cee1e2400c8034800b003419980290002051cb5782152cca0012000c0010bde137c0a3845702d60ad404f81270762003a002c0012d5e02fc01380ff001a0ccc0148147279e137c0be978d0bde000ca54858d0022114c002801f0caa194c337848b0e02004cb4f87c303760ef400a81472d3e0564013855b001a002c07c819710ae4dd200ac0230015004e5948b4f03750046199841105ea4cfc19583b1076638b405e80210852080c031400d800e003400084dd06ea017405f959d00390036000808d000e017413095252b3a052c3ca801b002e0034008802b2ed20052006c42708525934006805a8023001c02e82612a4a005c00d8001017e1e540a5959d0006004c00296af2e8e51f43d0865301fe4e3c05c8e4b002219ac38585d3004a5e240688501082100860108af0804b1e540a5959d04c20e4c18580a4802303fc02e87950d0600941c9830b03021634be68063083230b4622828b00210096403858c802701743ca80131666005600a8391071e1c3c8e34015ab960cc41d980bc802701743ca805a801b0b3405d81248013004c01f800d001211f428a400d805a004a005c013047a00fc012800908fa0034005400980020054004402b89b2596a004c037001200d4018802c801300040048007007200b4b0e805d078600ac01b4039800e00cca34802d007e00dc11f9519105a0f6c017864b1bd200e2019c009000100b60058025817e000200ac003001100060008014801f270c00740078002001a006c13b045d001e00a800d000e0026004803e803b00dc00e807d0025001e0168025000e121c2ba80ff00422cac019858f0d722cb2019c4191639009605f800a8047081400e401199462bdc25b8cac800b024426f82cc800300440018001000a00da00fc47308e21dc4b8c8312800b00fc1cc801f0046003402580070aea042c01785f1004a09ccb37800500760072012c02529660152011c04b0be20154a598025088e0164461803903d200d41e482410235007e05380c1003e52cc012800b1486012a00fc01f1efe17c47c0401f809624a402a4011806e000634280a7050600cc04982770046007c0068001002217249e7825f2b3a1b14096805d07d20f4c11e80ee8067002c088803e8047008c01f8575090600cc0174023970609dc01f84ed090e120c00f8685014e031c242805d027e0a0c5bf823d014231ea00fc04b007e029c0118093003e000400886012b3a017431f8277089a0f0c129844510de56a443d887902c605849688839118e199cb8288db245a2c6c4a085a100ae573499b85e4803f008c020803f090e) (ReplayFast.packedGroup 0 0xcc00080c900e20022000c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38037 : (runProg 6 (evenMask 217) (s38037,get4 s38037 0) p38037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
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
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h24 h36 h38 h44 h56 h72 h74 h80 h85 h98 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3307,Z7063,(R u1 Z3 1)⟩,⟨(R u24 Z995 24),Z4352,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1811,Z5247,Z1811,Z1811⟩,⟨Z2647,Z6126,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z180 72),Z3550,(R (R Z7187 u10 10) u74 74),(R u72 Z180 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4592,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2122,Z5431,Z2122,Z2122⟩,⟨(R Z2804 u102 102),(R Z6546 u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z3787,(R Z7358 u98 98),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1404 27),Z4965,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R Z5604 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2975 121),(R Z6769 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4120,(R Z7740 u98 98),(R u16 Z781 16)⟩,⟨Z1543,Z5108,Z1543,Z1543⟩,⟨(R u44 (R u16 Z2454 16) 44),Z5820,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3194,(R (R Z6914 u10 10) u74 74),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3351,Z7119,(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),Z4420,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1885 37),Z5315,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2684,(R (R (R Z6201 u10 10) u74 74) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u72 Z287 72),Z3596,(R (R Z7245 u10 10) u74 74),(R u72 Z287 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4656,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2214,Z5463,Z2214,Z2214⟩,⟨Z2841,Z6580,Z2841,Z2841⟩⟩,⟨⟨Z657,Z3830,Z7390,Z657⟩,⟨(R u21 Z1467 21),(R Z5014 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2389,Z5691,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6834,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4178,(R Z7766 u98 98),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1566 27),(R Z5138 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2547,Z5974,Z2547,Z2547⟩,⟨Z3210,(R Z6982 u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,Z7143,(R u1 Z42 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4486,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u37 Z1962 37),Z5358,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2706 37),(R Z6262 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3649,(R (R Z7263 u10 10) u74 74),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1356 u74 74),Z4700,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5506,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6654,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z691,Z3874,Z7538,Z691⟩,⟨Z1507,(R Z5051 u56 56),Z1507,Z1507⟩,⟨Z2420,(R Z5739 u56 56),Z2420,Z2420⟩,⟨(R u57 Z3112 57),Z6855,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z911,Z4248,Z7790,Z911⟩,⟨(R u24 Z1617 24),Z5163,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2568,(R (R Z6034 u10 10) u74 74),Z2568,Z2568⟩,⟨Z3262,Z7006,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,Z7167,(R u65 Z116 65)⟩,⟨Z1141,Z4542,Z1141,Z1141⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5399 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2760,Z6383,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z541 91),Z3743,(R (R Z7287 u10 10) u74 74),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z4914,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R Z5550 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2942 121),(R Z6740 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4060,(R Z7693 u98 98),(R u16 Z732 16)⟩,⟨Z1526,Z5085,Z1526,Z1526⟩,⟨Z2438,(R (R Z5770 u36 36) u56 56),Z2438,Z2438⟩,⟨Z3172,(R Z6891 u98 98),Z3172,Z3172⟩⟩,⟨⟨Z933,(R Z4300 u56 56),(R Z7816 u104 104),Z933⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5190,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2613,(R Z6070 u104 104),Z2613,Z2613⟩,⟨Z3291,(R (R Z7037 u10 10) u74 74),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3311,Z7067,(R u1 Z9 1)⟩,⟨Z1005,Z4368,Z1005,Z1005⟩,⟨Z1815,Z5253,Z1815,Z1815⟩,⟨Z2662,Z6134,Z2662,Z2662⟩⟩,⟨⟨Z187,Z3566,(R (R (R Z7207 u10 10) u74 74) u104 104),Z187⟩,⟨(R u24 Z1202 24),(R Z4608 u56 56),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5440,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2823,(R Z6550 u98 98),Z2823,Z2823⟩⟩,⟨⟨Z618,Z3799,Z7365,Z618⟩,⟨(R u91 Z1423 91),Z4983,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,(R Z5616 u36 36),Z2365,Z2365⟩,⟨(R u121 Z2979 121),Z6774,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4136,(R (R Z7745 u98 98) u104 104),(R u16 Z789 16)⟩,⟨Z1547,Z5115,Z1547,Z1547⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z5848 u56 56),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3198,(R Z6922 u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R (R Z7129 u98 98) u104 104),(R u65 Z28 65)⟩,⟨(R u21 Z1044 21),Z4436,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1896 101),(R Z5323 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2688,(R (R Z6210 u10 10) u74 74),Z2688,Z2688⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3603,(R (R (R (R Z7249 u10 10) u74 74) u98 98) u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4662,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),(R Z5468 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2854,Z6586,Z2854,Z2854⟩⟩,⟨⟨Z669,Z3839,Z7513,Z669⟩,⟨(R Z1494 u85 85),Z5021,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2401,(R Z5710 u36 36),Z2401,Z2401⟩,⟨Z3074,(R (R Z6840 u98 98) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z878 u85 85),Z4192,(R Z7772 u104 104),(R Z878 u85 85)⟩,⟨(R u91 Z1580 91),Z5143,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2554,(R Z5991 u98 98),Z2554,Z2554⟩,⟨Z3233,(R Z6992 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3441,(R Z7148 u104 104),(R u65 Z67 65)⟩,⟨(R u21 Z1105 21),Z4502,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1972 37),(R Z5369 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2714 37),Z6288,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3666,(R (R (R Z7268 u10 10) u74 74) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1368 27),(R Z4712 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2281 37),Z5510,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2925 57),Z6682,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z707,Z3879,(R Z7544 u104 104),Z707⟩,⟨Z1511,Z5065,Z1511,Z1511⟩,⟨Z2426,(R Z5749 u56 56),Z2426,Z2426⟩,⟨(R u121 Z3136 121),(R Z6862 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z918,Z4260,Z7796,Z918⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5173,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2580,Z6045,Z2580,Z2580⟩,⟨Z3267,(R Z7011 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,Z7171,(R u65 Z126 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4550,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),(R Z5404 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6493 u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3749,Z7309,(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z4925,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),Z5570,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2946,(R (R Z6750 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z764,Z4074,Z7700,Z764⟩,⟨Z1531,Z5090,Z1531,Z1531⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z5775 u36 36) u56 56),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3178,Z6897,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z941 27),Z4316,Z7836,(R u27 Z941 27)⟩,⟨Z1732,Z5196,Z1732,Z1732⟩,⟨Z2621,Z6084,Z2621,Z2621⟩,⟨Z3295,(R (R Z7044 u10 10) u74 74),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3315,(R Z7087 u104 104),(R u1 Z16 1)⟩,⟨Z1018,Z4392,Z1018,Z1018⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5276 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6158,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3574,(R (R Z7212 u10 10) u74 74),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4624,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2170,Z5447,Z2170,Z2170⟩,⟨(R Z2830 u56 56),(R Z6558 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z630,Z3814,(R Z7371 u104 104),Z630⟩,⟨(R u91 Z1427 91),Z4997,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z5661,Z2374,Z2374⟩,⟨Z2998,(R Z6796 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4152 u36 36),(R Z7755 u98 98),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1551,(R Z5123 u56 56),Z1551,Z1551⟩,⟨(R u57 Z2490 57),Z5852,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3202,(R Z6949 u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z7134 u98 98),(R u65 Z32 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4452,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z5340,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2692,(R (R Z6227 u10 10) u74 74),Z2692,Z2692⟩⟩,⟨⟨(R Z326 u5 5),Z3633,(R (R (R Z7254 u10 10) u74 74) u98 98),(R Z326 u5 5)⟩,⟨Z1329,Z4670,Z1329,Z1329⟩,⟨(R u44 Z2227 44),Z5488,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2858,Z6598,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z674 16),Z3859,(R (R Z7523 u98 98) u104 104),(R u16 Z674 16)⟩,⟨(R Z1499 u85 85),Z5029,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,(R Z5716 u36 36),Z2406,Z2406⟩,⟨(R Z3099 u108 108),(R Z6845 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z894,Z4212,Z7782,Z894⟩,⟨(R u91 Z1590 91),(R Z5148 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2559,(R Z6000 u104 104),Z2559,Z2559⟩,⟨Z3240,(R Z6997 u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z7158,(R u1 Z91 1)⟩,⟨(R u24 Z1109 24),Z4520,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1996 101),(R Z5375 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2729 101),(R Z6364 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3690,(R (R Z7278 u10 10) u74 74),(R u65 Z447 65)⟩,⟨(R u91 Z1379 91),Z4724,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z5527,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2932 121),Z6710,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z3883,Z7555,(R (R Z720 u74 74) u80 80)⟩,⟨Z1515,Z5073,Z1515,Z1515⟩,⟨Z2430,(R Z5754 u36 36),Z2430,Z2430⟩,⟨(R u121 Z3143 121),Z6872,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z924,(R Z4276 u36 36),(R Z7806 u104 104),Z924⟩,⟨(R Z1655 u80 80),Z5177,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2590 u98 98),(R Z6061 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3274,(R Z7015 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z141,Z3521,(R (R (R Z7178 u10 10) u74 74) u98 98),Z141⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4564 u36 36),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u121 Z2096 121),Z5415,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2788,(R Z6533 u98 98),Z2788,Z2788⟩⟩,⟨⟨Z565,Z3754,Z7314,Z565⟩,⟨(R u27 Z1396 27),(R Z4942 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2339,Z5587,Z2339,Z2339⟩,⟨(R u57 Z2951 57),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4088,Z7719,(R Z771 u80 80)⟩,⟨Z1535,Z5096,Z1535,Z1535⟩,⟨(R u44 Z2446 44),(R (R Z5783 u36 36) u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3182,(R (R Z6903 u10 10) u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u91 Z967 91),Z4328,Z7844,(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z5211,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2630,Z6093,Z2630,Z2630⟩,⟨Z3299,(R (R Z7049 u10 10) u74 74),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,Z7092,(R u65 Z20 65)⟩,⟨Z1030,(R Z4406 u56 56),Z1030,Z1030⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5294 u56 56),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2678,(R (R (R Z6193 u10 10) u74 74) u98 98),Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3586,(R (R (R Z7240 u10 10) u74 74) u104 104),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4640,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2188,Z5457,Z2188,Z2188⟩,⟨Z2836,(R Z6566 u98 98),Z2836,Z2836⟩⟩,⟨⟨(R Z642 u5 5),Z3820,(R Z7375 u104 104),(R Z642 u5 5)⟩,⟨Z1446,Z5005,Z1446,Z1446⟩,⟨(R Z2380 u102 102),Z5680,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6805,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4164,(R Z7759 u98 98),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1559 27),Z5131,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2532 121),Z5878,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3206,Z6954,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z7139,(R u1 Z36 1)⟩,⟨Z1095,Z4468,Z1095,Z1095⟩,⟨Z1958,Z5352,Z1958,Z1958⟩,⟨Z2697,Z6250,Z2697,Z2697⟩⟩,⟨⟨(R u72 Z334 72),Z3641,(R (R Z7259 u10 10) u74 74),(R u72 Z334 72)⟩,⟨Z1348,Z4684,Z1348,Z1348⟩,⟨(R u44 Z2235 44),Z5492,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2896,(R Z6612 u104 104),Z2896,Z2896⟩⟩,⟨⟨Z681,Z3864,(R Z7529 u98 98),Z681⟩,⟨Z1503,Z5037,Z1503,Z1503⟩,⟨Z2414,(R Z5734 u56 56),Z2414,Z2414⟩,⟨(R Z3103 u108 108),Z6851,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z905,Z4232,Z7786,Z905⟩,⟨(R u91 Z1597 91),(R Z5154 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2563,Z6016,Z2563,Z2563⟩,⟨Z3257,(R Z7001 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3473,Z7162,(R u1 Z101 1)⟩,⟨Z1115,Z4532,Z1115,Z1115⟩,⟨(R u101 Z2000 101),(R Z5381 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2740 101),(R Z6372 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3696,(R (R Z7282 u10 10) u74 74),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z4904,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),Z5536,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2937 121),Z6730,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z724,Z3891,Z7560,Z724⟩,⟨Z1519,Z5081,Z1519,Z1519⟩,⟨Z2434,(R Z5761 u36 36),Z2434,Z2434⟩,⟨Z3155,Z6877,Z3155,Z3155⟩⟩,⟨⟨Z929,Z4287,(R Z7810 u104 104),Z929⟩,⟨Z1659,Z5181,Z1659,Z1659⟩,⟨Z2594,Z6065,Z2594,Z2594⟩,⟨Z3283,Z7029,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3545,(R (R Z7183 u10 10) u74 74),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1164 21),(R (R Z4576 u36 36) u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2109 121),(R Z5421 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2797,(R (R Z6538 u98 98) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3780,(R Z7353 u98 98),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u27 Z1400 27),Z4957,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,Z5595,Z2348,Z2348⟩,⟨(R u57 Z2955 57),(R (R Z6761 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4104,(R Z7735 u98 98),(R Z775 u80 80)⟩,⟨Z1539,Z5101,Z1539,Z1539⟩,⟨(R u16 Z2450 16),Z5789,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3187,(R (R (R Z6909 u10 10) u74 74) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u91 Z980 91),Z4340,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1787 u36 36),Z5235,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2642,Z6100,Z2642,Z2642⟩,⟨Z3303,Z7054,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3308,Z7064,(R u1 Z5 1)⟩,⟨(R u24 Z1000 24),(R Z4356 u56 56),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1812,(R Z5248 u36 36),Z1812,Z1812⟩,⟨Z2649,(R Z6129 u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u72 Z184 72),Z3551,(R (R Z7204 u10 10) u74 74),(R u72 Z184 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4596,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2128 44),Z5432,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2805 u102 102),(R Z6547 u98 98),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3789,(R Z7360 u98 98),(R (R Z615 u74 74) u108 108)⟩,⟨Z1420,Z4967,Z1420,Z1420⟩,⟨(R Z2355 u38 38),Z5606,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2976 121),Z6770,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4124,(R (R Z7742 u98 98) u104 104),(R u16 Z783 16)⟩,⟨Z1544,(R Z5111 u56 56),Z1544,Z1544⟩,⟨(R u16 Z2455 16),(R Z5839 u56 56),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3195,(R (R Z6915 u10 10) u74 74),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3352,Z7122,(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),Z4424,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5316,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2685,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2685,Z2685⟩⟩,⟨⟨Z290,Z3598,(R (R Z7246 u10 10) u74 74),Z290⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4658 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2217 u108 108),(R Z5465 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2842,Z6581,Z2842,Z2842⟩⟩,⟨⟨Z665,Z3833,Z7393,Z665⟩,⟨Z1470,(R (R Z5017 u36 36) u56 56),Z1470,Z1470⟩,⟨Z2392,Z5699,Z2392,Z2392⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6835,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4180,(R Z7767 u98 98),(R u65 Z859 65)⟩,⟨(R u27 Z1570 27),Z5139,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2548,Z5986,Z2548,Z2548⟩,⟨Z3211,Z6983,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,Z7144,(R u1 Z45 1)⟩,⟨(R u21 Z1100 21),Z4488,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1969 37),(R Z5359 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2708 37),(R Z6263 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3651,(R (R Z7264 u10 10) u74 74),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1357 u74 74),Z4704,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5507,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2915 57),Z6662,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z696 u10 10),Z3875,(R Z7540 u104 104),(R Z696 u10 10)⟩,⟨Z1508,Z5058,Z1508,Z1508⟩,⟨Z2421,Z5745,Z2421,Z2421⟩,⟨(R u57 Z3117 57),(R Z6857 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z913,Z4252,Z7793,Z913⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5165,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2571,(R (R Z6035 u10 10) u74 74),Z2571,Z2571⟩,⟨Z3263,Z7007,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,Z7168,(R u65 Z117 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4544,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5400,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2771,Z6390,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z544 91),Z3745,(R (R Z7288 u10 10) u74 74),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),(R Z4917 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R Z5555 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2943 121),Z6742,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4064,(R Z7695 u98 98),(R u16 Z733 16)⟩,⟨Z1527,Z5086,Z1527,Z1527⟩,⟨(R u16 Z2439 16),(R Z5771 u36 36),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3173,Z6892,Z3173,Z3173⟩⟩,⟨⟨Z934,Z4304,(R Z7817 u104 104),Z934⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5191,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,(R Z6072 u104 104),Z2616,Z2616⟩,⟨Z3292,(R (R Z7039 u10 10) u74 74),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3312,Z7084,(R u1 Z10 1)⟩,⟨(R u24 Z1006 24),Z4376,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1817,Z5255,Z1817,Z1817⟩,⟨(R (R Z2668 u36 36) u56 56),Z6136,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z191,Z3568,(R (R Z7209 u10 10) u74 74),Z191⟩,⟨(R u24 Z1203 24),Z4612,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5441,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2824,(R Z6552 u98 98),Z2824,Z2824⟩⟩,⟨⟨Z621,Z3810,Z7366,Z621⟩,⟨(R u91 Z1424 91),(R Z4992 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z5636,Z2367,Z2367⟩,⟨(R u121 Z2980 121),Z6775,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4140,(R (R Z7746 u98 98) u104 104),(R u16 Z790 16)⟩,⟨Z1548,Z5116,Z1548,Z1548⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5849 u56 56),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3199,(R Z6924 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R Z7131 u98 98),(R u65 Z29 65)⟩,⟨(R u21 Z1046 21),Z4440,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1897 101),Z5328,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2689,(R (R Z6222 u10 10) u74 74),Z2689,Z2689⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3613,(R (R (R Z7251 u10 10) u74 74) u98 98),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4664,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,(R (R Z5469 u36 36) u56 56),Z2222,Z2222⟩,⟨Z2855,Z6588,Z2855,Z2855⟩⟩,⟨⟨Z670,Z3841,Z7516,Z670⟩,⟨(R Z1495 u85 85),Z5022,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2402,(R (R Z5713 u36 36) u56 56),Z2402,Z2402⟩,⟨Z3089,(R Z6842 u98 98),Z3089,Z3089⟩⟩,⟨⟨Z883,Z4196,(R Z7773 u104 104),Z883⟩,⟨(R u91 Z1584 91),(R Z5144 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2555,Z5994,Z2555,Z2555⟩,⟨Z3234,(R (R Z6993 u98 98) u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z88,Z3443,(R Z7149 u104 104),Z88⟩,⟨(R u24 Z1106 24),Z4504,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1973 37),Z5370,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6358,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3668,(R (R (R Z7269 u10 10) u74 74) u104 104),(R u1 Z417 1)⟩,⟨(R u27 Z1371 27),(R Z4716 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2284 37),(R Z5517 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2929 57),Z6698,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z717,Z3880,(R Z7545 u104 104),Z717⟩,⟨Z1512,Z5066,Z1512,Z1512⟩,⟨Z2427,Z5750,Z2427,Z2427⟩,⟨(R u121 Z3137 121),Z6869,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z920,Z4264,(R Z7803 u104 104),Z920⟩,⟨Z1645,(R Z5174 u56 56),Z1645,Z1645⟩,⟨Z2582,Z6046,Z2582,Z2582⟩,⟨Z3268,(R Z7012 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,Z7172,(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z4552,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u57 Z2070 57),(R Z5408 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2780,(R Z6494 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z557 91),Z3750,(R Z7310 u98 98),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z4937,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,Z5571,Z2325,Z2325⟩,⟨(R u57 Z2947 57),(R (R Z6753 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z765,Z4076,Z7701,Z765⟩,⟨Z1532,Z5091,Z1532,Z1532⟩,⟨Z2443,(R Z5778 u36 36),Z2443,Z2443⟩,⟨Z3179,Z6898,Z3179,Z3179⟩⟩,⟨⟨(R u27 Z945 27),Z4320,Z7837,(R u27 Z945 27)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5201,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2623,Z6085,Z2623,Z2623⟩,⟨Z3296,(R (R (R Z7045 u10 10) u74 74) u104 104),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3316,Z7089,(R u1 Z17 1)⟩,⟨Z1019,Z4396,Z1019,Z1019⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5288 u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2675,(R (R Z6177 u10 10) u74 74),Z2675,Z2675⟩⟩,⟨⟨Z247,Z3575,(R (R Z7213 u10 10) u74 74),Z247⟩,⟨(R (R u24 Z1223 24) u56 56),Z4628,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u44 Z2175 44),Z5451,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2831 u56 56),(R Z6560 u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z634,Z3816,(R Z7372 u104 104),Z634⟩,⟨(R u91 Z1428 91),(R Z4998 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2376 u102 102),Z5662,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z2999,(R Z6798 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4156,(R Z7756 u98 98),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1552,Z5125,Z1552,Z1552⟩,⟨(R u121 Z2516 121),(R Z5853 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3203,Z6950,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R Z7135 u98 98),(R u65 Z33 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4456 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z5341,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2693,(R (R Z6230 u10 10) u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u72 Z331 72),Z3635,(R (R (R Z7255 u10 10) u74 74) u98 98),(R u72 Z331 72)⟩,⟨(R Z1330 u10 10),Z4672,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2229 44),Z5489,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2886,Z6600,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z675 16),Z3860,(R Z7525 u98 98),(R u16 Z675 16)⟩,⟨Z1500,(R Z5032 u56 56),Z1500,Z1500⟩,⟨Z2407,Z5730,Z2407,Z2407⟩,⟨Z3100,(R Z6846 u98 98),Z3100,Z3100⟩⟩,⟨⟨Z896,(R Z4216 u36 36),Z7783,Z896⟩,⟨(R u91 Z1591 91),(R Z5150 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6005,Z2560,Z2560⟩,⟨Z3245,(R Z6998 u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3469,Z7159,(R u1 Z92 1)⟩,⟨(R u24 Z1110 24),Z4524,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1997 101),(R Z5376 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2732 101),Z6365,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3691,(R (R Z7279 u10 10) u74 74),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),Z4726,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),(R Z5528 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2933 121),(R (R Z6714 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z721 u80 80),Z3884,Z7556,(R Z721 u80 80)⟩,⟨Z1516,Z5076,Z1516,Z1516⟩,⟨Z2431,(R (R Z5757 u36 36) u56 56),Z2431,Z2431⟩,⟨(R u121 Z3144 121),Z6873,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z925,Z4280,(R Z7807 u104 104),Z925⟩,⟨(R (R Z1656 u80 80) u88 88),Z5178,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2591 u98 98),(R Z6062 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3276,Z7022,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3522,(R (R Z7179 u10 10) u74 74),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4568 u36 36),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u121 Z2100 121),Z5416,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2790,(R Z6534 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u16 Z570 16),Z3756,Z7315,(R u16 Z570 16)⟩,⟨(R u27 Z1397 27),Z4945,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R Z5588 u36 36),Z2341,Z2341⟩,⟨(R u57 Z2952 57),(R (R Z6758 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4092,Z7721,(R Z772 u80 80)⟩,⟨Z1536,(R Z5098 u56 56),Z1536,Z1536⟩,⟨(R u44 Z2447 44),(R (R Z5785 u36 36) u56 56),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3183,(R (R Z6906 u10 10) u74 74),Z3183,Z3183⟩⟩,⟨⟨(R u91 Z971 91),(R Z4330 u36 36),Z7846,(R u91 Z971 91)⟩,⟨Z1765,Z5215,Z1765,Z1765⟩,⟨Z2632,Z6095,Z2632,Z2632⟩,⟨Z3300,(R (R Z7050 u10 10) u74 74),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7093,(R u65 Z21 65)⟩,⟨Z1031,(R Z4408 u56 56),Z1031,Z1031⟩,⟨(R u37 Z1878 37),(R Z5299 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2679,(R (R (R Z6194 u10 10) u74 74) u98 98),Z2679,Z2679⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3587,(R (R Z7242 u10 10) u74 74),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4644,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2207,(R Z5460 u56 56),Z2207,Z2207⟩,⟨Z2837,(R Z6570 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R Z643 u5 5),Z3823,(R Z7376 u104 104),(R Z643 u5 5)⟩,⟨Z1447,Z5011,Z1447,Z1447⟩,⟨(R Z2381 u102 102),Z5684,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6829 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z830,Z4168,(R Z7760 u98 98),Z830⟩,⟨(R u27 Z1560 27),Z5133,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,(R (R Z5961 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3207,Z6955,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3384,Z7140,(R u1 Z38 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4472,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u37 Z1959 37),(R Z5353 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2699,(R Z6254 u98 98),Z2699,Z2699⟩⟩,⟨⟨(R u72 Z335 72),Z3642,(R (R Z7260 u10 10) u74 74),(R u72 Z335 72)⟩,⟨Z1351,Z4688,Z1351,Z1351⟩,⟨(R u44 Z2236 44),Z5493,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6614 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z685 16),Z3866,(R Z7530 u98 98),(R u16 Z685 16)⟩,⟨Z1504,(R Z5038 u56 56),Z1504,Z1504⟩,⟨Z2415,Z5735,Z2415,Z2415⟩,⟨Z3105,Z6852,Z3105,Z3105⟩⟩,⟨⟨Z906,Z4236,Z7787,Z906⟩,⟨(R u91 Z1598 91),(R Z5155 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2564,Z6022,Z2564,Z2564⟩,⟨Z3258,Z7003,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3475,Z7163,(R u1 Z103 1)⟩,⟨Z1138,Z4536,Z1138,Z1138⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5386 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2748 u85 85),Z6378,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z522 27),Z3726,(R (R Z7283 u10 10) u74 74),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z4906,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),(R Z5538 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2938 121),(R (R Z6731 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4050,Z7564,(R u16 Z726 16)⟩,⟨Z1520,Z5082,Z1520,Z1520⟩,⟨Z2435,(R (R Z5764 u36 36) u56 56),Z2435,Z2435⟩,⟨Z3158,Z6880,Z3158,Z3158⟩⟩,⟨⟨Z930,Z4288,(R Z7811 u104 104),Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5183 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,Z6066,Z2600,Z2600⟩,⟨(R Z3285 u56 56),Z7030,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3546,(R (R Z7184 u10 10) u74 74),(R u72 Z173 72)⟩,⟨Z1193,(R Z4580 u36 36),Z1193,Z1193⟩,⟨Z2112,Z5422,Z2112,Z2112⟩,⟨(R Z2800 u102 102),(R (R Z6539 u98 98) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z3783,(R (R Z7354 u98 98) u104 104),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u27 Z1401 27),Z4959,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),Z5596,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2956 57),(R (R Z6762 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z776,(R Z4108 u56 56),(R Z7736 u98 98),Z776⟩,⟨Z1540,Z5103,Z1540,Z1540⟩,⟨(R u16 Z2451 16),Z5793,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3188,(R (R Z6911 u10 10) u74 74),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z982 91),Z4342,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1788 u36 36),Z5236,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,(R (R Z6102 u10 10) u74 74),Z2644,Z2644⟩,⟨Z3304,Z7057,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3309,Z7065,(R u1 Z6 1)⟩,⟨(R u24 Z1001 24),Z4360,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1813,Z5251,Z1813,Z1813⟩,⟨Z2651,(R Z6130 u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z185 72),Z3563,(R (R (R Z7205 u10 10) u74 74) u98 98),(R u72 Z185 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4600,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5436,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2806,(R Z6548 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3792,(R Z7362 u104 104),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1421 91),(R Z4975 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2358,Z5607,Z2358,Z2358⟩,⟨(R u121 Z2977 121),(R Z6771 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4128,(R (R Z7743 u98 98) u104 104),(R u16 Z784 16)⟩,⟨Z1545,Z5112,Z1545,Z1545⟩,⟨Z2464,Z5840,Z2464,Z2464⟩,⟨Z3196,(R (R Z6916 u10 10) u74 74),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,Z7124,(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),Z4428,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1894 101),(R Z5317 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2686,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R Z298 u102 102),Z3599,(R (R Z7247 u10 10) u74 74),(R Z298 u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4659 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),(R Z5466 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2850,Z6583,Z2850,Z2850⟩⟩,⟨⟨Z666,Z3835,Z7394,Z666⟩,⟨Z1477,(R Z5018 u36 36),Z1477,Z1477⟩,⟨Z2394,Z5705,Z2394,Z2394⟩,⟨Z3052,Z6837,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z866 65),Z4184,(R Z7770 u104 104),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5140,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2551,(R Z5989 u98 98),Z2551,Z2551⟩,⟨Z3219,Z6986,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3403,(R Z7146 u104 104),(R u65 Z62 65)⟩,⟨(R u21 Z1102 21),Z4496,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1970 37),(R Z5363 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6264 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3661,(R (R (R Z7266 u10 10) u74 74) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R Z1358 u74 74),Z4708,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2276,Z5508,Z2276,Z2276⟩,⟨(R u57 Z2916 57),Z6666,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z705,Z3876,(R Z7541 u104 104),Z705⟩,⟨Z1509,Z5059,Z1509,Z1509⟩,⟨Z2424,(R Z5747 u56 56),Z2424,Z2424⟩,⟨(R u57 Z3118 57),(R Z6859 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z914,Z4255,Z7794,Z914⟩,⟨(R u24 Z1621 24),Z5171,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2574,(R (R Z6036 u10 10) u74 74),Z2574,Z2574⟩,⟨Z3264,Z7008,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,Z7169,(R u65 Z118 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4546,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5401,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6394,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3746,(R (R Z7289 u10 10) u74 74),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z4922,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R Z5568 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2944 121),Z6744,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z739,Z4068,(R Z7696 u98 98),Z739⟩,⟨Z1528,Z5088,Z1528,Z1528⟩,⟨(R u44 Z2440 44),(R Z5772 u36 36),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3174,(R Z6893 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z935,Z4308,Z7833,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5192,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2618,Z6078,Z2618,Z2618⟩,⟨Z3293,(R (R Z7042 u10 10) u74 74),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3313,(R Z7085 u98 98),(R u1 Z11 1)⟩,⟨(R u24 Z1008 24),Z4380,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1854,Z5261,Z1854,Z1854⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6138 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3570,(R (R Z7210 u10 10) u74 74),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1206 24),Z4616,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5443,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2827 u56 56),(R Z6554 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z624,Z3811,Z7367,Z624⟩,⟨(R u91 Z1425 91),Z4994,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z5656,Z2368,Z2368⟩,⟨(R u121 Z2981 121),Z6777,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4144,(R (R Z7747 u98 98) u104 104),(R u16 Z793 16)⟩,⟨Z1549,(R Z5117 u36 36),Z1549,Z1549⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z5850,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3200,Z6926,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,(R Z7132 u98 98),(R u65 Z30 65)⟩,⟨(R u21 Z1051 21),Z4444,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1898 101),(R Z5330 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2690,(R (R Z6224 u10 10) u74 74),Z2690,Z2690⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3620,(R (R (R Z7252 u10 10) u74 74) u98 98),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,Z4666,Z1307,Z1307⟩,⟨(R u44 Z2224 44),(R Z5470 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2856,Z6590,Z2856,Z2856⟩⟩,⟨⟨Z671,Z3854,Z7520,Z671⟩,⟨Z1496,(R Z5025 u56 56),Z1496,Z1496⟩,⟨Z2403,(R Z5714 u36 36),Z2403,Z2403⟩,⟨Z3093,(R Z6843 u98 98),Z3093,Z3093⟩⟩,⟨⟨Z887,Z4198,(R Z7774 u104 104),Z887⟩,⟨(R u91 Z1585 91),Z5145,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2557,Z5996,Z2557,Z2557⟩,⟨Z3237,(R Z6995 u98 98),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3445,(R Z7150 u104 104),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z4508,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1974 37),Z5372,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6361 u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z429 u10 10),Z3670,(R (R (R Z7270 u10 10) u74 74) u104 104),(R Z429 u10 10)⟩,⟨(R u27 Z1377 27),(R Z4720 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z5521,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2930 121),Z6700,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z3881,Z7552,(R (R Z718 u74 74) u80 80)⟩,⟨Z1513,Z5070,Z1513,Z1513⟩,⟨Z2428,Z5751,Z2428,Z2428⟩,⟨(R u121 Z3138 121),Z6870,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z921,Z4268,(R Z7804 u104 104),Z921⟩,⟨(R (R Z1653 u80 80) u88 88),Z5175,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2585,Z6047,Z2585,Z2585⟩,⟨Z3270,(R Z7013 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R (R Z7174 u10 10) u74 74),(R u65 Z129 65)⟩,⟨Z1148,(R Z4556 u36 36),Z1148,Z1148⟩,⟨(R u57 Z2076 57),(R Z5412 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2781,Z6498,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z558 91),Z3752,Z7311,(R u91 Z558 91)⟩,⟨Z1394,Z4939,Z1394,Z1394⟩,⟨Z2329,(R Z5582 u56 56),Z2329,Z2329⟩,⟨(R u57 Z2948 57),(R (R (R Z6754 u10 10) u74 74) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z768,Z4080,Z7702,Z768⟩,⟨Z1533,(R Z5092 u36 36),Z1533,Z1533⟩,⟨(R u16 Z2444 16),(R (R Z5779 u36 36) u56 56),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3180,Z6900,Z3180,Z3180⟩⟩,⟨⟨(R u27 Z954 27),Z4324,Z7839,(R u27 Z954 27)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5208,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2626,Z6088,Z2626,Z2626⟩,⟨Z3297,(R (R Z7047 u10 10) u74 74),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,Z7090,(R (R u1 Z18 1) u5 5)⟩,⟨Z1025,Z4400,Z1025,Z1025⟩,⟨(R (R Z1868 u98 98) u108 108),Z5292,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2676,(R (R Z6178 u10 10) u74 74),Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3577,(R (R (R Z7238 u10 10) u74 74) u98 98),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4632,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u44 Z2179 44),Z5452,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2833,(R Z6562 u98 98),Z2833,Z2833⟩⟩,⟨⟨(R Z639 u5 5),Z3817,(R Z7373 u104 104),(R Z639 u5 5)⟩,⟨(R u91 Z1429 91),Z4999,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2377 u102 102),(R Z5670 u36 36),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6800,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4158,(R Z7757 u98 98),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1554 27),Z5127,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),(R Z5857 u56 56),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3204,(R Z6951 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R Z7136 u98 98),(R u65 Z34 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4460,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R Z5342 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2695,(R (R Z6232 u10 10) u74 74),Z2695,Z2695⟩⟩,⟨⟨(R u72 Z332 72),Z3637,(R (R (R Z7256 u10 10) u74 74) u98 98),(R u72 Z332 72)⟩,⟨(R Z1331 u10 10),Z4676,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2230 44),(R Z5490 u56 56),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2887,(R Z6606 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z679,Z3861,(R Z7526 u98 98),Z679⟩,⟨Z1501,Z5033,Z1501,Z1501⟩,⟨Z2409,Z5732,Z2409,Z2409⟩,⟨(R Z3101 u108 108),(R Z6847 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z898,Z4224,Z7784,Z898⟩,⟨(R u91 Z1592 91),(R Z5151 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2561,Z6007,Z2561,Z2561⟩,⟨Z3246,(R Z6999 u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3470,Z7160,(R u1 Z99 1)⟩,⟨(R u24 Z1111 24),Z4526,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1998 101),(R (R Z5378 u36 36) u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2734 101),Z6366,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z455 u74 74),Z3692,(R (R Z7280 u10 10) u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1381 91),Z4728,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2294 37),Z5529,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2934 121),(R Z6721 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z722 u74 74),Z3888,Z7558,(R Z722 u74 74)⟩,⟨Z1517,Z5077,Z1517,Z1517⟩,⟨Z2432,(R Z5759 u36 36),Z2432,Z2432⟩,⟨(R u121 Z3149 121),Z6874,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z926,Z4284,(R Z7808 u104 104),Z926⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5179 u56 56),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2592 u98 98),(R Z6063 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3277,Z7025,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3524,(R (R (R Z7180 u10 10) u74 74) u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4572 u36 36),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u121 Z2102 121),Z5417,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2792,(R Z6536 u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3775,(R Z7343 u98 98),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u27 Z1398 27),Z4955,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,Z5591,Z2342,Z2342⟩,⟨(R u57 Z2953 57),(R (R Z6759 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4096,Z7728,(R Z773 u80 80)⟩,⟨Z1537,Z5099,Z1537,Z1537⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z5787 u36 36),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3184,(R (R (R Z6907 u10 10) u74 74) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u91 Z977 91),(R Z4332 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1782,Z5223,Z1782,Z1782⟩,⟨Z2639,Z6096,Z2639,Z2639⟩,⟨Z3301,(R (R Z7051 u10 10) u74 74),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z7094,(R u65 Z22 65)⟩,⟨Z1035,Z4412,Z1035,Z1035⟩,⟨(R u37 Z1879 37),Z5313,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2680,(R (R (R Z6195 u10 10) u74 74) u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u72 Z284 72),Z3589,(R (R Z7243 u10 10) u74 74),(R u72 Z284 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4648,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2209,Z5461,Z2209,Z2209⟩,⟨Z2839,(R Z6572 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R Z644 u5 5),Z3824,Z7384,(R Z644 u5 5)⟩,⟨(R u21 Z1455 21),(R Z5012 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2382,Z5688,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6830,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4172,(R Z7761 u98 98),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1564 27),(R Z5134 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,(R (R Z5963 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3208,Z6956,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,Z7141,(R u1 Z39 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R Z4476 u36 36),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1960 37),Z5356,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2700,Z6258,Z2700,Z2700⟩⟩,⟨⟨Z352,Z3645,(R (R Z7261 u10 10) u74 74),Z352⟩,⟨(R Z1354 u74 74),Z4692,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2239 44),Z5500,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6618 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z686 16),Z3868,(R Z7531 u104 104),(R u16 Z686 16)⟩,⟨Z1505,Z5039,Z1505,Z1505⟩,⟨Z2416,Z5736,Z2416,Z2416⟩,⟨(R u57 Z3106 57),Z6853,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z909,(R Z4240 u56 56),Z7788,Z909⟩,⟨Z1606,(R Z5156 u36 36),Z1606,Z1606⟩,⟨Z2565,Z6026,Z2565,Z2565⟩,⟨Z3259,Z7004,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,Z7165,(R u1 Z104 1)⟩,⟨Z1139,(R Z4538 u56 56),Z1139,Z1139⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5390,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2753,Z6381,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z531 27),Z3727,(R (R Z7284 u10 10) u74 74),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z4909,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),(R Z5544 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2939 121),Z6734,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4052,(R Z7688 u98 98),(R u16 Z728 16)⟩,⟨Z1521,Z5083,Z1521,Z1521⟩,⟨(R u44 Z2436 44),(R Z5765 u36 36),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3166,(R (R Z6884 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨Z931,Z4292,(R Z7812 u104 104),Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5184,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2604,Z6067,Z2604,Z2604⟩,⟨(R Z3288 u56 56),Z7031,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3547,(R (R Z7185 u10 10) u74 74),(R u72 Z174 72)⟩,⟨Z1194,(R Z4584 u36 36),Z1194,Z1194⟩,⟨Z2117,Z5424,Z2117,Z2117⟩,⟨(R Z2802 u102 102),(R (R Z6540 u98 98) u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3784,(R Z7356 u98 98),(R (R Z612 u74 74) u80 80)⟩,⟨(R u27 Z1402 27),Z4961,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),Z5600,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z6763 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4112,(R Z7737 u98 98),(R u16 Z778 16)⟩,⟨Z1541,Z5104,Z1541,Z1541⟩,⟨(R u44 Z2452 44),Z5799,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3192,(R (R Z6912 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨Z985,Z4344,Z985,Z985⟩,⟨(R Z1789 u36 36),Z5240,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z6106,Z2645,Z2645⟩,⟨Z3305,(R Z7058 u98 98),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3310,Z7066,(R u1 Z7 1)⟩,⟨(R u24 Z1002 24),Z4364,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1814,Z5252,Z1814,Z1814⟩,⟨Z2656,(R Z6131 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u72 Z186 72),Z3564,(R (R Z7206 u10 10) u74 74),(R u72 Z186 72)⟩,⟨(R Z1199 u88 88),Z4604,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5439 u56 56),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2817,(R Z6549 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z3794,Z7364,(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1422 91),Z4979,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2359,(R Z5615 u36 36),Z2359,Z2359⟩,⟨(R u121 Z2978 121),Z6773,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4132,(R (R Z7744 u98 98) u104 104),(R u16 Z787 16)⟩,⟨Z1546,Z5113,Z1546,Z1546⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5847 u56 56),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3197,Z6921,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,(R Z7128 u98 98),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),(R Z4432 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1895 101),Z5320,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2687,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2687,Z2687⟩⟩,⟨⟨Z300,Z3602,(R (R (R Z7248 u10 10) u74 74) u98 98),Z300⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4660 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),(R Z5467 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2853,Z6584,Z2853,Z2853⟩⟩,⟨⟨Z668,Z3837,(R Z7512 u98 98),Z668⟩,⟨Z1483,(R Z5020 u36 36),Z1483,Z1483⟩,⟨Z2398,(R Z5709 u36 36),Z2398,Z2398⟩,⟨(R u44 Z3069 44),(R Z6839 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u65 Z872 65),Z4188,(R Z7771 u104 104),(R u65 Z872 65)⟩,⟨(R u27 Z1572 27),Z5141,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2553,(R Z5990 u98 98),Z2553,Z2553⟩,⟨Z3220,Z6990,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3425,(R Z7147 u104 104),(R u65 Z64 65)⟩,⟨(R u21 Z1104 21),(R Z4500 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1971 37),Z5366,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2712 37),Z6286,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3663,(R (R (R Z7267 u10 10) u74 74) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1364 27),(R Z4710 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2278 37),Z5509,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2923 57),Z6670,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z706,Z3877,(R Z7543 u104 104),Z706⟩,⟨Z1510,Z5064,Z1510,Z1510⟩,⟨Z2425,(R Z5748 u56 56),Z2425,Z2425⟩,⟨(R u121 Z3132 121),(R Z6860 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z916,Z4256,Z7795,Z916⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5172,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2578,Z6040,Z2578,Z2578⟩,⟨Z3265,(R Z7010 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3509,Z7170,(R u65 Z125 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4548,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2064,Z5402,Z2064,Z2064⟩,⟨(R (R Z2777 u38 38) u56 56),Z6398,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3747,(R (R Z7290 u10 10) u74 74),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z4924,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),Z5569,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2945 121),(R (R Z6748 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z761,Z4072,Z7699,Z761⟩,⟨Z1529,Z5089,Z1529,Z1529⟩,⟨(R u44 Z2441 44),(R Z5773 u36 36),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3175,Z6895,Z3175,Z3175⟩⟩,⟨⟨Z936,Z4312,Z7835,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5193,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2619,Z6082,Z2619,Z2619⟩,⟨Z3294,(R (R (R Z7043 u10 10) u74 74) u98 98),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3314,Z7086,(R u1 Z15 1)⟩,⟨Z1013,(R Z4384 u36 36),Z1013,Z1013⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5264 u56 56),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6140 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3572,(R (R Z7211 u10 10) u74 74),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1212 24),Z4620,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5444 u36 36),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2829 u56 56),(R Z6556 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z628,Z3813,Z7369,Z628⟩,⟨(R u91 Z1426 91),Z4995,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R Z5659 u56 56),Z2371,Z2371⟩,⟨(R u121 Z2982 121),Z6795,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4148,(R Z7754 u98 98),(R u16 Z796 16)⟩,⟨Z1550,Z5120,Z1550,Z1550⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z5851,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3201,Z6930,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R Z7133 u98 98),(R u65 Z31 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4448,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z5333,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2691,(R (R Z6225 u10 10) u74 74),Z2691,Z2691⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3632,(R (R (R Z7253 u10 10) u74 74) u98 98),(R (R Z324 u5 5) u8 8)⟩,⟨Z1318,Z4668,Z1318,Z1318⟩,⟨(R u44 Z2226 44),(R Z5472 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2857,Z6594,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z673 16),Z3858,(R Z7522 u98 98),(R u16 Z673 16)⟩,⟨(R Z1498 u85 85),Z5026,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,(R Z5715 u36 36),Z2404,Z2404⟩,⟨Z3096,(R Z6844 u98 98),Z3096,Z3096⟩⟩,⟨⟨Z892,Z4200,(R Z7775 u104 104),Z892⟩,⟨(R u91 Z1586 91),Z5146,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2558,(R Z5998 u104 104),Z2558,Z2558⟩,⟨Z3239,(R Z6996 u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,(R Z7151 u104 104),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),(R Z4516 u36 36),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1995 101),(R Z5373 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6362 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3689,(R (R (R Z7271 u10 10) u74 74) u104 104),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z4722,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2287 37),Z5525,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2931 121),Z6708,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z3882,Z7554,(R (R Z719 u74 74) u80 80)⟩,⟨Z1514,Z5072,Z1514,Z1514⟩,⟨Z2429,Z5752,Z2429,Z2429⟩,⟨(R u121 Z3142 121),Z6871,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z922,Z4272,(R Z7805 u104 104),Z922⟩,⟨(R Z1654 u88 88),Z5176,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2588 u98 98),Z6048,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3271,(R Z7014 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R (R Z7177 u10 10) u74 74),(R u65 Z130 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4560 u36 36),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u121 Z2093 121),(R Z5413 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2783,Z6512,Z2783,Z2783⟩⟩,⟨⟨Z560,Z3753,(R Z7312 u104 104),Z560⟩,⟨(R u27 Z1395 27),Z4940,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2335,(R Z5583 u56 56),Z2335,Z2335⟩,⟨(R u57 Z2950 57),(R (R Z6755 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z770,(R Z4084 u36 36),Z7703,Z770⟩,⟨Z1534,Z5095,Z1534,Z1534⟩,⟨(R u16 Z2445 16),(R Z5782 u36 36),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3181,(R (R Z6901 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u91 Z964 91),Z4326,Z7842,(R u91 Z964 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5210,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2627,Z6092,Z2627,Z2627⟩,⟨Z3298,(R (R Z7048 u10 10) u74 74),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7091,(R u65 Z19 65)⟩,⟨Z1029,Z4404,Z1029,Z1029⟩,⟨(R (R Z1869 u104 104) u108 108),Z5293,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2677,(R (R Z6190 u10 10) u74 74),Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3579,(R (R Z7239 u10 10) u74 74),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z4636 u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2181,(R Z5454 u36 36),Z2181,Z2181⟩,⟨Z2834,(R Z6564 u98 98),Z2834,Z2834⟩⟩,⟨⟨(R Z640 u5 5),Z3818,(R Z7374 u104 104),(R Z640 u5 5)⟩,⟨(R u91 Z1430 91),Z5000,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2379 u102 102),(R Z5671 u36 36),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6803,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4160,(R Z7758 u98 98),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1558 27),(R Z5128 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),(R Z5863 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3205,Z6953,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R Z7137 u104 104),Z35⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4464,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5348 u56 56),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2696,Z6238,Z2696,Z2696⟩⟩,⟨⟨(R u72 Z333 72),Z3639,(R (R (R Z7257 u10 10) u74 74) u104 104),(R u72 Z333 72)⟩,⟨Z1344,(R Z4680 u56 56),Z1344,Z1344⟩,⟨(R u44 Z2233 44),Z5491,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2890,(R Z6610 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z680,Z3862,(R Z7528 u98 98),Z680⟩,⟨Z1502,Z5036,Z1502,Z1502⟩,⟨Z2411,Z5733,Z2411,Z2411⟩,⟨(R Z3102 u108 108),Z6850,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z901,Z4228,Z7785,Z901⟩,⟨(R u91 Z1596 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2562,Z6014,Z2562,Z2562⟩,⟨Z3251,(R Z7000 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3472,Z7161,(R u1 Z100 1)⟩,⟨Z1114,Z4528,Z1114,Z1114⟩,⟨(R u101 Z1999 101),(R Z5380 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2738 101),(R Z6370 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z512,Z3694,(R (R Z7281 u10 10) u74 74),Z512⟩,⟨(R u91 Z1382 91),Z4732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2296 37),Z5535,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2935 121),(R Z6723 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z3890,Z7559,(R (R Z723 u74 74) u80 80)⟩,⟨Z1518,(R Z5078 u36 36),Z1518,Z1518⟩,⟨Z2433,(R Z5760 u36 36),Z2433,Z2433⟩,⟨(R u121 Z3150 121),Z6876,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z927,Z4286,(R Z7809 u104 104),Z927⟩,⟨(R (R Z1658 u80 80) u88 88),Z5180,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2593 u98 98),(R Z6064 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3280,Z7026,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3525,(R (R Z7182 u10 10) u74 74),(R (R Z166 u8 8) u36 36)⟩,⟨(R u24 Z1158 24),(R (R Z4574 u36 36) u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2106 121),Z5420,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2794,(R (R Z6537 u98 98) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u44 Z574 44),Z3776,Z7349,(R u44 Z574 44)⟩,⟨(R u27 Z1399 27),(R Z4956 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,Z5593,Z2345,Z2345⟩,⟨(R u57 Z2954 57),(R (R Z6760 u10 10) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4100,(R (R Z7733 u98 98) u104 104),(R Z774 u80 80)⟩,⟨Z1538,Z5100,Z1538,Z1538⟩,⟨Z2449,(R Z5788 u36 36),Z2449,Z2449⟩,⟨Z3186,(R (R Z6908 u10 10) u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u91 Z979 91),Z4336,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1786 u36 36),(R Z5231 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2641,Z6098,Z2641,Z2641⟩,⟨Z3302,(R (R Z7052 u10 10) u74 74),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R Z7118 u98 98),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),Z4416,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1880 37),Z5314,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2681,(R (R (R Z6196 u10 10) u74 74) u98 98),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z285 72),Z3593,(R (R Z7244 u10 10) u74 74),(R u72 Z285 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4652,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,Z5462,Z2211,Z2211⟩,⟨Z2840,Z6578,Z2840,Z2840⟩⟩,⟨⟨Z647,Z3825,Z7388,Z647⟩,⟨(R u21 Z1461 21),(R Z5013 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2388,Z5690,Z2388,Z2388⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6833,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4176 u56 56),(R Z7762 u98 98),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1565 27),Z5136,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2544,Z5966,Z2544,Z2544⟩,⟨Z3209,Z6957,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3386,Z7142,(R u1 Z41 1)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4484,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u37 Z1961 37),Z5357,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2703 37),Z6260,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z380 72),Z3647,(R (R Z7262 u10 10) u74 74),(R u72 Z380 72)⟩,⟨Z1355,(R Z4696 u56 56),Z1355,Z1355⟩,⟨(R u44 Z2242 44),(R Z5505 u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6628 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z687 16),Z3873,Z7534,(R u16 Z687 16)⟩,⟨Z1506,(R Z5043 u56 56),Z1506,Z1506⟩,⟨Z2418,Z5737,Z2418,Z2418⟩,⟨(R u57 Z3111 57),Z6854,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z910,Z4244,Z7789,Z910⟩,⟨(R u24 Z1608 24),Z5158,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2567,(R (R Z6033 u10 10) u74 74),Z2567,Z2567⟩,⟨Z3260,Z7005,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,Z7166,(R u65 Z115 65)⟩,⟨Z1140,(R Z4540 u56 56),Z1140,Z1140⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5398,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2758,Z6382,Z2758,Z2758⟩⟩,⟨⟨Z534,Z3742,(R (R Z7285 u10 10) u74 74),Z534⟩,⟨(R u91 Z1387 91),Z4910,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),(R Z5548 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),Z6737,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4056,(R Z7691 u98 98),(R u16 Z729 16)⟩,⟨Z1524,(R Z5084 u56 56),Z1524,Z1524⟩,⟨Z2437,(R Z5767 u36 36),Z2437,Z2437⟩,⟨Z3167,Z6887,Z3167,Z3167⟩⟩,⟨⟨Z932,Z4296,(R Z7815 u104 104),Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5187 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2606,Z6068,Z2606,Z2606⟩,⟨(R Z3290 u56 56),Z7034,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3548,(R (R Z7186 u10 10) u74 74),(R u72 Z178 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4588 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2119 44),(R Z5427 u56 56),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2803 u102 102),(R Z6545 u98 98),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z3786,(R Z7357 u98 98),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1403 27),(R Z4962 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),Z5601,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2974 121),Z6765,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4116,(R Z7739 u98 98),(R u16 Z780 16)⟩,⟨Z1542,Z5106,Z1542,Z1542⟩,⟨(R u44 (R u16 Z2453 16) 44),Z5817,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3193,(R (R Z6913 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨Z989,Z4348,Z989,Z989⟩,⟨Z1799,Z5244,Z1799,Z1799⟩,⟨Z2646,Z6114,Z2646,Z2646⟩,⟨Z3306,(R Z7060 u104 104),Z3306,Z3306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38037 ok38037)
