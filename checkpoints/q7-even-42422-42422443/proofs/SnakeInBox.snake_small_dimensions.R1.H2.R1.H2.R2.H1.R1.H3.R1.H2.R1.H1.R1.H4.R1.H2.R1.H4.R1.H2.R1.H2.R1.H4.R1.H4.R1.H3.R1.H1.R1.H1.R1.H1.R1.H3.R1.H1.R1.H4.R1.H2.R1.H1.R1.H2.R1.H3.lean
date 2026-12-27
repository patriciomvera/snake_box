import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s18919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024269400817728) (lf 57349) (lf 57349)) (node (lf 4362543145) (lf 9396289548) (lf 4362543145) (lf 4362543145)) (lf 1621353597059760168) (lf 3162479)) (node (node (lf 1171471) (lf 1117024664285020260) (lf 1171471) (lf 1171471)) (node (lf 17114325151) (lf 8707601871202370748430) (lf 17114325151) (lf 17114325151)) (lf 2056371) (lf 8264898035527627112476)) (node (node (lf 15100797081) (lf 15839158380) (lf 15100797081) (lf 15100797081)) (node (lf 16175079633) (lf 120959567364166) (lf 16175079633) (lf 16175079633)) (lf 2089087) (lf 1135039058096914462)) (node (node (lf 1044936279962452104) (lf 90169080578056) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 140202833862871) (lf 8560181070686570725444) (lf 140202833862871) (lf 140202833862871)) (lf 3178801) (lf 131955623821396))) (node (node (node (lf 89070240841860) (lf 9298276011418640646208) (lf 89070240841860) (lf 89070240841860)) (node (lf 4094124059) (lf 8117450174931155845132) (lf 4094124059) (lf 4094124059)) (lf 7449960547) (lf 3416479)) (node (node (lf 945853788618670227) (lf 846775145363636232) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 125358554284229) (lf 8117459183229922230286) (lf 125358554284229) (lf 125358554284229)) (lf 16980549845) (lf 8264952078723155656732)) (node (node (lf 15235063971) (lf 999906881429028932) (lf 15235063971) (lf 15235063971)) (node (lf 134705007206597) (lf 14899216478) (lf 134705007206597) (lf 134705007206597)) (lf 70927023611969) (lf 1080962877890134056)) (node (node (lf 909359) (lf 8191093033839028895752) (lf 909359) (lf 909359)) (node (lf 15101305041) (lf 8560226107782356140102) (lf 15101305041) (lf 15101305041)) (lf 3440955) (lf 8486313017503677579310))) (node (node (node (lf 1543577607) (lf 1144039663100477540) (lf 1543577607) (lf 1543577607)) (node (lf 68723570810909) (lf 8781587004781436207116) (lf 68723570810909) (lf 68723570810909)) (lf 138554371768492) (lf 954857689203769368)) (node (node (lf 10404369013426501148690) (lf 1112497969007476748) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 128106595147913) (lf 8707908115977032499214) (lf 128106595147913) (lf 128106595147913)) (lf 1121531563521933496) (lf 1144024266984898588)) (node (node (lf 125905692565637) (lf 135803645722704) (lf 125905692565637) (lf 125905692565637)) (node (lf 6510272537) (lf 8117504225823265783834) (lf 6510272537) (lf 6510272537)) (lf 3326217) (lf 1080989266169593896)) (node (node (lf 417811) (lf 891787501600555016) (lf 417811) (lf 417811)) (node (lf 107598678058756990325784612) (lf 1071965571556163654) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162443) (lf 1144046258425413678))) (node (node (node (lf 1188972293469052934) (lf 1080987070233313366) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 9298023808194401697948) (lf 120955809267726) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 132507192074449) (lf 1144024266716463128)) (node (node (lf 10537361549) (lf 990890333842407438) (lf 10537361549) (lf 10537361549)) (node (lf 1827015) (lf 130852890460196) (lf 1827015) (lf 1827015)) (lf 70926889361469) (lf 9372062967922403770396)) (node (node (lf 1384489) (lf 7674476113383164837896) (lf 1384489) (lf 1384489)) (node (lf 12839492374438441861148) (lf 8781587017975575740452) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3162395) (lf 864793394579767354)) (node (node (lf 1515687) (lf 8190993956846249820172) (lf 1515687) (lf 1515687)) (lf 9003074085041038983332) (lf 3277151) (lf 1008916280176803898)))) (node (node (node (node (lf 286727) (lf 9150548936441364922432) (lf 286727) (lf 286727)) (node (lf 8120639529) (lf 8559982881516640485388) (lf 8120639529) (lf 8120639529)) (lf 128108608659625) (lf 3342703)) (node (node (lf 1171597) (lf 1135043461646352504) (lf 1171597) (lf 1171597)) (node (lf 8657575993) (lf 8117414147233648443406) (lf 8657575993) (lf 8657575993)) (lf 8389599349) (lf 9150341751067296202780)) (node (node (lf 1286297) (lf 1112497970618089508) (lf 1286297) (lf 1286297)) (node (lf 16174948553) (lf 13288603718) (lf 16174948553) (lf 16174948553)) (lf 115457138711704186634616894) (lf 1008900885806055464)) (node (node (lf 163834346553378) (lf 114358336749576) (lf 163834346553378) (lf 163834346553378)) (node (lf 1843297) (lf 8191291225207982391364) (lf 1843297) (lf 1843297)) (lf 3326257) (lf 131956429127776))) (node (node (node (lf 4630585349) (lf 1144030867007455316) (lf 4630585349) (lf 4630585349)) (node (lf 1126004373065261234) (lf 882782501369053196) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1941613) (lf 3441023)) (node (node (lf 14429642899) (lf 936823497270362120) (lf 14429642899) (lf 14429642899)) (node (lf 125358554259588) (lf 8781541969884674048014) (lf 125358554259588) (lf 125358554259588)) (lf 16443416757) (lf 9297969746852769595420)) (node (node (lf 10773348921001831055364) (lf 135802840416324) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134155184283844) (lf 15838740588) (lf 134155184283844) (lf 134155184283844)) (lf 70926620958785) (lf 8265006128515753967656)) (node (node (lf 130854635823270) (lf 7305757404690416893960) (lf 130854635823270) (lf 130854635823270)) (node (lf 15369789603) (lf 8191345269503022563398) (lf 15369789603) (lf 15369789603)) (lf 3408193) (lf 1008916279371497518))) (node (node (node (lf 2617368583) (lf 136355549610104) (lf 2617368583) (lf 2617368583)) (node (lf 139100906021045) (lf 8560289126291302236172) (lf 139100906021045) (lf 139100906021045)) (lf 1648378493627318318) (lf 6862999526919656341528)) (node (node (lf 86871888846994) (lf 1071955127001006092) (lf 86871888846994) (lf 86871888846994)) (node (lf 1044949476249747652) (lf 108861986488346) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2056315) (lf 1080987066340999196)) (node (node (lf 8412490009117514285188) (lf 1071984262045827123) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8120868889) (lf 7674728330355460833316) (lf 8120868889) (lf 8120868889)) (lf 3260685) (lf 1135039058768003112)) (node (node (lf 1466515) (lf 8191345235418162102280) (lf 1466515) (lf 1466515)) (node (lf 130307497681061) (lf 990906275821486160) (lf 130307497681061) (lf 130307497681061)) (lf 3178833) (lf 8265006135112823734324))) (node (node (node (lf 13490004101) (lf 1135039061855010902) (lf 13490004101) (lf 13490004101)) (node (lf 4362592287) (lf 130851414065166) (lf 4362592287) (lf 4362592287)) (lf 132507124957392) (lf 8265105198911463276568)) (node (node (lf 12684861581) (lf 1071955127135223822) (lf 12684861581) (lf 12684861581)) (node (lf 1826959) (lf 120958896275516) (lf 1826959) (lf 1826959)) (lf 139105067180253) (lf 8486313008707584557086)) (node (node (lf 7046766629) (lf 630578723212591112) (lf 7046766629) (lf 7046766629)) (node (lf 139103053717661) (lf 8781713118765142343716) (lf 139103053717661) (lf 139103053717661)) (lf 3490077) (lf 1035933478955040832)) (node (node (lf 1466535) (lf 639588121490604044) (lf 1466535) (lf 1466535)) (lf 108203214755541699262988326) (lf 3457381) (lf 9150593969139103825978)))) (node (node (node (node (lf 548899) (lf 9150593972437638709312) (lf 548899) (lf 548899)) (node (lf 12416622745) (lf 8191093036038052151308) (lf 12416622745) (lf 12416622745)) (lf 136904835899561) (lf 3252619)) (node (node (lf 1155209) (lf 630578718045208584) (lf 1155209) (lf 1155209)) (node (lf 106115624304824) (lf 7674728318260832927758) (lf 106115624304824) (lf 106115624304824)) (lf 8389566517) (lf 109962706780188)) (node (node (lf 1581209) (lf 1071955128611618852) (lf 1581209) (lf 1581209)) (node (lf 14430150867) (lf 129756331606096) (lf 14430150867) (lf 14430150867)) (lf 1148555360443547838) (lf 8264925063722461151272)) (node (node (lf 130304812884109) (lf 129751499767816) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510338129) (lf 8191345268403510935620) (lf 6510338129) (lf 6510338129)) (lf 3473717) (lf 1035953270164340836))) (node (node (node (lf 9463472261) (lf 1144031966519083094) (lf 9463472261) (lf 9463472261)) (node (lf 35738222026781) (lf 8560181039900245147660) (lf 35738222026781) (lf 35738222026781)) (lf 200119438647396) (lf 7895909108658213191704)) (node (node (lf 10268893321) (lf 1062947927477813256) (lf 10268893321) (lf 10268893321)) (node (lf 12027736550504384708614) (lf 8560226076996030562318) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2040055) (lf 9297996768450533867548)) (node (node (lf 125905692565667) (lf 1112511167039520838) (lf 125905692565667) (lf 125905692565667)) (node (lf 1108007568553951382) (lf 8117414153830718210074) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3318163) (lf 131954818482216)) (node (node (lf 4362461225) (lf 7305793433487435923464) (lf 4362461225) (lf 4362461225)) (node (lf 59930162520133) (lf 990900778263347270) (lf 59930162520133) (lf 59930162520133)) (lf 3195205) (lf 1117002670428586030))) (node (node (node (lf 11208302727) (lf 1144052857240010876) (lf 11208302727) (lf 11208302727)) (node (lf 139101174472885) (lf 8781713105571002810380) (lf 139101174472885) (lf 139101174472885)) (lf 16175194343) (lf 8486340027006813945880)) (node (node (lf 1286173) (lf 12013649934) (lf 1286173) (lf 1286173)) (node (lf 1044949476249747592) (lf 10335813658) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8523833435) (lf 8486529180390187106332)) (node (node (lf 3154452519) (lf 1112519965682810988) (lf 3154452519) (lf 3154452519)) (node (lf 6241869851) (lf 7674737337554715590692) (lf 6241869851) (lf 6241869851)) (lf 3211535) (lf 1035923583350390830)) (node (node (lf 846777897163571364) (lf 8781695088973470040072) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 128108474179749) (lf 8781695128555888640080) (lf 128108474179749) (lf 128108474179749)) (lf 3293521) (lf 9298167918430513791028))) (node (node (node (lf 7379454317793297612932) (lf 9150621011627589025888) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8523341855) (lf 693632416530776078) (lf 8523341855) (lf 8523341855)) (lf 2056437) (lf 1080987066072563736)) (node (node (lf 1302559) (lf 13289021510) (lf 1302559) (lf 1302559)) (node (lf 22549364817) (lf 12617515068) (lf 22549364817) (lf 22549364817)) (lf 139104664527037) (lf 9150422816960100646942)) (node (node (lf 128104447402121) (lf 7674485120582419595272) (lf 128104447402121) (lf 128104447402121)) (node (lf 138553297895580) (lf 8781532987974186729532) (lf 138553297895580) (lf 138553297895580)) (lf 3195173) (lf 1144019870012129344)) (node (node (lf 2023615) (lf 107761535320076) (lf 2023615) (lf 2023615)) (lf 9076870068535266394278) (lf 3211625) (lf 1135039059975962682)))) (node (node (node (node (lf 1335429) (lf 9150620994035402981440) (lf 1335429) (lf 1335429)) (node (lf 16711622825) (lf 8560136003903971360780) (lf 16711622825) (lf 16711622825)) (lf 8855486620552901755048) (lf 3539321)) (node (node (lf 114358739894408) (lf 9127223304) (lf 114358739894408) (lf 114358739894408)) (node (lf 1459221260487139394) (lf 8707745986390446866446) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16712114405) (lf 1080959578549895196)) (node (node (lf 303139) (lf 1112497972765573188) (lf 303139) (lf 303139)) (node (lf 1744981) (lf 129757136912476) (lf 1744981) (lf 1744981)) (lf 70927023841377) (lf 9150368779262130241576)) (node (node (lf 129754989961356) (lf 7674539163777948139528) (lf 129754989961356) (lf 129754989961356)) (node (lf 8657838173) (lf 999906878006476868) (lf 8657838173) (lf 8657838173)) (lf 3424567) (lf 139654084264062))) (node (node (node (lf 13221601413) (lf 1144037464077221984) (lf 13221601413) (lf 13221601413)) (node (lf 68723570860061) (lf 8117504218126684389388) (lf 68723570860061) (lf 68723570860061)) (lf 139104127590573) (lf 6862900447727854010392)) (node (node (lf 32437673631771) (lf 12013633548) (lf 32437673631771) (lf 32437673631771)) (node (lf 1035945575462789254) (lf 8191345238716696985614) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2039929) (lf 9150449837458353291292)) (node (node (lf 125906229469349) (lf 999913478498795600) (lf 125906229469349) (lf 125906229469349)) (node (lf 6510272597) (lf 8117450182627737239578) (lf 6510272597) (lf 6510272597)) (lf 3178761) (lf 8486511172588747358248)) (node (node (lf 1466419) (lf 7674737322161552801800) (lf 1466419) (lf 1466419)) (node (lf 64328745918533) (lf 999907977518104646) (lf 64328745918533) (lf 64328745918533)) (lf 3162439) (lf 1080987067548958766))) (node (node (node (lf 1122313) (lf 1080987070099095636) (lf 1122313) (lf 1122313)) (node (lf 103915996946589) (lf 103363622961166) (lf 103915996946589) (lf 103915996946589)) (lf 17114718439) (lf 1080969473886257176)) (node (node (lf 51131384569869) (lf 882803942785318926) (lf 51131384569869) (lf 51131384569869)) (node (lf 1712327) (lf 114360215797796) (lf 1712327) (lf 1712327)) (lf 17114816699) (lf 1117024659453181980)) (node (node (lf 15503532199) (lf 76974940848136) (lf 15503532199) (lf 15503532199)) (node (lf 68725987057693) (lf 8781541981979301953572) (lf 68725987057693) (lf 68725987057693)) (lf 3326223) (lf 864790096044884020)) (node (node (lf 1098981675319574692) (lf 7231763265011608305676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134705543946405) (lf 1071971069114302544) (lf 134705543946405) (lf 134705543946405)) (lf 3277149) (lf 1144046258828066868))) (node (node (node (lf 147336437276676) (lf 9298276029010826690656) (lf 147336437276676) (lf 147336437276676)) (node (lf 12819325103) (lf 7674584203072756809742) (lf 12819325103) (lf 12819325103)) (lf 2023651) (lf 1135039057694261272)) (node (node (lf 10671579287) (lf 13959618640) (lf 10671579287) (lf 10671579287)) (node (lf 22549364817) (lf 127556503011396) (lf 22549364817) (lf 22549364817)) (lf 1139548161054703804) (lf 1080987066475216926)) (node (node (lf 828755251310133384) (lf 8707502788712033533960) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 69825364451359) (lf 8781695117560772362300) (lf 69825364451359) (lf 69825364451359)) (lf 3195179) (lf 126457260376166)) (node (node (lf 9076653869361316282518) (lf 122055186694156) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 66527500755045) (lf 3244397) (lf 1035937878343729216))))) (node (node (node (node (node (lf 286725) (lf 8486457142587358347328) (lf 286725) (lf 286725)) (node (lf 4362543129) (lf 7305604284502109274124) (lf 4362543129) (lf 4362543129)) (lf 1621361843598295080) (lf 3211631)) (node (node (lf 148436083138566) (lf 1135039062794535012) (lf 148436083138566) (lf 148436083138566)) (node (lf 1581121) (lf 8781388847497343172622) (lf 1581121) (lf 1581121)) (lf 1859795) (lf 8412471988117571960860)) (node (node (lf 1581215) (lf 15972810803) (lf 1581215) (lf 1581215)) (node (lf 1843409) (lf 127556637229126) (lf 1843409) (lf 1843409)) (lf 70927023824991) (lf 9298275992726942973982)) (node (node (lf 163831125229602) (lf 103363220307976) (lf 163831125229602) (lf 163831125229602)) (node (lf 123710025162911) (lf 8707755023276515573828) (lf 123710025162911) (lf 123710025162911)) (lf 3211569) (lf 1117009267364134996))) (node (node (node (lf 1089541) (lf 9372081002112122585152) (lf 1089541) (lf 1089541)) (node (lf 94905178124558541550665754) (lf 8191237151226128269324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8255299691) (lf 3539325)) (node (node (lf 2080579607) (lf 882803942382665736) (lf 2080579607) (lf 2080579607)) (node (lf 116561655931012) (lf 8191246159524894654478) (lf 116561655931012) (lf 116561655931012)) (lf 16980549813) (lf 8486313007608072929308)) (node (node (lf 1351717) (lf 1044942872669356083) (lf 1351717) (lf 1351717)) (node (lf 1098999269653364932) (lf 129757942218856) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 70926889590881) (lf 8264979106917989695528)) (node (node (lf 7449468943) (lf 8781388844198808289288) (lf 7449468943) (lf 7449468943)) (node (lf 123709958095056) (lf 8707800060372300988486) (lf 123709958095056) (lf 123709958095056)) (lf 3506491) (lf 900825490267832366))) (node (node (node (lf 2617319431) (lf 131956832010342) (lf 2617319431) (lf 2617319431)) (node (lf 106115557187765) (lf 936825696897597452) (lf 106115557187765) (lf 106115557187765)) (lf 1135039063399366828) (lf 1008900884732313624)) (node (node (lf 102815008792731) (lf 936847138179645452) (lf 102815008792731) (lf 102815008792731)) (node (lf 128107132035269) (lf 8781695092272004923406) (lf 128107132035269) (lf 128107132035269)) (lf 136905708437688) (lf 1080980469271134236)) (node (node (lf 125906229436549) (lf 135804451029084) (lf 125906229436549) (lf 125906229436549)) (node (lf 8120885273) (lf 8191345245313766752282) (lf 8120885273) (lf 8120885273)) (lf 3178765) (lf 9150611973642008690728)) (node (node (lf 1482931) (lf 8191291192222633558024) (lf 1482931) (lf 1482931)) (node (lf 128108474425541) (lf 8191345275000580702288) (lf 128108474425541) (lf 128108474425541)) (lf 3195211) (lf 8264979113515059462196))) (node (node (node (lf 1188972293469052932) (lf 9150593984532266614870) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 9298023808194401632412) (lf 122055320911886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 132507057856721) (lf 7896161310237346398232)) (node (node (lf 12684861595) (lf 999897533097164814) (lf 12684861595) (lf 12684861595)) (node (lf 1958087) (lf 107764756545596) (lf 1958087) (lf 1958087)) (lf 68726792364093) (lf 9372080982320913285148)) (node (node (lf 2751782921) (lf 8190984947447971807240) (lf 2751782921) (lf 2751782921)) (node (lf 12839492372788973043740) (lf 8781641061171104284708) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3195163) (lf 109963646435386)) (node (node (lf 1515671) (lf 8559928838321111941132) (lf 1515671) (lf 1515671)) (lf 1892455) (lf 3318163) (lf 1144024268998164538)))) (node (node (node (node (lf 548871) (lf 8412724209487914467392) (lf 548871) (lf 548871)) (node (lf 8120639513) (lf 7231862344203410636812) (lf 8120639513) (lf 8120639513)) (lf 132506789404873) (lf 3482023)) (node (node (lf 14026924173) (lf 1144050660901109880) (lf 14026924173) (lf 14026924173)) (node (lf 11806492703664705601592) (lf 8560136005003482988558) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8121131109) (lf 810742501396086812)) (node (node (lf 15100780697) (lf 936847139790258212) (lf 15100780697) (lf 15100780697)) (node (lf 16175079633) (lf 120960238452816) (lf 16175079633) (lf 16175079633)) (lf 140204578824415) (lf 1026915284315570216)) (node (node (lf 103915460010125) (lf 120955406614536) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510338141) (lf 8707800059272789360708) (lf 6510338141) (lf 6510338141)) (lf 3375413) (lf 1117015864433901664))) (node (node (node (lf 2483134469) (lf 1008923977697722454) (lf 2483134469) (lf 2483134469)) (node (lf 1126003273486450842) (lf 7674737324360576057356) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 68726792478821) (lf 3277185)) (node (node (lf 14429708439) (lf 990890333439754248) (lf 14429708439) (lf 14429708439)) (node (lf 1630279) (lf 891790800135438350) (lf 1630279) (lf 1630279)) (lf 991351) (lf 7084387479601361141788)) (node (node (lf 95119098552483) (lf 936857586157355078) (lf 95119098552483) (lf 95119098552483)) (node (lf 1761367) (lf 15972958318) (lf 1761367) (lf 1761367)) (lf 14167680481138641207360) (lf 1080969474959999016)) (node (node (lf 130853629116558) (lf 8117414143935113560072) (lf 130853629116558) (lf 130853629116558)) (node (lf 15504007331) (lf 8560280150977884684358) (lf 15504007331) (lf 15504007331)) (lf 3522881) (lf 1026930677881012270))) (node (node (node (lf 4764852231) (lf 138554572865660) (lf 4764852231) (lf 4764852231)) (node (lf 103916399599773) (lf 8707863078881247084556) (lf 103916399599773) (lf 103916399599773)) (lf 1648386740300103726) (lf 8486313005409049673752)) (node (node (lf 102265185861787) (lf 98415686975500) (lf 102265185861787) (lf 102265185861787)) (node (lf 936859236700815496) (lf 114359544709146) (lf 936859236700815496) (lf 936859236700815496)) (lf 8523849851) (lf 9150593952646429409308)) (node (node (lf 8412526037914533249156) (lf 1071984266676387944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8120967193) (lf 8191237164420267802660) (lf 8120967193) (lf 8120967193)) (lf 3293453) (lf 1144046258022760488)) (node (node (lf 11363464596172608782372) (lf 990866693402886152) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 125909316706469) (lf 8560289163674697580624) (lf 125909316706469) (lf 125909316706469)) (lf 3211601) (lf 1080969475765305396))) (node (node (node (lf 11342651529) (lf 1144046261109768278) (lf 11342651529) (lf 11342651529)) (node (lf 8523358271) (lf 9530507278) (lf 8523358271) (lf 8523358271)) (lf 132506990739664) (lf 1080981568514342936)) (node (node (lf 14832345229) (lf 98415821193230) (lf 14832345229) (lf 14832345229)) (node (lf 1958031) (lf 122058407919676) (lf 1958031) (lf 1958031)) (lf 139105067180221) (lf 9150395795362336374814)) (node (node (lf 57727112224777) (lf 78074452492296) (lf 57727112224777) (lf 57727112224777)) (node (lf 138553499295956) (lf 7305793462074738245692) (lf 138553499295956) (lf 138553499295956)) (lf 3359007) (lf 131954281644096)) (node (node (lf 1466519) (lf 84671790792716) (lf 1466519) (lf 1466519)) (lf 108203214782563847118569510) (lf 3539301) (lf 9298167921729048674362)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298167925027583557696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16711622837) (lf 8781388846397831544844) (lf 16711622837) (lf 16711622837)) (lf 136905372803273) (lf 3375481)) (node (node (lf 14026907785) (lf 806221308240166920) (lf 14026907785) (lf 14026907785)) (node (lf 565315) (lf 8117450176030667472910) (lf 565315) (lf 565315)) (lf 7852564565) (lf 1008900885000749084)) (node (node (lf 1843353) (lf 98417297588260) (lf 1843353) (lf 1843353)) (node (lf 14295916691) (lf 130855843250256) (lf 14295916691) (lf 14295916691)) (lf 1148553160883421374) (lf 8412499016312405999656)) (node (node (lf 103365704188044) (lf 130851011411976) (lf 103365704188044) (lf 103365704188044)) (node (lf 8657838175) (lf 8781641078763290329156) (lf 8657838175) (lf 8657838175)) (lf 3506485) (lf 1117018063457157220))) (node (node (node (lf 11074084997) (lf 131956429357152) (lf 11074084997) (lf 11074084997)) (node (lf 68723839311931) (lf 8707754992490189996044) (lf 68723839311931) (lf 68723839311931)) (lf 139104396091621) (lf 8264843990133075312664)) (node (node (lf 12416393353) (lf 1071955126732570632) (lf 12416393353) (lf 12416393353)) (node (lf 15503794375) (lf 8707800029585975410702) (lf 15503794375) (lf 15503794375)) (lf 2089207) (lf 900825489059872796)) (node (node (lf 99517413531813) (lf 1044943977214443590) (lf 99517413531813) (lf 99517413531813)) (node (lf 1108003719927611542) (lf 8781496940485470027802) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3514795) (lf 1117002670025932840)) (node (node (lf 20401471528) (lf 7674728314962298044424) (lf 20401471528) (lf 20401471528)) (node (lf 59930430971973) (lf 8560289158177139441734) (lf 59930430971973) (lf 59930430971973)) (lf 3227973) (lf 1144024268192858158))) (node (node (node (lf 13355786375) (lf 8265105231896812109908) (lf 13355786375) (lf 13355786375)) (node (lf 106115557073053) (lf 1071933685718958092) (lf 106115557073053) (lf 106115557073053)) (lf 17114734831) (lf 9150422813661565763608)) (node (node (lf 33537051025421) (lf 806234502782550030) (lf 33537051025421) (lf 33537051025421)) (node (lf 1044949476249731208) (lf 103365099356196) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8255135803) (lf 9150611967044938924060)) (node (node (lf 6912548903) (lf 129754385612908) (lf 6912548903) (lf 6912548903)) (node (lf 6376087579) (lf 8117459195324550135844) (lf 6376087579) (lf 6376087579)) (lf 3244303) (lf 1116988376643207214)) (node (node (lf 9002857885867424759972) (lf 1062924287440945160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134706081079493) (lf 1044949471350030416) (lf 134706081079493) (lf 134706081079493)) (lf 3342673) (lf 9150620987438333214772))) (node (node (node (lf 1155085) (lf 1117024664016584800) (lf 1155085) (lf 1155085)) (node (lf 12953575611) (lf 6936714440123032567822) (lf 12953575611) (lf 12953575611)) (lf 2007267) (lf 9150593950447406153752)) (node (node (lf 52228882915343) (lf 16577511494) (lf 52228882915343) (lf 52228882915343)) (node (lf 22549364817) (lf 108864805060676) (lf 22549364817) (lf 22549364817)) (lf 139104664395965) (lf 1144024267119116318)) (node (node (lf 101716168319113) (lf 8117206978352254140424) (lf 101716168319113) (lf 101716168319113)) (node (lf 1135030266232471708) (lf 8117459208518689669180) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3309861) (lf 116561655726164)) (node (node (lf 1368215) (lf 108861046964236) (lf 1368215) (lf 1368215)) (lf 9076843046387410583718) (lf 3309929) (lf 9298276008120105762874)))) (node (node (node (node (lf 1204359) (lf 1117024661869101120) (lf 1204359) (lf 1204359)) (node (lf 16711622809) (lf 8781496932788888633356) (lf 16711622809) (lf 16711622809)) (lf 9150666052578913616040) (lf 3187075)) (node (node (lf 10403111059) (lf 12013600776) (lf 10403111059) (lf 10403111059)) (node (lf 1459212463387459588) (lf 8781532962685419290638) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16712114389) (lf 6862999529118679597084)) (node (node (lf 319523) (lf 936856480001851443) (lf 319523) (lf 319523)) (node (lf 5704933445) (lf 130856648556636) (lf 5704933445) (lf 5704933445)) (lf 70927023841345) (lf 9371729708147047514152)) (node (node (lf 1062952877763625100) (lf 6936714436824497684488) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 70925010313297) (lf 1071964472044535876) (lf 70925010313297) (lf 70925010313297)) (lf 3473719) (lf 1135043457082949752))) (node (node (node (lf 13221798021) (lf 1035953272043389028) (lf 13221798021) (lf 13221798021)) (node (lf 35738221977629) (lf 8191291194421656813580) (lf 35738221977629) (lf 35738221977629)) (lf 138554573168868) (lf 8264852997332330070040)) (node (node (lf 50031738724379) (lf 806234502648332300) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912455614661) (lf 8560280120191559106574) (lf 114912455614661) (lf 114912455614661)) (lf 8658034793) (lf 9298023790048298139676)) (node (node (lf 125905424130181) (lf 1044949474772582480) (lf 125905424130181) (lf 125905424130181)) (node (lf 8120885333) (lf 8191237158922709663770) (lf 8120885333) (lf 8120885333)) (lf 3211529) (lf 1080987067146305576)) (node (node (lf 434227) (lf 8117459179931387346952) (lf 434227) (lf 434227)) (node (lf 64328745918501) (lf 8707908146763358076998) (lf 64328745918501) (lf 64328745918501)) (lf 3227975) (lf 9150611976940543574062))) (node (node (node (lf 22541666164741) (lf 9150593983432754987092) (lf 22541666164741) (lf 22541666164741)) (node (lf 139100905971885) (lf 107761669537806) (lf 139100905971885) (lf 139100905971885)) (lf 1144046262788341934) (lf 963880281621315608)) (node (node (lf 1279055281468424204) (lf 882783600276701198) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1827025) (lf 120957285662756) (lf 1827025) (lf 1827025)) (lf 2072701) (lf 1135039057962696732)) (node (node (lf 15503515811) (lf 6051162634893771505672) (lf 15503515811) (lf 15503515811)) (node (lf 68725718556701) (lf 8117504231320823922724) (lf 68725718556701) (lf 68725718556701)) (lf 3375385) (lf 109963243782196)) (node (node (lf 93696104730989123072213014) (lf 7305550241306580729868) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9003074085041039229124) (lf 8781650099156684619868) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342685) (lf 9298276004821570879540))) (node (node (node (lf 11610988677) (lf 9372063005305799114848) (lf 11610988677) (lf 11610988677)) (node (lf 12819325087) (lf 8117306060842591354894) (lf 12819325087) (lf 12819325087)) (lf 2023603) (lf 1144046256949018648)) (node (node (lf 12819095707) (lf 16577593424) (lf 12819095707) (lf 12819095707)) (node (lf 22549364817) (lf 129755526299716) (lf 22549364817) (lf 22549364817)) (lf 1139548161054572732) (lf 9150593953745941037086)) (node (node (lf 1044936279962468516) (lf 8781289765007005958152) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 69825364418591) (lf 7674737355146901635140) (lf 69825364418591) (lf 69825364418591)) (lf 3244331) (lf 16107765932)) (node (node (lf 1515577) (lf 127552744914956) (lf 1515577) (lf 1515577)) (lf 57731273498665) (lf 3260781) (lf 131954818678848))))) (node (node (node (node (node (lf 548869) (lf 1080980471687053376) (lf 548869) (lf 548869)) (node (lf 8120705081) (lf 7674539165976971395084) (lf 8120705081) (lf 8120705081)) (lf 132506789404901) (lf 3285391)) (node (node (lf 148437156880390) (lf 1117024664419237990) (lf 148437156880390) (lf 148437156880390)) (node (lf 8657575999) (lf 7231970431693979353102) (lf 8657575999) (lf 8657575999)) (lf 1859763) (lf 8486258964412544385052)) (node (node (lf 1843359) (lf 1466496) (lf 1843359) (lf 1843359)) (node (lf 1974481) (lf 129755660517446) (lf 1974481) (lf 1974481)) (lf 70927023726687) (lf 864785697729937448)) (node (node (lf 163834346455074) (lf 107761266884616) (lf 163834346455074) (lf 163834346455074)) (node (lf 17114587351) (lf 8781541999571487998020) (lf 17114587351) (lf 17114587351)) (lf 3260721) (lf 1026943871886327904))) (node (node (node (lf 872488965) (lf 1008922878186094676) (lf 872488965) (lf 872488965)) (node (lf 105016045559963) (lf 8707745985290935238668) (lf 105016045559963) (lf 105016045559963)) (lf 909419) (lf 3359103)) (node (node (lf 2080563207) (lf 936823494652878856) (lf 2080563207) (lf 2080563207)) (node (lf 125357748953220) (lf 8560181040999756775438) (lf 125357748953220) (lf 125357748953220)) (lf 16443547861) (lf 1080962877084827676)) (node (node (lf 55528894308389) (lf 1071964475467087940) (lf 55528894308389) (lf 55528894308389)) (node (lf 120960574963908) (lf 130857453863016) (lf 120960574963908) (lf 120960574963908)) (lf 70926889590849) (lf 8412553059507934543912)) (node (node (lf 7449468943) (lf 738665114269679624) (lf 7449468943) (lf 7449468943)) (node (lf 6913040483) (lf 8781587036667273412678) (lf 6913040483) (lf 6913040483)) (lf 3350935) (lf 1080969475362652206))) (node (node (node (lf 4764803079) (lf 1117019164847833190) (lf 4764803079) (lf 4764803079)) (node (lf 139101174472891) (lf 8191345237617185357836) (lf 139101174472891) (lf 139101174472891)) (lf 1957999) (lf 131952939302936)) (node (node (lf 102814874558611) (lf 1044933529236733964) (lf 102814874558611) (lf 102814874558611)) (node (lf 114912455598217) (lf 103364428267546) (lf 114912455598217) (lf 114912455598217)) (lf 1121531563521933496) (lf 8265105201110486532124)) (node (node (lf 6641602578041397330052) (lf 135804585246814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8120967253) (lf 7305757420083579682852) (lf 8120967253) (lf 8120967253)) (lf 3195149) (lf 1080990365681238056)) (node (node (lf 1532083) (lf 8707800026287440527368) (lf 1532083) (lf 1532083)) (node (lf 128108474425509) (lf 8560280156475442823248) (lf 128108474425509) (lf 128108474425509)) (lf 3260747) (lf 1080966177230372916))) (node (node (node (lf 11342520455) (lf 9371954913417183887446) (lf 11342520455) (lf 11342520455)) (node (lf 9298023808193998979228) (lf 127552879132686) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1085498367919587536) (lf 8265096191712208519192)) (node (node (lf 14832345243) (lf 1044933529370951694) (lf 14832345243) (lf 14832345243)) (node (lf 1630351) (lf 108864268189756) (lf 1630351) (lf 1630351)) (lf 114852675792889672658288700) (lf 1080956280149180446)) (node (node (lf 3825541157) (lf 8559919828922833928200) (lf 3825541157) (lf 3825541157)) (node (lf 139103322218709) (lf 8707863092075386617892) (lf 139103322218709) (lf 139103322218709)) (lf 3375389) (lf 109964049088576)) (node (node (lf 2023609) (lf 8707502790911056789516) (lf 2023609) (lf 2023609)) (lf 61029942616135) (lf 3514795) (lf 8486511182484352008250)))) (node (node (node (node (lf 286739) (lf 8486511185782886891584) (lf 286739) (lf 286739)) (node (lf 12953526453) (lf 7305649320498383061004) (lf 12953526453) (lf 12953526453)) (lf 132506789404841) (lf 3391859)) (node (node (lf 1171593) (lf 1144052859924365436) (lf 1171593) (lf 1171593)) (node (lf 12953575613) (lf 8781496933888400261134) (lf 12953575613) (lf 12953575613)) (lf 8121131061) (lf 837764099160358940)) (node (node (lf 1581213) (lf 1112503468176310308) (lf 1581213) (lf 1581213)) (node (lf 6107603027) (lf 122059750096976) (lf 6107603027) (lf 6107603027)) (lf 1148555360443678942) (lf 7084333443002902364200)) (node (node (lf 130304812884133) (lf 122054918258696) (lf 130304812884133) (lf 130304812884133)) (node (lf 53332690051153) (lf 8781587035567761784900) (lf 53332690051153) (lf 53332690051153)) (lf 3391797) (lf 1135030262943416416))) (node (node (node (lf 4630618117) (lf 1035945575461994582) (lf 4630618117) (lf 4630618117)) (node (lf 1548349) (lf 8117459182130410602508) (lf 1548349) (lf 1548349)) (lf 200118431989860) (lf 131952670171176)) (node (node (lf 14429642887) (lf 1044933528968298504) (lf 14429642887) (lf 14429642887)) (node (lf 1468220762288046086) (lf 8117504219226196017166) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 1040503) (lf 8264979100320919928860)) (node (node (lf 125905424130211) (lf 1112503470458011718) (lf 125905424130211) (lf 125905424130211)) (node (lf 6376054855) (lf 7305649328194964455450) (lf 6376054855) (lf 6376054855)) (lf 3227907) (lf 1026930677478359080)) (node (node (lf 130854635823246) (lf 8560136001704948105224) (lf 130854635823246) (lf 130854635823246)) (node (lf 126459139874978) (lf 8707854103567829532742) (lf 126459139874978) (lf 126459139874978)) (lf 3547567) (lf 1035937877135769646))) (node (node (node (lf 9597689991) (lf 139654084493438) (lf 9597689991) (lf 9597689991)) (node (lf 139100906021037) (lf 8781650055176219508748) (lf 139100906021037) (lf 139100906021037)) (lf 1648386740300070958) (lf 9297969744653746339864)) (node (node (lf 102265051635858) (lf 135799082319884) (lf 102265051635858) (lf 102265051635858)) (node (lf 8560226109437932765320) (lf 120956614574106) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389615707) (lf 9298167905236374257692)) (node (node (lf 8412526040113556504708) (lf 127555362357352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1549304248956272724) (lf 8781532974780047196196) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3326221) (lf 109962841129006)) (node (node (lf 11363716799950966136882) (lf 8781650052977196253192) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 130307766132933) (lf 8781650092559614853200) (lf 130307766132933) (lf 130307766132933)) (lf 3244369) (lf 1144024268595511348))) (node (node (node (lf 13490135177) (lf 1080989269927690336) (lf 13490135177) (lf 13490135177)) (node (lf 4228341791) (lf 6936669404126758780942) (lf 4228341791) (lf 4228341791)) (lf 1007715) (lf 9150548914451132366872)) (node (node (lf 14832607389) (lf 12013830180) (lf 14832607389) (lf 14832607389)) (node (lf 1071978771065127054) (lf 127555966140476) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 139105067049149) (lf 900822190659158046)) (node (node (lf 7046766601) (lf 6051171642093026263048) (lf 7046766601) (lf 7046766601)) (node (lf 123160135106716) (lf 8117450201319434911804) (lf 123160135106716) (lf 123160135106716)) (lf 3440927) (lf 1116998272247857216)) (node (node (lf 1564839) (lf 90169349013516) (lf 1564839) (lf 1564839)) (lf 131407277777123) (lf 3408231) (lf 9150620990736868098106)))) (node (node (node (node (lf 1106053) (lf 9371954901322555981888) (lf 1106053) (lf 1106053)) (node (lf 12953526441) (lf 7231970430594467725324) (lf 12953526441) (lf 12953526441)) (lf 136905372803241) (lf 3408249)) (node (node (lf 1712269) (lf 630578722608611336) (lf 1712269) (lf 1712269)) (node (lf 581699) (lf 8191237152325639897102) (lf 581699) (lf 581699)) (lf 7852564533) (lf 131952939335708)) (node (node (lf 1843393) (lf 1071960077420576828) (lf 1843393) (lf 1843393)) (node (lf 14430134419) (lf 13959692368) (lf 14430134419) (lf 14430134419)) (lf 9408965512754617893054) (lf 8486285992607378423848)) (node (node (lf 129754989961380) (lf 9127854088) (lf 129754989961380) (lf 129754989961380)) (node (lf 70925010329681) (lf 990899678751719492) (lf 70925010329681) (lf 70925010329681)) (lf 3522869) (lf 136355549380728))) (node (node (node (lf 13221568645) (lf 1117015866312949856) (lf 13221568645) (lf 13221568645)) (node (lf 33539064504349) (lf 8781541968785162420236) (lf 33539064504349) (lf 33539064504349)) (lf 132507057823917) (lf 1080949682676662296)) (node (node (lf 101165338640520) (lf 98415418540040) (lf 101165338640520) (lf 101165338640520)) (node (lf 118210990497927) (lf 8781587005880947834894) (lf 118210990497927) (lf 118210990497927)) (lf 2023655) (lf 8265006121918684200988)) (node (node (lf 95119098552453) (lf 1062958375723958342) (lf 95119098552453) (lf 95119098552453)) (node (lf 1108007568553853078) (lf 7305793443383040573466) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3547567) (lf 1144024267790204968)) (node (node (lf 20401618990) (lf 8781532959386884407304) (lf 20401618990) (lf 20401618990)) (node (lf 59930430971941) (lf 8707863110767084290118) (lf 59930430971941) (lf 59930430971941)) (lf 3293509) (lf 8265096203806836424750))) (node (node (node (lf 13355835527) (lf 1080981572540874836) (lf 13355835527) (lf 13355835527)) (node (lf 139101174472877) (lf 84671925010446) (lf 139101174472877) (lf 139101174472877)) (lf 140203907735727) (lf 9297996766251510611992)) (node (node (lf 51129237069837) (lf 846775145766289422) (lf 51129237069837) (lf 51129237069837)) (node (lf 876635) (lf 107763145932836) (lf 876635) (lf 876635)) (lf 17114833147) (lf 9150620974244193681436)) (node (node (lf 6912598055) (lf 130853897240686) (lf 6912598055) (lf 6912598055)) (node (lf 1810525) (lf 8191246171619522560036) (lf 1810525) (lf 1810525)) (lf 3260687) (lf 1144009974407479342)) (node (node (lf 1098981675520925874) (lf 78074720927756) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134706081079461) (lf 8781713142954398154832) (lf 134706081079461) (lf 134706081079461)) (lf 3227993) (lf 1117024661063794740))) (node (node (node (lf 17985282052) (lf 1135039062526099552) (lf 17985282052) (lf 17985282052)) (node (lf 12953575599) (lf 7231862345302922264590) (lf 12953575599) (lf 12953575599)) (lf 2007251) (lf 9298194924635115274264)) (node (node (lf 10551816850382935736334) (lf 13959299123) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2752593) (lf 114362363281476) (lf 2752593) (lf 2752593)) (lf 139104127525053) (lf 8265105202209998159902)) (node (node (lf 128104447385737) (lf 8190993954647226564616) (lf 128104447385737) (lf 128104447385737)) (node (lf 1826911) (lf 8560181066288524214332) (lf 1826911) (lf 1826911)) (lf 3326245) (lf 123158725492832)) (node (node (lf 2023591) (lf 114358605185036) (lf 2023591) (lf 2023591)) (lf 9076870067985174806694) (lf 3178861) (lf 1008916280579457088)))) (node (node (node (node (lf 1335431) (lf 1135039060378615872) (lf 1335431) (lf 1335431)) (node (lf 9150449853405299277976) (lf 7305793435686459179020) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7449976939) (lf 3219847)) (node (node (lf 14161207443) (lf 9127780360) (lf 14161207443) (lf 14161207443)) (node (lf 1459221259480481796) (lf 882783600880680974) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712114357) (lf 7084360458003596869660)) (node (node (lf 811043) (lf 936856486645727300) (lf 811043) (lf 811043)) (node (lf 6241820741) (lf 14764998748) (lf 6241820741) (lf 6241820741)) (lf 70927023808609) (lf 8412526037910170271784)) (node (node (lf 516143) (lf 7305649318299359805448) (lf 516143) (lf 516143)) (node (lf 8657838161) (lf 8117504250012521594950) (lf 8657838161) (lf 8657838161)) (lf 3522871) (lf 1144050656337707128))) (node (node (node (lf 1105927) (lf 131956697792612) (lf 1105927) (lf 1105927)) (node (lf 68723839311925) (lf 8560226075896518934540) (lf 68723839311925) (lf 68723839311925)) (lf 131957302001836) (lf 9297870665461944008728)) (node (node (lf 10404368998033204142098) (lf 882803942651101196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 128106595147973) (lf 8781641049076476379150) (lf 128106595147973) (lf 128106595147973)) (lf 113643749955258445950943288) (lf 9371810766343270563868)) (node (node (lf 99517413499013) (lf 1062963873282097232) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839167513) (lf 882790197950447642) (lf 5839167513) (lf 5839167513)) (lf 3227913) (lf 9298167911833444024360)) (node (node (lf 483379) (lf 8707754990291166740488) (lf 483379) (lf 483379)) (node (lf 59930162274341) (lf 1044943973791891526) (lf 59930162274341) (lf 59930162274341)) (lf 3260743) (lf 1117024660661141550))) (node (node (node (lf 1188963496369373188) (lf 1117024663211278420) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 139100905971869) (lf 108861181181966) (lf 139100905971869) (lf 139100905971869)) (lf 132507192107241) (lf 1008916277895102488)) (node (node (lf 1279072875734867994) (lf 891811142040076302) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1958097) (lf 122056797306916) (lf 1958097) (lf 1958097)) (lf 70926889492573) (lf 1144046257217454108)) (node (node (lf 15503515783) (lf 7231754255613330292744) (lf 15503515783) (lf 15503515783)) (node (lf 12839492374438441861204) (lf 8191291207615796346916) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3408153) (lf 1008905284121002036)) (node (node (lf 1515699) (lf 7674485122781442850828) (lf 1515699) (lf 1515699)) (node (lf 9003074085041039229092) (lf 999920072146010204) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162463) (lf 8265006138411358617658))) (node (node (node (lf 11611119757) (lf 9372081019704308629600) (lf 11611119757) (lf 11611119757)) (node (lf 17114325179) (lf 8191093037137563779086) (lf 17114325179) (lf 17114325179)) (lf 2056419) (lf 9150296715071022415900)) (node (node (lf 14966579355) (lf 14899634270) (lf 14966579355) (lf 14966579355)) (node (lf 15101206729) (lf 130855037943876) (lf 15101206729) (lf 15101206729)) (lf 1139548160517701820) (lf 9150611968144450551838)) (node (node (lf 1044928033423917192) (lf 639585922467348488) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12913288357932669026390) (lf 8117459212916736180292) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3309867) (lf 136352865026168)) (node (node (lf 3825639449) (lf 129751768203276) (lf 3825639449) (lf 3825639449)) (lf 66527500754985) (lf 3309933) (lf 1117002671636545600))))) (node (node (node (node (node (lf 155655) (lf 8486466149786613104704) (lf 155655) (lf 155655)) (node (lf 3825541145) (lf 8191048000041778364428) (lf 3825541145) (lf 3825541145)) (lf 136904835916005) (lf 3309935)) (node (node (lf 148437157003279) (lf 1135039062928752742) (lf 148437157003279) (lf 148437157003279)) (node (lf 8657575997) (lf 7305757407988951777294) (lf 8657575997) (lf 8657575997)) (lf 9224480056518695862450) (lf 1080956280014962716)) (node (node (lf 15101075615) (lf 882803944261713956) (lf 15101075615) (lf 15101075615)) (node (lf 132506252353737) (lf 130855172161606) (lf 132506252353737) (lf 132506252353737)) (lf 70927023595583) (lf 109962706878504)) (node (node (lf 163834346553390) (lf 108860778528776) (lf 163834346553390) (lf 163834346553390)) (node (lf 1144037465621446814) (lf 891820486949388356) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3309873) (lf 1035951071141085280))) (node (node (node (lf 2483101701) (lf 131955624050772) (lf 2483101701) (lf 2483101701)) (node (lf 855787295844221082) (lf 8781532961585907662860) (lf 855787295844221082) (lf 855787295844221082)) (lf 1007723) (lf 3383707)) (node (node (lf 14429659287) (lf 936847137911209992) (lf 14429659287) (lf 14429659287)) (node (lf 1026937276696404100) (lf 8707754993589701623822) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16443547829) (lf 9150395794262824747036)) (node (node (lf 10773132748219717271556) (lf 107764153057348) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 134155184283858) (lf 15570305128) (lf 134155184283858) (lf 134155184283858)) (lf 70926889394241) (lf 9150422822457658785832)) (node (node (lf 104465350049934) (lf 7231970428395444469768) (lf 104465350049934) (lf 104465350049934)) (node (lf 15504023779) (lf 936857582734803014) (lf 15504023779) (lf 15504023779)) (lf 3375425) (lf 954873083842953262))) (node (node (node (lf 1543626759) (lf 1144040762612105318) (lf 1543626759) (lf 1543626759)) (node (lf 103916399665325) (lf 8781641047976964751372) (lf 103916399665325) (lf 103916399665325)) (lf 1648386740300103782) (lf 1116987275789402136)) (node (node (lf 837756402579759250) (lf 1062947927746248716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 128106595131529) (lf 107762474844186) (lf 128106595131529) (lf 128106595131529)) (lf 136905708339384) (lf 8486511165991677591580)) (node (node (lf 8412526040113757855906) (lf 1062977067421630568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6510256153) (lf 7305793448880598712356) (lf 6510256153) (lf 6510256153)) (lf 3244301) (lf 1117024660258488360)) (node (node (lf 1466531) (lf 936823497874341896) (lf 1466531) (lf 1466531)) (node (lf 130307497681093) (lf 8707854109065387671632) (lf 130307497681093) (lf 130307497681093)) (lf 3342667) (lf 9150422829054728552500))) (node (node (node (lf 13490004103) (lf 1117024663345496150) (lf 13490004103) (lf 13490004103)) (node (lf 4362592303) (lf 129751902421006) (lf 4362592303) (lf 4362592303)) (lf 132507124990160) (lf 9150539907251877609496)) (node (node (lf 121506572230797) (lf 1062947927880466446) (lf 121506572230797) (lf 121506572230797)) (node (lf 1958111) (lf 114361826410556) (lf 1958111) (lf 1958111)) (lf 114852565098911132447113276) (lf 1008900885134966814)) (node (node (lf 2751766537) (lf 8707493781512778776584) (lf 2751766537) (lf 2751766537)) (node (lf 139103322218653) (lf 8781650068370359042084) (lf 139103322218653) (lf 139103322218653)) (lf 3391773) (lf 1008911881190768704)) (node (node (lf 1564851) (lf 8781289767206029213708) (lf 1564851) (lf 1564851)) (lf 108203214782563847118798886) (lf 3391845) (lf 1080987068354265146)))) (node (node (node (node (lf 548883) (lf 1080987068756918336) (lf 548883) (lf 548883)) (node (lf 12416622761) (lf 7674584201973245181964) (lf 12416622761) (lf 12416622761)) (lf 132506789388457) (lf 3473779)) (node (node (lf 1712271) (lf 98415686901772) (lf 1712271) (lf 1712271)) (node (lf 12953559225) (lf 7305793436785970806798) (lf 12953559225) (lf 12953559225)) (lf 8389566565) (lf 864785696924631068)) (node (node (lf 1843357) (lf 1062947929356861476) (lf 1843357) (lf 1843357)) (node (lf 6107619411) (lf 127557308317776) (lf 6107619411) (lf 6107619411)) (lf 1148555360443678910) (lf 900815594260381736)) (node (node (lf 130303739076749) (lf 127552476479496) (lf 130303739076749) (lf 130303739076749)) (node (lf 70925010329693) (lf 936856483223175236) (lf 70925010329693) (lf 70925010329693)) (lf 3424565) (lf 1144037462198173792))) (node (node (node (lf 4630814725) (lf 1117010368754810966) (lf 4630814725) (lf 4630814725)) (node (lf 35738222026805) (lf 8191246158425383026700) (lf 35738222026805) (lf 35738222026805)) (lf 200119438647402) (lf 6862891440528599253016)) (node (node (lf 1261038683667218440) (lf 1112516660436992008) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1468229558381068294) (lf 8191291195521168441358) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 974951) (lf 9150422815860589019164)) (node (node (lf 99517413499043) (lf 1112510067527876678) (lf 99517413499043) (lf 99517413499043)) (node (lf 1108007568553951430) (lf 7674584209669826576410) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3252619) (lf 1035937876733116456)) (node (node (lf 1071961176664227982) (lf 8781496930589865377800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1876069) (lf 8781641079862801956934) (lf 1876069) (lf 1876069)) (lf 3178821) (lf 131954818531374))) (node (node (node (lf 10134560903) (lf 1144050658216755320) (lf 10134560903) (lf 10134560903)) (node (lf 106115557138605) (lf 999876091680899084) (lf 106115557138605) (lf 106115557138605)) (lf 140203907735783) (lf 8264979098121896673304)) (node (node (lf 102265185853586) (lf 9529876494) (lf 102265185853586) (lf 102265185853586)) (node (lf 1044945627757707400) (lf 130852219371546) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8389615675) (lf 9371954881531346681884)) (node (node (lf 8412526040113757855876) (lf 1071986465699643500) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6376104027) (lf 882795695508586532) (lf 6376104027) (lf 6376104027)) (lf 3162383) (lf 1008901985586118702)) (node (node (lf 103916265447589) (lf 999873892657643528) (lf 103916265447589) (lf 103916265447589)) (node (lf 130307766132901) (lf 999913475076243536) (lf 130307766132901) (lf 130307766132901)) (lf 3260753) (lf 1080987067951611956))) (node (node (node (lf 13490266249) (lf 1080990369439334496) (lf 13490266249) (lf 13490266249)) (node (lf 4228243487) (lf 7231817309306648477710) (lf 4228243487) (lf 4228243487)) (lf 111830139851395718072385586) (lf 8486511163792654336024)) (node (node (lf 121508719730829) (lf 13154803780) (lf 121508719730829) (lf 121508719730829)) (node (lf 1712209) (lf 129754989428796) (lf 1712209) (lf 1712209)) (lf 139104664527069) (lf 8264979101420431556638)) (node (node (lf 92919941079177) (lf 6936615357632695353352) (lf 92919941079177) (lf 92919941079177)) (node (lf 138553499295900) (lf 8560172059089269456956) (lf 138553499295900) (lf 138553499295900)) (lf 3490079) (lf 1135012670757371968)) (node (node (lf 1564823) (lf 103363488743436) (lf 1564823) (lf 1564823)) (lf 9076870068535266394310) (lf 3457383) (lf 1117024661466447930)))) (node (node (node (node (lf 1204357) (lf 1080989267780206656) (lf 1204357) (lf 1204357)) (node (lf 16711688377) (lf 7305757406889440149516) (lf 16711688377) (lf 16711688377)) (lf 9150666052579048063144) (lf 3449251)) (node (node (lf 1712265) (lf 806222407751811080) (lf 1712265) (lf 1712265)) (node (lf 1613893) (lf 8560172033800502018062) (lf 1613893) (lf 1613893)) (lf 16980582645) (lf 6862972507520915324956)) (node (node (lf 1008911880251736216) (lf 891820490371940420) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 117661972979858) (lf 127558113624156) (lf 117661972979858) (lf 117661972979858)) (lf 70927023841401) (lf 1080959579355201576)) (node (node (lf 129753983254668) (lf 7305604282303086018568) (lf 129753983254668) (lf 129753983254668)) (node (lf 6510321745) (lf 8781650085962545086532) (lf 6510321745) (lf 6510321745)) (lf 3359031) (lf 138554572636284))) (node (node (node (lf 11074117765) (lf 1135030264822464608) (lf 11074117765) (lf 11074117765)) (node (lf 68723570860085) (lf 891789700623810572) (lf 68723570860085) (lf 68723570860085)) (lf 139104396091565) (lf 9150287705672744402968)) (node (node (lf 1269787) (lf 806222408020246540) (lf 1269787) (lf 1269787)) (node (lf 15503909063) (lf 936826796409225230) (lf 15503909063) (lf 15503909063)) (lf 2023639) (lf 1080969474154692636)) (node (node (lf 125905692598437) (lf 135802974634054) (lf 125905692598437) (lf 125905692598437)) (node (lf 9076798001593970114710) (lf 7674728324857902694426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707) (lf 8412679160297501147176)) (node (node (lf 20401618984) (lf 882780302345797640) (lf 20401618984) (lf 20401618984)) (node (lf 57731139018789) (lf 8781650087062056714310) (lf 57731139018789) (lf 57731139018789)) (lf 3342661) (lf 8486511175887282241582))) (node (node (node (lf 7305658333200028598407) (lf 9150548947436481200212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 139101174472861) (lf 90169483231246) (lf 139101174472861) (lf 139101174472861)) (lf 16175194287) (lf 8486367048604578218008)) (node (node (lf 51131384569883) (lf 882783596854009870) (lf 51131384569883) (lf 51131384569883)) (node (lf 181426532859970) (lf 108862657576996) (lf 181426532859970) (lf 181426532859970)) (lf 16980598971) (lf 9298194926834138529820)) (node (node (lf 11745435815) (lf 5239505895649074839560) (lf 11745435815) (lf 11745435815)) (node (lf 68725718605853) (lf 8707755005684329529380) (lf 68725718605853) (lf 68725718605853)) (lf 3293455) (lf 837768498280611892)) (node (node (lf 1098979476296319140) (lf 6051171644292049518604) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 130307497435301) (lf 1062963869859545168) (lf 130307497435301) (lf 130307497435301)) (lf 3195229) (lf 1135039059573309492))) (node (node (node (lf 17985404941) (lf 1144046261780856928) (lf 17985404941) (lf 17985404941)) (node (lf 17114341567) (lf 7305649321597894688782) (lf 17114341567) (lf 17114341567)) (lf 2007219) (lf 1117024659184746520)) (node (node (lf 10551960982613777399830) (lf 13960110160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 22549364817) (lf 120959433146436) (lf 22549364817) (lf 22549364817)) (lf 1139548161054703836) (lf 8486511167091189219358)) (node (node (lf 128105521160329) (lf 8559928836122088685576) (lf 128105521160329) (lf 128105521160329)) (node (lf 53332690034719) (lf 8781541995173441486908) (lf 53332690034719) (lf 53332690034719)) (lf 3162411) (lf 125357748748388)) (node (node (lf 2023575) (lf 120955675049996) (lf 2023575) (lf 2023575)) (lf 1908841) (lf 3195245) (lf 1026930679088971840)))) (node (node (node (node (lf 1335443) (lf 1144046259633373248) (lf 1335443) (lf 1335443)) (node (lf 1531963) (lf 7674728317161321299980) (lf 1531963) (lf 1531963)) (lf 893035) (lf 3375485)) (node (node (lf 14161240211) (lf 806234502379896840) (lf 14161240211) (lf 14161240211)) (node (lf 125908377215173) (lf 7674737325460087685134) (lf 125908377215173) (lf 125908377215173)) (lf 16980549861) (lf 900818891990007836)) (node (node (lf 11208532131) (lf 936856482619195460) (lf 11208532131) (lf 11208532131)) (node (lf 121510330785989) (lf 127558247841886) (lf 121510330785989) (lf 121510330785989)) (lf 70927023808577) (lf 8486313014205142695976)) (node (node (lf 385039) (lf 7674584199774221926408) (lf 385039) (lf 385039)) (node (lf 15101321437) (lf 8191291226307494019142) (lf 15101321437) (lf 15101321437)) (lf 3359035) (lf 1144052855360962684))) (node (node (node (lf 1006706695) (lf 1117018065336205412) (lf 1006706695) (lf 1006706695)) (node (lf 68723839311901) (lf 8707800028486463782924) (lf 68723839311901) (lf 68723839311901)) (lf 138554573168812) (lf 1080956279746527256)) (node (node (lf 10404369013426366930962) (lf 891811141905858572) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 110514274869385) (lf 8781650056275731136526) (lf 110514274869385) (lf 110514274869385)) (lf 136905708437736) (lf 1135017067730141212)) (node (node (lf 125906229502117) (lf 1071971068510322768) (lf 125906229502117) (lf 125906229502117)) (node (lf 8120967255) (lf 8560181047596826542106) (lf 8120967255) (lf 8120967255)) (lf 3293449) (lf 9371954888128416448552)) (node (node (lf 417827) (lf 8781541966586139164680) (lf 417827) (lf 417827)) (node (lf 107598678076773038304280612) (lf 1062958372301406278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511) (lf 1135039059170656302))) (node (node (node (lf 1188972292462395396) (lf 1144046260975550548) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 139100905906333) (lf 114358739402766) (lf 139100905906333) (lf 139100905906333)) (lf 132507192107217) (lf 1117002668952191000)) (node (node (lf 1279072875734867980) (lf 936847138313863182) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1712271) (lf 127554355527716) (lf 1712271) (lf 1712271)) (lf 70926889492541) (lf 9298275991627431346204)) (node (node (lf 8486285992611741450374) (lf 7305541231908302716936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12839366271999406669852) (lf 8707800041680603316260) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3490073) (lf 1135006073687605300)) (node (node (lf 1564857) (lf 8117206980551277395980) (lf 1564857) (lf 1564857)) (lf 8707908163813707907236) (lf 3211615) (lf 1080969476167958586))) (node (node (node (lf 94568470126724) (lf 1080990369707769956) (lf 94568470126724) (lf 94568470126724)) (node (lf 17114325167) (lf 8560027918612425900046) (lf 17114325167) (lf 17114325167)) (lf 2056403) (lf 6862945485923151052828)) (node (node (lf 1302681) (lf 15570722920) (lf 1302681) (lf 1302681)) (node (lf 1712329) (lf 114362497499206) (lf 1712329) (lf 1712329)) (lf 1139544861982818492) (lf 1117024659587399710)) (node (node (lf 1044936279962468488) (lf 84671522357256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12913153249393756520478) (lf 8191246189211708604484) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3326251) (lf 1008922876307046484)) (node (node (lf 8120639541) (lf 130851279847436) (lf 8120639541) (lf 8120639541)) (lf 66527500738601) (lf 3342701) (lf 1135017070146060352))))))
set_option maxRecDepth 524288 in
private def p18919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb61f683ac8c3b00fc042461b80ea00040424617883e18460cf8186817b136413e8228800f03cc05e80070105183e20e81a30895183602582ac8c1700fc2a1860597d60212300c08500120612053c311014d060625981808bcb0d2c33144bd895e2f7a1f4c4af07d10fae25783ea87cf12bc1f3429b85260a6a14cc29305310a76149829c895712ac25e4509895a1422158c29505610abe14a82ae839706ec0e542ad852a0ab22d2c1c5191514b630b852c8aff16942bf45758b4a15d22acc5a50ab1166e30e859a8ae318742b845698bca15a22f4c60b0bd1179e310860c8bbb18842f345678c42159a2b5c6270ad51756302862a8027184400945c58c2217522ddc6110b75166630d85988b87186c30045c18c361772237c60f08dd0b5e2e282d68b37170c16b45998b820b5a0edc59b03b514b62cc81da802714b40094c3f806a0a92614c4b118a1309625a8c3e89330c546334407880e1262609c4b5185119a6258866897c312c460944c78962131a286c4b30a1908ae0e2822a8a2b12cc28a450f8966143a260c4b1098112fe25884be8a2712cc28940a1839202820eac1c303a90fce25a83f287eb12d41fa43ef896a0fba1f8c4b507e1181e25b8be0865f12dc1974337896e0cda198c4b706610cd625b833488f711ec6384411882230922f0c6050bc10f6601d832107b20aa22f1c5e30c0d329e16882a498df14142254ad3809e01440fc45ad867a01722a0c5a50a8115362a685a50ba60bd20a7c02b15a5051e0228c6e8033053c00c81468a5f00b4297417782ee07e22cec1db0b5a16722b1c61d0ac532960198175029d328e29d85458c3a151264bc03b05492d0e0128c96940f2d0c52280d7140d2d0e06980d916853286271842e993f302c0da4c9d83321e5a64dc9f501b22c2a2c4c5a50b1132661d78402992f05b45fb460d8c1a11ba64ac01d0291324e00e81448adf17942b74c9189be2c52647c3af085932361af85f78bae172a031c5f70c3a172a030c063000201822fccc05076617e2114c1c50451312e25b8c4a9917135c1144c89871e0d82643c2150521321660485f4990716942a64c818b0606d22bbc5770c3616022ebc61d0bad0cce25b833298ff0e6c17d4c7d80720f441524c7b873a0bea63cc02500e931de17d8c75836e31ce2c385d098e307a424283f098df009402f4c6d82d230425eecbdd00e931ae0e481c700412f765f2842e979300945e44bcf89b610ba5e4c16d181d161e2f1858697872f0c5e48391072e2f725e4cbc317920e2c5e74bc387260e741cc8bc28bfb178c2fe4c6980760a9a633c0a90661165e259827d0b2d1446259851098cb093426b84f898c7070c10881d4844f0714113454f8a9e186c29c4c61873e0dba62fc03f00ea151430e853b00b9171e2e382d698bb16c42e54c5b805a316603a8c5785e6167e2a685a50ba5089e13d8226898712c426145658b3e189c2b280dc8a7b184429e4c558aa2314e30e85f697e712c45f946478c8e0732628c21b17e5088e0de80b90445313e0de82228c4b169c31386248ccf12c433340bd86a603cc05e4c4d8aa216c630e85b08bf317e414e4c4b86220cca624c29300ea0a6c623c54d0b4a16da622c5bb0c22154a2c7c6170b1d310e313859e988303545634c3f82b20fca320c27502ad086625882190c8130f625886408adb06f413680b90956082c051856c82af055c0d34c3b88fe13ea60ac2150b2b09dc148456d81ee076c60a856c8a6b14d42ca41cd8376073261cc4b309aa143261bc1c304a2083425181d4986b10dc27e4c33893e13ea0ecc1c303b130c626a84f8985f070c10681d495d310d40a54ac5958a03545744c2d894613ea2d5c5350b5517be30585ee893312c424c8c2903c21302615c4b1093a084c260455d8b1a1572614c3a707e5191e2d4858d8c4216322cbc4d90a2114de29b859703b5190624b84c08abf129c0eb45338a66157a0e9c1c303a5075e0e181d6835b107c21741ab835607b40d644ff8c8e0d1432041d18386074227ec4ff08e213f2613c1c509ae08aa612c4b10932199a611c1c5044d131625884c4984312d40ad83ab07e10f86238847f064d0f7e1ef847307c1307e18e8a60898b086424d84c48f1f206c444851b111517ce3b3851f0f1d14c629885f2983b301460385f98bf216ce30885b2983708540bf8c1983da0a42263c217098d305e01c82a4982b185c2cc45f1896208642634181830207bc28943298bee18742f84325864a11d4194466d88e211fc191418189660cc423f850c82fb05f40f081808ccf086426246658cca199c33683390ce519a610d84c68ccb198c334833b0cc9198e19f83450cc5304e24c84be982300ac607c075181b06cc605c5450c3a160a604c61b0aed301e14983b300520a72297c0750a8e14bc2d9829c980b0ecc21645d98c0a1762601c293077a00bc14e45b5804e05ac02f457d8a6215f22b9c5b50bc615ca2bcc61d0af130060258bff834602125fec08517cf2f9c2bc4bfb805e2fe60b38bf7808a017a5fac425034206125f9c497098516e630d85b897e3107c2164bef8aee186c2a14bed809602125f5c61b0a9d2fa605881f88ac3186c2b04be78c3a15425f2c5fd0bc6152a5f1c12d02760082053c0a706660b845f04885910a0fec3a34be1814e0cc25efc3a507cd04ae09581350041) (ReplayFast.packedGroup 6 0xfc0138daf9b56017a6d6c1671b1136ae29c8d0797d633922dbcd070b6d36a6188832e9b4f0d3c2cc4cc9849a33226d2c2e105ce0fba272c4cf09c9122e24a81cc8413122c1ff82090955124624881cc9b47128c0e94bf3842e2fca676c497097d163e2c781cc8a13133c627427f84fe144a265c51b099614223b0c3e10ec130be67686628a5b011c024852c895312a461742b589ea10fa056c0ad056a312a2cac2170b29368662286209a27344c0da4d9f98e606d2684c34f1a1108060d98201036903be0778d9289e704645fa404389e6121a020c0410085015602a80209b2f31440d18d969b3b33942b0cbeb0ac1366e0cf8d9999ca365e68981b29b2700dc6c94d95833e06ca6c9c18b00fd061e21281869b23150417d4d87808a361a6c7c425023211246c581848c4f012c31045f78442109431343618bee0d826c6c27705d2144a64ac5210ff9005600a8c949b1715fc30443a7874e0fba6c4c03f1b0f0bd46c2c54100bd2fde0228bf71966188205fc22101ae02fa07cc09b01f203220e8c20f03a1360e0b7811f028936061ea83c9090d0be61c682f8854f00d415342cf85a60b64167459d837a09b42ce4d7f82a635f61d283e89af7095427e4d158052172c2e485cd0b6216e429e8d15053935e6087849c88471074211846e8c5318a42844ce79a76339a6bbc3cf031e32ea6bac41f05ee018c2164d7380520a6a6b8c2c7187d12f669984bc855f01141574d6f82ce017a6b6c3cf088535ae18e8c489ad332e42ed4d67811a29a26b2c0390551010e02185368eff1e2c1a4877e8b9f173c1794d63803e052a560c035055129fe0d181b28ec30d9425084f68eaf1d5c53a8a7f07662a023abc757076e0ef4560475795320ed454b433381de01fa198c33305c20cc2347c3310bc91a3601d82a88d171a343ab868b045e1a3a3abc68d046208d43ac46ed81e60884376468d8d1a1d5c11d876084c703b41314d61954a03cc59f405d805201726afc02d00e93576469803f113d356e04288969ab300a401389069aaf05a43a04d3d91ce237c44b8d3d11b115862e482f4800f15845f5800699cf0ecc14e482b807e012c4af465f805a339a32dc04b0109075e25481d68683196c1a0865d067e197a1a0c343068220d232dc82b0cb60d2c41746a187220be2311c6a10d5a08dc36641ff891a07fa29ac5350c4531260168c4890b7009c42bc03f00bd214e2c38d1a8ccb0ecc1da89068bcb19942f2885306820cf442d485390ae0d1c43145e5869217941a188529aab2b4c038483d8e6220f41ff88489aa710742cc4d518b960bd26a7c34f0b3535361cb82f29a9703940644d49883e06226a3c045055935161cb831d05e6350e62e829a9a83144c28681df08e2130a69fc1f307e5061e0d08186908b03ac1b644c588221314153452f852614ba145c51b04d60a2a41fc44f0a2520ee134828a8e67114c287472f90761ccc39783f90e5920ee41f83ff07fa20ea41fc84507f620fa69ecc071a7716cc2e682f4810b0bd469280849a7313542884c89869e3222653c03b194d16fe01580748803100429885be9a6f348417a4d358b3217d42174d33823605540c24d3181ca0db205dc5790a8a107c2cd807700ea02ec001818885af0b5c697c5d906b934b625884169a5730dc00c4d29879a32ea67cccad069e33e2693c31f090d34962ac85d28aeb15d42ff4ce9804e33a417a85418a82174a68acd15055d329e1eb8ca69a4704640944d218b76173268fc42d1a3b17f468dc5d105e93466012859f85ea167c03a4d1786a2166a68ac3fb17ed344e5f5858087530ea41d3802105720b8424c4d11833e2fac6048bff1a1f002467f45f9852617e200dc01b00e118ae014862a9a1b0af463e4d0b85a2305a684c32d06fd15ce2b981289a0f150402f4d05883e1662681c41f0b35338e1638ce29a03068c0434cff883e0612675c0cd19d603220ffc1ff095533f65fe866299f70f1c1e9848699f3176416b4cf798a605da19cc339055933d61e8814a99e70ef40bbc41d085905c60b88176862b0c541994cf1823e07e2677c01d029533b65f3808699d709ec2d24ce982d62fda673ccd900f133960cf8084893b063c01b807e842712741094ce3879a30fa66bccd717d933861f2882c99bf03cc0434cdd805a0edc66dc07519b3311c14e4cd78aa233562a2807499a70cb41564663884a046433145c7884a31e464185c68427084c2614cd1803e0522667c3d7192d33360b38ca39946051a665c5ed0bba0efa664c2790b492d0e6518b42998f2fec651cca318f133162a28c78810703cc0414cc397d617ba300c54b0a8615f45f5860099830afc1eb8c3e97df2fbc5fa45158bde15442a2807685630cf415844d980760f5c154427d84fa136428a4cbf874e0fc2237c3bf0bd211ba2f7c19f17d9076e2f781da86c7136c1b14cbd86220cc265dc45d0879318e2548c6297d302cc5f44cad869e32b265ccc8300f132de1db829c996b128427d4cb38b7214e2658c4dd086132be08c8184995b0e2c1af4cab894a0f72654c0530041322e26e842e98e3067c6388551010931c62bc841f033e166c00881848c2f067c5fe861698cf06142bf85c698a300fc5ff43c582420f125efc5e70bd9198e0d281848c570c7414d46278ac20d4405f800f0b3118861f282ae8c1b0cb430643c5878a)) (q (ReplayFast.packedGroup 6 0x5b46c4489b91fa22e4480889b1bee23c2480c9010112226c6ce870711d1367617a85c917d63144468490185ca24044648893116e241617a8d2518a12406480859e91fb0b8c47e49018052226a47ec8f1117237dc44d4055838e072402a48b991fa008c48088b88af703942bd490180ea15142e58c7b120922e604888b891fb23f404688d091fb024465488f11c1222e2034c9011c8a01a444d8707807e3672034c8fd00d2391c476406999c623fc0348c3f0246338c0f481dd02f605a439884350e0d391672288d09c8f333c0378e469c8b39140268e499a32226a723c1c703860f5c0a54e45811222e2152c3cd057a0a9247ec8fd006a00e4721c2ef013123f601c88b9004601d42a285cb05d21a8447e45778aee06ca720c5cb0b9215145f5861a9c7b068471e4c7398e60bea71fc3cd087538f60cf88e89c7700fc6724ca5831a0f3c652433986720bca71cc19f1909379644b8d5b833e356a5f3cbe71bc938de45981671221196e0cf865a8f8b08f411987c49c6b00e46354031806232a267ac1c7038633d2714c2bd054132a60e381c9195101360268e288d571aec11b86aa80d3019c0348c6a9c67064403f4be597ca05da6a9c00b1aa538c615e8c969c5f17f42e88d4c8c4300ac2cf45f98bf2301400086210be938b61d78d0a9ba3353c6e8437384220dca631cc631b6d0a861e682a08b7b16f42f0837c88030f940b583b508020aba715c00319fd38a601a8c6a9c4f12ec4394871873a21c2631c5bb18c530ee23f84f880c7018c0bb486b8a0a21aa3c9c31d13ed1e463c8870b07fa1e4a4a8c94f12a207e2566c47518752b1656280d301b22b32021c4ed00851ad635a86cd0a361b3a70fc5f30f15210e424884307fa1cc2709c01919a2384a6ebc29d075e11024e5c31d16151a7e11e869e9393375c4e48395139535a61ca8c5a991300b406c8d6909c23222432c32d072614144324e09805a3822690c4251a41317e624802d1c3e317a6e9cdd30539389627a84409a4300b46904e238386071c0a24e21813e121a70fc34718b52d0606c80d3168117e620e85f89c3b0fcc23e85109c37136c03c4d1b9c02178c68d4e198a2e0df270bc4dd1be10ae602982b8915f22bc45681f89c2b0e841b74ddd9bba0bd2709c2490199384606c8b1c9c1f0b541ae4e0d863a2c02704c0750096150c62d8c490b720ce266dc3af19b5350e2dc860c9a430694300c60100e9301e03a854b0a8615f45f58c0697bf13445ef45ad9a860bd21b5c5530b76183205ac1e1016901e6016836b06de0c640688078888f12b42578446823b382458882eb02390c6e26d81ac823b34842978d21011a38241d983b916260a4c4c48c79189216b42a5854306360aac2f1857d11ea23e408e45ad805a01d462485430a8e262457f85b90a7a351c02285ac9c170e7462d4e0983823482699c39118b5301620e8c0497ef039406545a584e609142d244d384aa045a1f4c16d17ed061e090802082e3242c4868170823b10945fa8ddb030e34cc2cc811d07d2134c5ef4423846606d2210c421084534860448d2113e9381e11081869c0310742244d2181123802669c6a11a42334a702c4e30861380e0d084250232319a2b9c3b70ae5380617289f31bee02344ac442b863a0e5c14986a10b9610ac6a74c638b9a1a821b9cc6303aa128c1b94dff84ea0a422c7c58f0b4137f65fa8577199537ee20e859a9a6b138c69a4df984ee144a5e7c0e7179e0dc26fbc2f50b9616c46b985cd0a7a17242dc8d47067a01726fac5b10c550eb609083ac9be7138c6f8c41d085d10ae16a85b10bae0a6614c842b06b9332e0d081b487cf0e9466583e69bdf17d40018c0919fd026e04d80209bdb070c0e3814a9bd700bc6a24de985ea31cc0d94cb78386071c23b848507b6052a62ecc5d196d379e0b9816f03f118862dc86209bcb107c6574c039a76300a6edc4251bb5378e2fe8bf09a6b107469a4de19bc210c2642c41f190937766a985c8990b37746428cae9bc306dc6efcc530b0537761de842c9bb706842244dd98b8617d2668c01719a1311e0e181c7029901e603c8c470535375e1c6839b139d15ce08c85729bab0d4c2cc457b8392071406640138026023c2bd4dd398ba0bea6e8c5cb05f1174e25181d48aff15fc2e94c5798ae01e26e7c1cf0031074e25381d29a5b12d46964c2f89ea03b463048cf805a06f2009c013119d17de14e8c5d05f115ce017857288f3035c2fb43a988f20ea225bc1a5185d029e25b80a6817f0d4405f4cb7805e32da6c1c0331b05132e13584ca9aff0fec6bf449980720a8a0ebc21103ad06fe25b8498837b06f417a4189884a06220decc5d053906260de81bf03113736072836e9b9309d40d740138026226404b857b91ea0706016859e80270a4c01681c1037e00fc009857b1b91372e1cf836c98d30f446344dc9837a06fc0cf81829b8f00e403f4dc5857e30fa112c2c5187d0176022805c81f7038c11280fb018d36860258da11801086e10d84c29b87064c65d4dc1805a3512687c5c917d6172c2bc819f180f343c67245b782da16dc6034dbf805235126dec18f0881017e002800b00bd361e01381671b0d36ee24d84be9b730b0c64bc3d1192d36de0228cd28b9f01142a185b919a50d7e1af85d90b9d36d601a82bf054536ce0138d888ae715cc14e4db182ce) (ReplayFast.packedGroup 6 0xebc29f8bf080f714dc22f804d062a07740f4817f00f600dc0dc8cb7075e38d401e80ad01122fc444b853f9a0e17d2056c16d0112238c468407b83ba07a40bf848508ee07140e182ad07ba1cb403d8e35007a16dc056890b076a16d4385871d0e4a14ec29f807d18a6161c3418431036e08d426d828304c22b9a056ce351aca02b401e82ad08ee077404484c10e0e238446987370e8616d419f8d908b6f229c0448de480f707740f4817f055a11dc24283dd0e5a0b34332870b00f631ac02a803d1a7a16dc6ad88a68b6f35642db8d8912391cb660b86650e591cbe15d8c168a6f025418a446183d20aac0ee8477098205fc24281e907e611dc0f5808b0612015c3978e3507b5117e0488315862a2344026831508be14dc46a819f120e24ec47f892b009617bc6cc855108c215142bc893d1c5601d247fc04d062a117c29b88d511fe241e0cf8069030b107c603800300022ff40c248ff9276067c636890b006632a246ac8c3116e1334034453788be0c5429b88c311261c1c45b453788be0c5402688d500d20c3c49d85371791235622f8315009a235449d85371792229a46ac04d062a07740f4817f1a32225c44788f0919f10b41d7822488bf025c22f48c580ea16fc016890688bf117c18a804d118a231c4a3830f119e239a462c1dd03d205fc46a88c51126225c478cbf10bea17fc5f58c8311db398403a48c5918a23c445b48c591da2314478cc791bc6152a476c16d11c7067c5f88ddf0365235647088d5111f0ebc0f481e703ba07ac45783b50766227c44788a291c30ebc47283b50766234c44788d891ab23fc1d783b50766235444788cf1179235645d88cf833e2f22447c03b1bd90c5618a85e788be10a403488f6897b15e46574461885201a40e381c302c205a4485803315d2051218ac04d011e11aa187c069114e117c45842ad935a07a40f381dd03d622bc0b4889e837300dc6f6404d88ba118402681b9127a0ab4044830f097a1334601848108ee23ac469841f062a0e6c47080eb01de13e463044bd88ba118402681b9055a1174230893d011212f42668896897b02240f481eb097a23ac46c8e35007a015c15e8c7d11a631ec0b380271b0912f622e8461099a24f2187c30f0bce223c1ca84bc911f133447545e791c6133668782f4897b107c18acc0305f6172c6298c8b085e137c3e888d311c203bc46a430f83d207ac1878e3505c6015a187c8d9124e24841ca87d0855b118447b41b9927a111417188f707ee06e472488bf111e224c14a804511e20bd420f85cb0b92347c62985791a0616e425e83a5035a133415685ed091e0c3c2f3404d88ba118449e804d0122023401981751bda0ebc18a82e311da14dc0cf88b7119e2362476c8ed1186237c48e802d180d23b647688bf11ba245c20f802d0c0123b647681c105ea343c45b48ed91b22fb462a8bf0809b0244171845d08c224f4476892b121632140268be711bd23b6726854d11d9393649e88bf117639345f388b69c9b047402688bc97cf067c5f385ee91db16fc4764c85927a242c48e811d190a14de0cf88de84df09bc0518536963b1fa405c86fa958b1b2456286d88a2309dc28846d5806605bc08f46d1963a0354500422384da088a272c23909c91a1634286d50da51a16368868307f21a12368c3fd07fe1b4220bc3cf082d3846099840d02f51b8629185190dc1281e1fb83f30e5d1b8e5038aea8d9f2bc4575839515cd1b3628e86e28d971b2c36685170d9d2b1629186da823f047c0a449eb958a27ac4f74da385720b8c6104d23879e106a4f5cac513d6035c4fb48859c22280236ac6d507f61a223a2c745110a2202114c273045111560ea8471045106a622a81a899b300ac62c406380c60bd2446c02919b231e243fc4bf17c2125c21d47d19a1e0bda3d1c7a30f531ea429087b2841f04cc107448b846a122a1a6c32d07260d323afc7d1045e204a10bc21709811d163af874107f21d123afc3ff07fa21fa2dbc0290b6d15d6691857517e1033618980cc8eb31d7c3b782410eb11d7e11f823b0ebd083e1078da286070c0c1d1478f8a3e1d1a280c5010f1e223440f43a9806a0ea26ffc0eb09392fe60138bf899eb00d415f805300e1266e4cd89ad82ce05b456f499b935a05a44cd45018a02393265ec51f1bfd21161cf8844862b00ec67a40ab815632f2054c0a9062924f6034893c9cc717243504387817a0e1a730c00119c9323617b83191919397e1e88dc498bb317417a4d6f804e35ba152c0390549216e0b3885a810b068c0424e5d89060f7272dc18f087937d66288df50aa139660d18c6c9caf120c2398326997b0e0c65e4ce799ce00040424e5589762122729c0d5159139461f28e009883310457b4d619ac22eca727c79313e139363c78e4d111b147c4464e4d8a2e2072446c525111937fe28b851d102532ae10a8dfe8753371415f8053075232aa725c3af1ac9391e6b28dc708720dc2603c19f180d39160c883329c132fac5ff4df78b0e06d26d7c0fd1a9532ae6e28cab1b690eae0ad83ab07e502d60f980b49a2b011468a82f499f733ec6e24d9d97fe349669282fa99df00cc67780709a6f0f5c01d814891e334dc15740bb8a8a01d400280ba91df059c478489b81d21272034c89b00d223ba480c2f50b96167c2bc88fd80062fd2478c03f1b5d15ce0b485729173))) (q (q (ReplayFast.packedGroup 6 0xa40de4415847e06b2191c4a106450df60f681df02fd09b601684f519b610ea07bc26d189e03dc2b785a286571414637844d05aa0f8c1be832b05710b5e1a782d686bf0e341a7835e881b014c1608070881706840d9440182ce365a1f4c57f05e90f6e267822287671ebc13f884c863712ec3a3430787ca06846c742bb869e32b411f835c855b15dc279426b807e215c2a78bfe844f34bc2fd4087834617d42ff85fd010e170c2c485d10c1e06d429082f684370b1c64b41eb883e32820f4cd1d1be1079e47e807483bb081441d41c78936086a0e1c25d1859030e061822683730c4419840c5862603140504135987210fa056c49d07ae13641b48dbc81270c64725408b821a207203dc60b18f1015e01283e8809b31bc6ec8e16806300c404780ac806307a40f3804d035e02b423b81dd03d600c404583f71c7a01ec02b81c312a1015e03d804d015a00c4045805705b206e471e83f703d2079c0d7847703ba024c6d08935117e13042068d21058a245a049c0ad0126015a03dc04d015a01ec045805705b206e471e81c7012610a41fb848508ee09ac60282ad07b6245c22f83e502690ab620e88ce84d717d42ff85c31c12320c728800100ea22fa0e3c1e903ce06bc0e3845f075e024c47888c8838f10a41fb848508ee0f744888169076a1c4a0dcc0ad0062015c16c808b00f607a40f3804d035e237471e804d11d20f9438a875102d2234c22f83af086a239c7288cf70c05015e018808b07ee01ec0f481e7009a06bc056848108ee077402b81b911ce225c0b6850f098223ac71e871b081a1c64183851d0e2106e602b803101160fdc0f481e7009a06bc056847703ba07ac0e3816d007e01544a884c11c7a06e20e3c0570062022c1fb81e903ce01340d780ad08ee077445988b10346070e26081b98612103202bc08b07ee01ec02680570372070c459888f1126071620e842d0bea17fc5f58c8317fe000403a41c382da00fc02a88c91c7a2f220dcc8e9112e238445b8be518f1015e04583f7009a10a403d81e903ce06bc056848508ee07ac0e181b9006e0ebc1ed8e3d1c4638d40c5803d00ae0aec0e2889702da1c3a0e2c1c51166228468886170bea16042118430838b05b46cc41c387ee013415681c3038a0ed44888d5d00a90716026842907ee11dc24283dd055a38f438941c388520fdc23b848507ba23a444b88d3083a100460e88dd0e5e2362018c8d1015a01340f4848507ea11ec231840507c601ec0e1803108be089409a894f033e363c4874135809a07144648911124a0ef409a41c58346107422486030a8a314c46288bb19e622f20e1c0ad009a11ec231840508160f8c03d81c5116622d445881a3083a11240e186031126314c0dc8c17113e33cc45141c5809a02b423d846300f607140e388c918f2150c5f58e3d0c39071e23d81e708c607ac0f481dd12a2101420581b9182e38dc4888d59124a0ef42ba408b815a0c2404541c5807e068c02a8415036a059c0e241c3883a070c6dc8d211145071662885510aae151462985e318f2071404a88ba838b071420e860f038e232c64781b8838f146c6f841c592a6231c143803715de062c711408b83ce1204026850f038e07a40d780ad03ba07ac045894b11ca22bc4a681a318a2155c2c381b506161ea2045c08b0765070e44f802b17ba16fc2a585870bc606d428d860e811702b423181e7009a01ec0f481af1c7a022c45988b5116207140e18d110bea160470b81b511560a0c14388a101da0c6c130408b88c6079c240804d0a1e10540da81b30506059c1358c510aa21514629830b0f46254c4898177011614da135c1b50506079c240804d0a1e09ac4aa4415807e18142c043b3815a013444b83b3050638f404a81b5116e33142c143b391d6013405681e70902143c0f481af1c7a09ae18587a2838f025c0564135809a23c44a78d2115f501ee056804d04d607a409a82d902c2079c0d78477038e199c1d9807b1c7a10363d6874d0f6210d41fc87aa87670c2405641c7826a07740f4817f02f6071c0e4806517c5071e02680ad02c204d40ee81e902fe0b6403d8225038e111c2068c050bf217fc46e858914fd071e11281e903ce07740f58951124a0ecc2978093119101ee4a588e500f624ca09ac04d02c202b4240847703d2079c0ee81eb081e1054231850f08c205d409a895112aa22cc0e3829109f2245414384df0616208c65e8820838f14fc0e388c88a7f00dc0c58c46826b02b416c8134838f38f46068c78826b05840568463009a103c20a846102ea103420e81e903ce06bc0f580570902143c71e81610366160c2a28c53085e02540e3813518d514de4658c791169071e0e381c3029a1d4c3aa80230a2e01d4465446183d2077404b8178888f236403d8916881b239c03d893484d7103423d4087883a17d42e184470bfe16245f581a30c1e2ffc04381b5040209ac6a983790a5a1344314445f806637b218ac3a50bda17741e0430f850e06d2056c8f7009a01a4214846681170ebc0dc407b809601560d18d98809b179c22f8315009a07a40ee807b127a0c3c4a3817f08c205b449a8055121e24f4045802711de239a02ac95303d2079c0ee81c7038600dc0a280550316069c473819f05222bbc143870c80f7117c18a804d03d207740bf807b115a0224472803f015a0ab46cd40ad8372) (ReplayFast.packedGroup 6 0x6a20ddc3c9079e36920d4caf7072e20ca0aac02302870ebc0de40ff864a2bd44e58826816b10cc09d81bb035203fc42183c9079e36940a180b482030b6416e83a6816b10cc09d81bb035203fc421810100660f241e780b505c6055205ac0b507e5055665f80b5816a0d0207fc1a9020203fc1e78439086606bc5934107833e2a6a080c3cf086621fc21983cf079204ec0dd8101020e0e841b284e9108612d40198037002e0f241eb83cf075e050c18b81551b01050e15b8d3f0669041e6d28be1108504061cf83a106ce07440dd84f5028600cc01b83d7079e10e40eb8c2715da040408389e314921bb45044107931e2c3c57c8c5f14c90406083810083af005c1b384f519d5074616f83cf17c206ec019813b08660bac17482e5074e210c5878b03131e318c58f4155885205520ddc3cf07ae00cc16741af8f2a1e6428e878883530f3c219887e83170a1c3b541018d162bb207fc10101fd055603488c3123a22344534101806600dc17482db013103fe61c8033006e0b7406ec2eb0131036e6108cbf0295030e1a78c70817301540d18001181d02de0c58dc6813713fc1a3834b0f05013e027809a8157030c05b80a7109e200405c885101b61f34426852509121b0410280dd095603fc3308349068620a441880ab0de607742d38c4307b61f8c1238af081ff0fdc244821102022104253813f086a03fc0e983dd03ae187c12384831052310c3f181bb035e1bca080c20907f21cd442381591c21037629282050c3216ac41d86f30202149410286190b5620ec06e86f281ff04fc10881d703a620a4123835b09ca1f8a06dc0db0de6213c05380ff0cc203761a4834303a220a206dc84f016e02e442888010a4a1224102864703b902e642680a7086e02e441483650ec102e64278801014e02dc0aa87cd091a1b0410281cd0b1a18540d4824d01b602e40ff40db886e0fdc185846a81731f8c0aa87cd091a1b0410281cd0b2615a42c885e90b16310c21b84bb03f61bcc11180b908da132406e80db06aa0c7403984f7032e127c09183c1108107ee1a48101820219820ddc3490676198441883830c0d06a64278801014e02dc0aa87cd091a08140e685930ad210dc61a83550b69055621b84db0712096c577830115ce042e17885cb01eb314c0d640b7814e200442780c30d8202dc42882310fc633243d9823b0f9a06ec0d887348187043c05340b7845a149411f823d04661b043e687e30216198405b81a90e6902de11680b71082129c09f81d8816f08b410486130ad605540f081df03621ecc06186f3184609a405180b701ea02040d3415582aa08b413c8454818733240618851047e1b02053c84f1072029c1a28828814f213c41c834b0cc20cfc053883083a302ac41841bb84b6083a0d7c22d04b2096c36083db10a1030e12580c2835304cc0e8415583621eca0a8c54d00ed04962b28508814b02942ad80ae81ef00fc6cd40bd80b603dc05e8125060a0262092c4531b1903de0c8809501ed02f604b80bd08a611a205ec05b012e04540888277017a094c147825504ee130c07b845d19c60dbc6fc850f0cda0e142f240f788a6119a05ec4710e650296257815504dd016e13b824f05060a442ca8c15021a0454088810303c207ec05e85dd09aa054425780a500b6179c07b87c30d5a1c8c32787eb0376054c12084910fc2162c184826f15ce31cc0da40f7895e03dc34d86b10c5e19fc0dd848d0a46054c1fe84ab0c2609bc0d4869681ef0d2c2db864880b712bc3e386530e4e1fa437886af0fe606ec0a980a306b20904248858b0b2609bc2998569036a02bc06f858300b63352052c1510bba09dc1278c15021a044408180bd052207ec08a8595014a03dc2298df881ef135426483750a160b6c25780cb08ce11a4214843507ee0dbc07b86890cfa1b4c353863702a604941d284950b1217ac1df40f787ea06bc37d8b1d0ce6028c07b43f5847208d43ed41af95e22b9c2ce839b01721bf43758703092a122c29a84e6814b054413b8c15049e0a440f085dd09aa13240868111020604542298df906ea02f4065836f060a0e1417481af07ea15b42d18af1014a18ec291863c814b2b9c05c80f7166629b42ce80a51b39168e11c82350c9916765788ae707362cc22b6c631067e18ca1fac3f5069615b22c4c0a30b3915b61a186c487eb0fd42b6834b06861bd21fac15302aa0d2c388415188a609dc1278595182a043408a811102060a4405e81e10bba11f41fa858909aa37e41ba82db05d206bc2d185ed02a22bc44388ae68b471ba42d1871e82a317b457881510cde148c33a415186961bdc39c87b702a21b1a1fac44f107e0b841fa45ed846a08dc36b45b78b6e19522f3c6f10dde0d2c31c45dd84ee1cca2dbc52304822bc22dac0df00e606622d1c7a10fa61a8c325815182a215b22c4c6510fda0d2c3f2424f841a093c148457f87ae10f22bbc3ab004115be1438dfc830b067c0c2445f806a0a8a223c45f088d153e2a585be869b0cb470c834c88870634221453f90e621d4292880e8a6f0e5417d44cf872231621e1cbe11b760aa2021c035058e35c415183c3063e010c1b7449b97d610742cc800b17fd12161d3882c890312ec1a6447b833e304223bc4db1be1118643d887d0a4a205222fc45f0ede145c3b6445f8a3e146c3cd44478f3e1dc4292879c8847)) (q (ReplayFast.packedGroup 6 0x15e462981ad1a9208e405d43398672240405443398cb6159419c865b090114ee68385c8890307ac26c8ce31ace0c6404682f50b9a1714173853b14c61204535456982a202a22b2c65b097a143e0468a5a897b0704054444392b236dc4fc43bf89ea110a1adc18d1c4902a632d80a883530f6401d82a9075a349a054c1a901520bac4ea42a3863e13620d4c2a306b606a41df44959b42275200bc0171ac50d6e1ad82e90a1d0d6e631808d06b507ae0f58495097907ae0f58ce90cb6159424a80a9011a27522b2c49506b5158604689d8892b188417a859f0b96000c000857917ea334c24a8ae08ab70ebc137450f815227e21dfc0a913a907ae2ad84bd077e07ac2ad8564877f0bd42e48beb0bde07ac1a3855b015227ec05483bf05d627fa1dfc3bf075e0bbc0548c030ac2279c22e8cbb0a1e10ea2b2c02f0b5a02a43c94561823a27922adc1c103d514ee0468a648a6b023454c41eb8a6a188429a81eb12022b8229cc5cb03cf15142bc81e68a6b12f40f58347054702a44ff41eb83d60a8c310808d085b34644c042a383d6196c3108a5683d7196c05482a313b207ac046895c854702a415189e315be10b41748a48885b02a41968535011a2592151c2eb05450d361968534854702a44eb89e9073a0bec2e585c90b9a314c2e0853d0b8a2fe44ab8ce3006a0b1c61f89e505460ebc18c82e7086210b44f082d5069914d65fc85239966351a287c4f5032512f605489ec895716fc204ccc30a850fb6015839b18b10e1e0cb877a854f0ebc1534367810202621adc0a912b107ae0548d87141502a6044809103d61024073835b05de0aac25580ef01510d6e048865b01120b9c531808918c625aa00fc01f07d902a605482ec8533155c0cf8df6815336bc1cf80fd019602a41c341eb8532143c0f5853501c2148a14cc08906b607ae04885350532038424e836703d62bec6df899086cf07ac04484cd09790d861a7838d06c20be20f5c5350812038424e8089016e0d9c53381eb14b1102604484090a722952204c50f0112102417a85cb18a6172407582950a72107c0d68dd509b631845314539899a102628780eb0a6a127404484088a6b022404884ab8cb612ac29e8a6b0b9a31ea291c49d1631143e14c865b01122982285ce2d17e102de07480b6894f03a47194363894e359219cc08d14cd0a6632d850f0cb6142c14c852305ea172c2eb835106c60d4414a8d0306710d8e24e84d907ae034418c83631b79148e0448a5a8a1f022452a450b86ce024417a85cd0a7a0224255ca5717f225aa19cc08914cd001e00382f885330a6419c842905de04741adc4cd14c10a6619c829908520bbc08e84cd14a90a6619c829506a20bd42e585d70b620a6468b433986720d6c2858b191a2a022458b84ab1aee2c6a285c35b0122262a1adcdbf06b5102632d8a6686b70ce41ad809113210d6e24e80d101d202444bf835113060d6c4ca43398a161024022833915b5142e6df8409812210244c54509872a11b219ccbfb0a7614e429e85b10b72173419c8d7285a30b4439844ff9b562fea273c39709c90a661cb831d053113962718e0f194113262668abc8987330c2e441c387c2070a25eca5b1b7e25aa255c1a914c1117e22f85ee893f0474533449585ce2b72248ca9b19c62b0a245c1190add12262798ac282f307940fa81791a5911b66c88d6e83f313d40c88e450046375a027c04f03f1117e0cf84bd0aa111560d3845a8827068467f401b802e006a204cdeb13010fd6542847914dd0fa617b83dd8b960f6e2bc84f2833b0e5c66c41258cae20641a18349100e312c40140bb8af2314c0d680bb1a0633fc6a48357033a04921e0c18d1ad900360cf800c84430dac2f740c1872a31cc187400d84420d4c0798cdf0aa2158c2bc800d01810efe01781bc871f395c1544385872e1f421b3c3670bdd0e0e2e585c90af22fac5fa800917fd0d9e5f585c91a99001e00385c886b713841cd836105e50036006818283d738bc0f543599a0635421a3c3e909e50d1626f81ac867f0a1c0db433b8a820be218bc1a519f90c2e63f828718e90c260c78ccf060b34a416842ad8342059c156415982b2102460942a786320a9a0aec1d71b91056e0ad815d00410c0e41e8c131085057e4e8816913450146028815e86031e1c3c283fb0e110bfe037817e85bf07940f8829085a72b9c62d89ee859f068c15bc02d19ad0ace0f285d283c7078c0f9817e84e70644712426f805a0a72134c497042d0966162845e82e305d40b8425385de2f0a125c2951bf5090e139820d04860a42111c58f0445091e2098dba84632b8c56380d313e1084657d8af50fa2296a107c11506dd08260888070840b09d40d341ff988227c20fdc5d10b0e332a083c1a1020d0776034891c83af078460c41d5805a04f60cf8cd6825f04bc09e8020815f028c05741d18d5608bc11e86b0839311d461d40e381c603f406541bb805217da0d4c5611801027e0e4809f1b0105560f081d51b0503fe15983ee816b03fc17f80b482772c541c78b0c81ff02d401983d7079e0b4a05ac4330276055405a83cf037621fc42140b5816a0c0c07f4155816a00dc1eb83cf162e27ec6b58af881ff00cc01b83d7079e0ebc07f898f13f6223457c40ff879e10cc43f80fe8203272c57a40ff87ae02d409d83cf0866210c08080ff02aa) (ReplayFast.packedGroup 6 0x8c0c9899d085201a4484845d03ee05ac5a380291a760a741d7801f0875039e0c982e3008a261c02282e306160dfc073802282d70c2c1bf802308ba07dc214806903260f3471f8179003d039e17582e70aaa059c013845d03ee362454384091555008e02282e315ae0b8c1bf830b032601140738191066638940118039075e05ac0de89b082d7064471283af066600e401182e7011215540de8a8f0a122e1a073c2e3032601144c38193008a0dfc18582e302fa0b9c25a80e7076e05ac62e855b0672342c0758dc7086a0b421dbcb7517662cfc0068aa481cf0114171837f06160b9c25a819302fa039c581816b18ba156c19c8d0b0a2a391c21a829f0e610ce60228b6b08122e1a185c30b008a0b8c56b430b85ce064c022830b05c6261a185c04505c62c04171837f0616064402283391a5232ec1d7808902ce15540dd80f7151d0ce61bf830b0b220b8c013837f008a02242b283b706722a3a185c2e3061601140c98986861712d417180450ada009c25a82e3008a15cc6d6830a8ae736c4543430b82ce0c2c555456d9b622a822b2caa311722eca2adcaa3135a03da2aacdb11545120624087288a8326b4398451581c2371a284c03f0a1113fe1438c76876f009c0de83b714ca0ce458f44b581120dfa216c2811a71087e10f80e286ff0dfc022842d15fd120639e851b0e7d10b60c9841785ca02621bfc37f13da0dfc0c9842c88130a1c1ca8c7686ff1024310837e88130b8c02289f3004e167a1dfcbeb1cc50dfe0c98958867735342a0885a86730cec42d4193811a064a179ca3d0976290a136c26d151d064e048819284db2dac59a800d16fd064e1718339077e105c022837f05e6102422e826d1abe151c2d981930ab632ea23dcc7b177110261798b470b7e15142e582e70d422dfa179ca1d141a00bc22e82f3028713d40a1843a85e70bcc1738a2e85e72834017839105e6172c2d8829d075e370a1dfc04506fe1024022837f077e07045478b81066a2d1a20bc04506fe105c5bd8045145635ac5ce4417808a0dfc20b81c1168e06745be4417943a28b46f58a0c88132d445158ba119ba2dea1dfca1d14623174506437f85c6338c022837f16a22a7c515833517410dfe4f9862115ad0dae3508bb8869b304c22d4339808a2bfa19ac16908f50c162e585450b922fac47642b58b0e365204ecad3013a0082158c18d1b9d05c6675843a803f11740728171003e33aa110c35b02e30394240843a810700ac56c40458106011424e8d7701d60ce206bc0d71409011602283be81070c140018ad902e2011404183bf05ce02240018971069a2aba0b8c083008a024400182eb13b9020e022800301060b9c158822102e10ac61738003161a000c0488a0f14860cb41c981190bde117c0cf85510aaa0b542bc85e106fe060c078821f17ed020e15a82e70006020c0b8c9c31b622d72041c045056a0cd400182b115ce129c01c808302e10ac600182b1001a000c2b64171800605c459b43358006283c6d88960856b01141b542b1801a2cba0fbc191056905c60258003133213fc597404580060aac022830503ee0b9c15884090af6039407c833502e212d402e8aaf065a105c164882f0be2084c3348be119dd12d60018221161905c6091845d078a0f3c21d817106b6120627784e91c4233aa204c1f70812159220bcaaf09b20f5c6d4835b1b762adc02e8ae707260a1c404811510c5102618282e70562000c0ea840907ae0d6c573851501a62b2a204c0031712020c59b42b183ee159417382b08107012c04142b180062c340018d430a8616220fbc08d0089017655884bb156d01160018989199a000c4c4800303ee01145a18b0e808b0114214844507ee01720fbc30500060aac2b981f7194e2b620fbc073000611746948e3f09ea064c22e8e3f09d213bc15183c503e323ec47b848682e312d40fb81f1096224340b8841680bb357c651888d1892150c2a38163092616e429e83e705620172182c305067212042c7800315ea338c4c4840918f1163e18281d50903000c1758a5e860b0c1419c836b09020efa2b6cdb1133112066bb80030b462b621b5c091077d0c16001830514bd020e1b5808286730ce40018b0a86730ce424042bb87160aea19cc58f0ada0ce400180910b3a168e6d889888b3b000c56c45918072129a2c7c3390ada0efc025800319ca16362a885450b1316fc56c456d8ada0ce426c85891b76063c2bf83d70096115c228819f1b3215ac3a845898672000c1df858915ce036428a45898ada0ce41df83d7031a110402580030a2a067c06880d51b322b2c0b08e128adb000c58783390ada0efc0ea857380062bd22b6c56d05560b240018af5031e000c19289cb0ee515b60018af50ae62b6219cc4810006297c19c808d00062d0c4c4456b87fa0fec3dd4569815232d426c44d384be134a14cc29919c915960018a5e8a9b052c1d58744898701bc3b2448180062c3a1dfc00313e90ce6001833914be02544ea4339811e000c182c08913e902a60c6857e800702a468c82f50986153400141eb87ae0efa001c0030ad202a414a848105e9000e054833903d601d4001896b13060bac4ca856f132507ae19c899103d606342b281eb199e0ce405482ef0556240418289928acb12f40548d19130a0ce62b482f501520ce414a84818b9602ee2a280750006)))) (q (q (q (ReplayFast.packedGroup 6 0x24405981ed0606033a059c04505c610a4096801b08660374048801f016a007405984eb09ea0f5c1d78d39019e1714181884301a635540ad81090276027c2d140dd85c610a4022812d003610cc17580dd06fa056469c815708b5037600f82e308520114096801b0866007417580dd07ae0b3421983af02e6165c26a8d39050230cc0f68bf706062ecc5528b750dda2cfa0b9c2cd013212746bc80eb014e06ec0bc85210ff5037600f82e308520114096801b016a129c06e401d987a101c0f081df1a72007209dcb0902e604ec5ce417387360e545d4412d80d224aa092c111034d006e173801a81f307b413b82750699034e0198303022607846aa40cf974228c45d58bb305a62e0204ec03302e604b404e8de680b7016c5178a2b145a276c0038a0280b7197c579401b8bba024400d808d0bb9006e02282e3003602ac107805a81572e9c51b8aab033e39041b5405b808a007c171801b00b6063405583890d9e17e46e680d302a20e4c5cf40ab808a007c171805b019e10ec0c685dd006602ac66783c300da114c171843b008a0edc087845108ae085c143856d028a03e40e88a311456276c63b819f0ad604920e8caff14ba0c1417d414581a6039651789db001a280a069c0d3159102ae022801f05c6016c067843b031a051414380e50156113c164860b0ffa1fdc1fc87f881570b2405585150ff9039600d85dd05c6007c61581d10672165c07241d19856044c16485f119dd0396615818d0672204c3e48241097e1ad423880e50455033e0c683d7027e10d430280cf0d9e0a1c102881d0b2e146440f40cf8c0a2f842808597040a085a05ec8c10a5e246202dc01b041e10fc02d8453008a0b8c00f844107ae111c067405b97c2110200dc5dd01221774046804505c6007c106818d0036177402d84d9199e10ec037824707462f0c2f581d1021a040c05e8461045212a4063c017018d08a61f08228842f285c54383050ae5074602282e3003e08340c685eb003610ec22983b680b70114171801f031a00cc30285f701ae05140e88115021a085c11b827700b6093c643854c846f090c23042179856085c23882290486188a0e8c04505c6007c0c686050bee051406b8287046e165c1998481021e08e4227824303a204cc3424239903a1adc11c87de890314fc2278287101a202c1fc8810866730ac1d18338846f0114171801f031a181406b85f7028a0a1c11b83b7021e15b413283331456276c17d819f1b3d0cce06c81c11739099650e80d916f9090e5798591038227ca11bc287097208dc0b0833f0b0a161c2ea85d10a56138417d8b9c846f30ac019814b07560e8c240880d07f6202a106c01b088105165b58ae70382285a06bc5650d9e28ac5cf8b7b19122e7200dc01f07ae0b8c022801b028a063409f8435075e16dc30285f70b2e0a1c102810d020604542ca81d701962b141998c1301ae159463b83fd10dd08161438236834f0b240198d5500e208346494145803e0b8c1eb82c90bc1039e102845a819f2e9c51b81c1170d007622d82eb034d006e171801f07ae0b24171801f008a2f8400d83d7031a10d409b86050bee14040eb83028037007c1718be107ae0ebc022801b0272007408a8bc30bce2c2200ec01d0b6e17ac3ac85e9021e155200ec265021e17a4584401b808a0b8c1d7801f07ae17142ee8be100660074073810d02060454088820d0486006c6aa80cf051a1a442f580d70dc60e542f340e785c62f8402285ef161100760198145003a01c4088810904ca039a2eec5dd0bf60372305cba11462316c5c04605974e28dc5c38d33177117ee6ff801e818f031c4f545f9945e0e5451545f794622eac5d98b8119122dd22f7c3a30bd117b65738a1715d634cc5b545eb974e2ec451b85eb15e1039e1d180e68bd703640a845dd803e17746de80dc8bbb007c06e8d79031e0b8c1eb82cd0bb917a605385e7197a32522f3c839106e145c41a45e1874617720ddcba7176227045c381bb177117765e187748b8b230448c892d125e0b4c49845b795ce285c5b98aeb16d60b4e01685f684630f3c21d420f821a083a03bc6cf0ae6172c1698545142a08c403b430b97d20bfc192830a839f1dfc32140b382e6073c14780b3043916d6088832510e621641a486708563085415845ab8d921b6429486b68b4f30ac33380188b4705ac364859d8da22b4228dc87710ea146c40744b58a3a3252117c7650eb608bc3b14193896a064a2c8cc9b15cd163e21b8d2a8b132214578457b8192032c1218016846f1f7c3e58237103915ce17d8ae681cf2f0c073456d8d7a1aec28b86b88acb0e6c1ca8a4503822e422adc6b70d0e06c434c45558d7e1a7c35941d183a21a6c35482330d39145628b87fe896b2f0c19c40e7876e039a230c6cb0dc21b3436f43b788c232f443c851b1021039e0738af086ff2b9c5b78c5b14310ce619c875f0fd50ce619c823d046e1f7219cc7c304661f22199c7d5111208dc3f7430b906a20941a4865c85a30a1c3fd419383262b9a14ec7c50fae08bc3f8419383262baa06bc0d715cd064e57883950a7d035e5a080d7147105e6087883282d721dc439851f101d039e3ae878d047a1d9a00fc01f008a0b8c57f40238142008200fc37f008a0c2c17382e30046117417581f701ce2d5453b8b45003e0034596401f81ce0114171837f0616) (ReplayFast.packedGroup 6 0xdfc25d881b0e8e06c43de406b9482075455a405b80062f645e98da1156d0116022801505d901461eb843a809f2f6455b8a431a422e3a022c0451af2063c5e18788808b013c04c8cc1098e0112027c05b009e12c42598501119a250c4a0894515e203641c68c5706be00b418c84d91251013e21d801500d60264053803300b604c41e48137027e2f0c1d1853f0326014c0d58021037e02a4038821d01fe014402781ef04f6045c06285e4809f013c61140a98212162436440a797c210ea04fc5130a1a077c23884c0813b36ec26c406b97860e8c3c44007953a2e645ca80071679016e0c6843e808b2f0c1d185b4802b0bac00a4017802e2c0201ecbc3074620ca01dc9ad02bd007e10180ae80370f241d64015802a006c00f8d7719c6026200dc2e7003500767208c7a80370114171801f002a006c6bb801d079e11740ba8d2d078a10a4096822106b609b401d8d5f0a8a172c57f8d3308f500ee0728a16803b0114171801f002a35dc00e803b008a0b8c00f80151aee029c4f9403b96f628745b5826502a1007600a801f079e006c0ba845d008a0b8c6bb818d0782329412e8e1301661a5200dc01f002a35dc04c40179ca627ca00ac01f002a005c086849c802f0bac173801f007a333c1eb803b09b210a402282e3025a006c00a8269003a13d41b48c3700b6006421b801680b7075c10a82fe802f153400b8ba102a228c200ec04505c6007c01e8ccf07ae136400a8429025a006c02d8437003a1b541d18bc300d632d423e83f300de0434081857b01a501ae21b8ccf07ae0ac412882ff003100761eb803b186e00640a68215003a078c1be8cf080b715a4054847d09aa075c1f980e6807b0bac173804505c6005405a803d0c0a0b241718429008a04b400d843704d2114402d809e807b10a402282e3025a006c04e84f5002a007c0eb84e90a2209a4066803d0c82321c22d81ef184a120c19b82c900d604541a0403d806609a4164828306060824552803d0531033630281d7059a306c181809e816b10a402282e3025a006c04e84e9002a144427a843301f2075c05a409d85d60b9c214804505c604b400d801f002a026404e80cf019a10dc03781151612037406b877481bb011400f82e3085204b400d80150132033c134828d11e604540b7821517860c2a066c43d031a32ac6438277019a116a067c09d003e01141718429025a006c00a80990c0a163c0198269087a06340eb85f70e8a15341f9847d18590276022801f05c610a4096801b002a02641d7843301f217140678215013a13ac14840cf88520114171812d003610cc00a80f9075e171421c801f024a026200ac2e70029033661280bd88e611f427d40b393e607fc053ce0d1891016e3bb877d07f21de200ec1e503ea05fa00ac2e3003e005400e805b199e01bc184405b803e007424e80eb003e007424e80d108520114171812d0036005426d805b014e024400e40a79af2063c10c80bc80b72e9c5dc83611761007600f801d002a0b8c667806f194d0076175801d08520114171812d003613d400a805b086e029a02dc04505c60074214812d003613d400a805b01310076214804505c604b400d8015003e00740c6843705d6029e30285ed01320a1c03787fa803b00740468429008a0b8c096801b0c0a005410c83a30179016e30285ed050e130a00ec3a3003a0264214804505c604b400d801504322c24229806f014e12d441a87f50a3e029a00ec01d0879005600e8429008a0b8c096801b003e016c21b8019002a136469b83ab019a02cc0e1849c819b13a427a82b3035102ce00f8429008a0b8c096801b00b610dc00e8019185602cc2f5845307462f0c70f40b3808a0b8c00f8429025a006c02d8437002a136400e80191856128c12e824907462f0c19380cd08a61a4c3c585f30b390056022801f05c610a4096801b09b6007402d8437003230ac0598037023e334400a8187019d034e1808d610dcd033e24e80d1012203ac1668a0717422ecc1b08baa81670bac05940bd859a1dd43be85290ec902ce00f801d08520114171812d0036016c21b8019185602640198149075602cc30285ed013e1e44143876907f61c12059c01f05c610a4022812d0036016c21b801d01320d6c16480330292048436a8019185600540388a0702260c945e18b811c1a209202dc01d003e396c02d801d08520114171812d0036007c05482eb1cb602ac26c8dbb094200ec05e836906ca16ac00b85d303be34e40b586cf01662c0a00bce5b002e15340b8814516e902f627d83a3178613540b5405b80b60074171801f008a10f40c686050bda027c059c287102e206c1ff872a813f2e845d98b811ad228c202dc429008a0b8c0968ced0035007617382e3003a056400f813908520114096801b01ba10cc21c83d7075e024402d80b309d202f404e80cf00de027a067c59704f2116a04fc22f0bd9016e02282e3085204b400d82eb003e0374048801d07ae0ebc27a84eb0b8a027404f80fb00b5027e1d783d70b8a027c02dc13b00b5027604e8d80803b007c17183d70592007205acc1308a902ce219843907ae0ebc2db818b0bd5016e02d89f303fe00b46e98afe803b02cc00f82e308520114096801b087210cc00e80dd07aa02d45de82d116e902d60aa83028167007c1718429008a04b400d8433003a03741eb83af09ea)) (q (ReplayFast.packedGroup 6 0x2441e1811502fa036c289827d0a1a07b421d847106e2076465f829f0152210c5bc40fb802a001c1ca80f90166000c43f80db0a2609f46fc81df087603941eb810f0152006c1728b7681f303e400381eb072a005405980ed10fe036c289827d1bf2077c21d855f04c103e61ca8015074602ca073ca350c422d62059c875013e02cc28b84c710e503961eb81d2813f21dc6fc8c39013d03762778365097e217c1a4888a81b7045428040c789761242059c51b013f027c29f40af8342079c640409b8ba217242f185c1065501ae72082fa800f01ac586806b000e02244fc801500d607044808b9680d7001c00a806b1bf230e404682e51a820b2c424884b0a4a1fea035c06b0a0a001c172808d013502ae2798a0c81370b2c426406b8136001c0448395002a2bf462d89fe800f01ac0558939000e2d7400a8bcd015e28ec04882ad138502be03580ab002a2f345578d21171102ae03580af015614140d0801501662b9c14380c704fe057440f40c78f8237e43d240b3802a02ca057c06b0156141405780cb018d035e2df8c0b061d032e0d0805a80ef141403b405b884a016c27940c7818e237c0038a78818f031c6908a0e818f001c69088c2815f02ac282806b08520774548800700ee2d22055c09b00d700542148069000e01ac05580af012207dc57580c7050e032c53e897502ce214c0db40cb834624144d0830f07b6160a063cb9716ce2afc4e6802f1b5902be055842900d2001c00a80af018e2ae40658a7c818f00542148069000e01ac05580af01220bd42e585c90af22fac62884f3134102be5cb8b671bd62f6a055c06b085201a400383950156031c04881f7015e035c14381fb05ed035e53982ad12dd031e055850500d610a40348007002a031c059839505ee172c2e885790b0e035c1438cca81af13cc53940c78a0a0e540d180b3018e0bdc2e48beb18a22ffc00080c11a8a02444d540c7834603045b682f90b9202445f58c51134d02ce0c881350f3102ae035842900d2001c00a80ab012202cc54d8a8312f600bc0b381bd075e09cc2048a8c816700540488395018e035c17b85cb0b9a16c429e81f910b602cc4d740d7812236c44da40c7872a268c01f853b05f502ae035842900d2001c00a80ab157a2a6c00a8deb150502ae57080910a12264a035c42900d2001c00a80ab018e01ac4f0838318f501ae2148069000e01ac0558015018e035c53e80d98b7e152c2be84f281af00540d180d70b7e33642a58587061e06d4367852709ea06ac3df40d79a422d2a066cc9f1abd031e5b38a4d016b0e7466c40ab80d610a40348007002a0e5405583e9002a10a4034800700d602ac4f683950a720bda055c395015602d41ca8cd9144e00bc0a18a1b0167067c06040ab9426316c5a6406b885201a4003801500d602ac05980c7019a27841f68ab8819b348452280cb87ba31fa063ca111a4229f2059cb67149a0fb45ed40ab816601ac2148069000e02ac1ca83e8816710a4034800700d602ac14980b314f610946e840b3885201a4003806b015602be1ca81a305ee17442f180ae8157005405980aa816b33644f340b3805e00540598d45148d02ce01784ce8157284c6e08b6280d710a4034800700d60bdc2e585450156288c2df8b4a815701ac00a842900d2001c05582f70ba2178c00a8107015f109463740ab944e2e4c1f68b4c813700545894077884a0694331805b9b16112a011c72b0f1e1d2a00dc0150a020264289850d03da077c21d847f197e05ec17682bf19ea181c15c40078036063c00383cf0879001e011801b093a03ac44d8acd031e15fc191805b01c2042406880911af2001c04d81ce800f03341d78b15000e1e240de80291391016e00d8023093a0054086818f1af230e406780770879006e00d8023013200cc00a805b02ea338c027800300a20b042068c291a45016e00d8099002a02bc660805b015501de1e78be080e321dc37c837b10c1019631a86d906921b0a00dc023016613d404c80151872031c00d806f00ca02d42d28115021a040c64380cb03de06bc09580a106260db200dc0b3018e026400a801b1a460b04176401b8166031c01184ef09ea13a404c8033002a30e403885a5022a043408181d705be30dc06580db0036121c15181af08721d1403b80d3073a2c3a069c6c90fce08d43e740718166031c00a80231872033c0898015004630e405980c7019e0d9426c838909ea06ac0388287103619641a48804819f05ac06785290a42222a067c16b103e147440d40c78046026406381750431031e04c80330046005406784ef097d02ce05981110206043408a80230b4a02640698acd17e6031c643806f03de333c191868e818f30dc5f98bc301ae031c36440d7802a30e421c81ae81a700540118c39016604540c6828f186e02646528c3d035d02ce00a8023187202cc04c8033004600540698175019f033c17640d399da008a067cc290819033624b85a6818b009401689b2816b1fec424851f109902ce5e183a302d501ae1cd83951721014651b8aab178234845c34045974a01ac5c64023846201146ff80510046083c022402380460054057c04f015e070452980a713d102be5cd89011451029e1c182f48047011400a80a705da00542808135087604c40a085130a1a11fc13e828117ee07bc04c8053004502a614e823880e3) (ReplayFast.packedGroup 6 0x2e320adc015008905660628b12817b02f426240e581ca2f1a0aacbd71486061455b415380062c1a010c03519c60afc6da8dc507a600841934145874e0e3c1f740c5834610940f386010aa2031207aca9f15620c1c53c40b99456368451e405f80be051457d8153011202e40a98155028a017c07a80ef169e26dc6d88a9c81eb017c0aa8145136e2a74578803f01e9054e0a98155028a017c4db8d191451055e2c385e317d6011a0aac08d02a62c840a2805f072208420a9c05f15ea051608e814514ce2c540a281531642274c1df8e3a82a72c8458a814501220e4417885cb0a8a357c4fe4145962a02e4590814502a6055408e829312fa00a420f835905ea16b41a985cb063229c46298bce82ab133458a4153812205120a8c003180628320a6c00313b5051658a8b211a6628020a1c175081904ee1718b128257047452f40f59c76185c14c8551046603d205dc09113e902e602f80b901762bea092cd2518a102ee05c80bb163103160008bfe81772c8405d811d0172031409282f90b922fac7308d44824b36fc4bc40c5812202ec05c8dc113f902ee58880b980be031457b8b210176031402f80b901120e3410841178fa22a3a062c0c5023a02ec05c8091099a25cc0148c1f0b5903fe2668aa0818b050c05dc05f15ea2c2c08e80bb164203140928970818b2c84149834f083e067c6338009018502ee04880b9817203fc02f80bb018903ce0018a1c818b000c57940bb81722c8407f811d1a660a4c0018a2d071a02ea05cc0ff1642031408e8117018a047407f8b211abe150c2dc80b91ad60316062805f01e503fe09d812b023a03fc590814513be05261c887d0828b04ac07f814388562c8209dc12b01fe34cc590412b882e03fc590805f0276288417c85c9011a04ac4ec413b81fe2c8402f8af7071a0d3c17c8c590b96001468140ff818a017c59082e301e604744fa8d5f0a96150c2f18beb1626297c09d849a81e7287c0468144818b017c5908143018a03fc4b040c58292031403a85470b66039431580f28293287c0a2c1851521050e02f811d15e904e60018b0480bf017c59440bb8006107c3e88dd11541017e02f80910175017e05d8b151642017c1c8808900061f445554137991a359206fc7d11549017e05d8b15164204e405d813700be2c5406f8b208277183c1bc8d0081bf05f40758dc701120d540398195045a0e4417b85d10b0e037c3e8813b1ae9037e4d6873b0d0e06dc08981050c7e1b94101883b0b52159c06f414194f60ed455d413781762c54590813702730af460b83af072235d209bc05f026e2c54590817d07221f4420f8d75027204ee4bb83b512d904e64d6862d1ba2298202fc137017638c458a8b21016e017c0758dc707220bdc2e58c530fa206b44be87d114b204e40b68a6480bf02ec09b8e31162a2c841c882f70b9a14f42e58c530bae02dc20f87d100be024c530405f95162a244b7816d00be353a049ce050126139209ccc77047e08f434381330d4904de04480ba826b000c4f9413199b22b5a051c3a905c6295c0518ae0817728045908b1500a70e443508c590b96054400280ba8043014c18983111b460082096cc0117a904ae1a7841f0186002c2cc4125961603e452f40ff93ba00fc07f412197420cb433588670692215208fc4751cb9045e4ee8a2b0207012c07fca3901862772072c0e5147103ee1da8d5681f300fc06140f3830a25c2072c185155903762e78c78818f2f9c4ee40bd882235c205ccb9d0c1a2ab2059c1970f2902a66a28001010902960018bb51cbe06745b240a3817205840d181c5075e10641f18e010c0618242a285590c35027e2e48beb17fe00046a24047883a068c0e280b917fe183c6008d01040211240a98d7f008e09c40ed407183561ee201dc41f035a067c6f78bdc8047001c054809f0046005461c80030076141408781150dba207c1d184f509de0d9426c8e2903b21f6411d8ae48077000c00380a9013e00ec0118395002a028c1b284d91c5201c2051c3a3013f0e5400a80a9187221dc28280070046027c152808905d9027e0018ce3002a02641728b0680e32d6466c8a34807700ec21c810f1b8d00ee01c82a906ca0e8a011c071002a02a461c80230a0a044c33d80dd0745008e03880150152001c011808d00760d946da82ec80770e8c038402380e2045400a80a91872001c1d184ef06ca12fc26c817d0076008a038c015072a027c28285070a0612b400180a91872001c14b80b3014613bc052808d097e21cc06780c7020601c437c81bf01e6352c56740a599da039443980cf078e306c436873b07fe2c92051c015072a02a461c8003013e140c28280b30a0e12b405e80e500b202344818ced10e6033c081811103ae372437c867107e21ee4051820b014a21ba072cced10e6033c081811103ae306c37c867107e21cec051820b10de0ff40a983eb1292076a059c4f1097e08b443980cf04ae0944122810302221b243e787e70df219c40fe848d044502a60038e3f002a0e540598505013e000c07c80fb000e005443f8d7901b6144c13e8df9026a07b40ef843b00fa03940bd80910152266c39587470a4a1d2207dc007002a0e8c43f80db0a2609f46fc81ed03be10ec65f80e507ae043c1b8801b02f602a4172829f10862dd2059c015000e0e5407c80b301f600e46bc83a301d6))) (q (q (ReplayFast.packedGroup 6 0x338c050808d01e9028600a808d1569022e00a8c2f05d901c600b806f19c605ac03880910116031405c408b99c60274040801517a212ec0d5819f0f7901c600b806f0122338c038808b1456283c1838a3c8117338c038808b02be2e82045c58d180101c600a8a4117a20cd45b0406f802e00540b5800700de01c40488c2f011a000c04589db15522a1c14380ae8117024404580c50269027e0d180030122007450b8853061d00760d1801c8117000c0488c2f146a2ddc5c2828702e20332038c16b002e001c0378c2f15ce0a1c048808d002a01c44ee80af156901c60b58017000e01bc6178ae7050e0244046815b0346022c0388b7a8117068c6898c0080e30334515406f807602340018a5d002e00540b5803b000602440378a2d146a287404f8c7e80df03140a940678b9615e4055403d96b20fb45d7403b811a297c00b809102b227d200bc017025600d40b58067057e00ec01e806f1c620f0c72a8b2280df023404882e300de29444f281a3073a022c1cf807081170b8c52882bf149614141d9406f80de0b8c1ce8cd9018a2da201ec06705c200f200fc2bf003d00f60958067057e00f2037c0b5150101b60d587bc80cf005c095803502d600ec048806704360f0c0468003154e28cc5dd839d097631ec72a88731c8201bc08a87470362206a033c09102d600ec00b80031466019605a8b5680772c4400bc09100da136c0958017006a05ac051821b078600ec15f8dc5041e0f2c28082e305c2144c0c081ed07e20ae201dc03b000602340b5806d09be136c0958017006a028c10d83c3011603b4630806506de041408a80db0b2e098c1308bf7027e04cc06f8c3f15821d14033831f0aee02840f781f31c39022e0018a87073a1f42036c03b02d60e74085403b82d604ac00b80350146086c1e1808d0076136c26f8ae701da31841b78105022a036c2cb826304c22fdc09f8133187e2b04033831f025e02840f7851308b21d1405e8a3c80cb136c1c4836e807702340b5812b002e00d4051821b07860f6401d8dc51b6a0f2c18f8065029613b40f840659b8a0ebc57382871bc2058467a8109022604441b78c31019d00ee046803b02d604ac0518017043600d41e1808d00ca022c036839f01a60d9415483af086217d42dc8a5f0c1a2c32069c88905e612ec05e406d806a086c1e1887510e601b4179408b87b22b9c143808b039213e426b80d3073e044c1b2812081a7203c61b810d01a5022e09d887480cb02340b5812b002e00d4051821b0786022c032803b945600ec54f40658712023401a821b07860e4c032806d13ba28f451d8da105ce2902036c08d043605e4076808d006a086c1e1879504aa096c06780bd109201b403784d30a9a10b414f8dca817b06145584065911214a4032408b95ce0a1c1c483d900ca13e426a8199035d0196444881d0696044433c4017825605ac045801709ba0234001816f057e0e74032401f8cd2007a032c83305c20e8a00fc0bd19e9005e072822d02d604ac051808b0246016400b801f1b6a12841f084f6803f0e7400f40178116000c04680e5045a05ac09580a300ca048c02c839d003e037c67684bb002e01b44244065858e040a00bc39d00b2048c1168003003e023406f84bb0f2a093412f8e270746038c00b81870632019200fc8750746041408a81130e02207433c828902f6084c3eb81cb0aba007a0bdc88901b60e041a1886881cb13f464e408b82d6028c091812b00b20234045822d02f6136c0c582c700da01bc0728ced02f219dc3a38795040e35ec12d881b0faa072c2c98533003e0e6437f810510e5062e046812b014605ec26d810302f233b4424417b82d60234051812b02961374072414b806a212c15f82c700de05e43a4888904262f840a5888307562c3c1fd888682f30bcc01d805c820705d41e88c690836084c0e38cee811713f457384df050e022a059c9dd1456040c51d40a3812204ac0b580b3014637141d7839d1ae9028e05180b302f6028c059816b0256000c1ce818b058e0bec51885d10a6205e20c5c39d187e0ebc6ba417b800628320bcc16909760ed420140a3816605ac09580b5023e023415f80a2823f000c56b40b3870e01b40958387058e00d40b58179057e05ec1e1818b01da047c0c68adf097602ca08fc3c30552047c6e58121865e048425d867710ba0cf4433412182422f2a0c6c2c7006a0f0c14f8b0f09760ed4440418b95ce066c26f86450f2a1e5c1a583490f120d943c0417b96b62f1425d806f02f5061e36186c90ec21b6a0bcc16b02562b641cc8179058e2c3c0b484bb030d05e60bc89f4830f0ed42018329196105ee0b480fb17c21d1a05ec035017905e626e802b0b7e2f742a5854905aa17f42ec835d054e32c2095c091025605ac0bd8179030d01ae0d1806a830f31ec29a8305144905e60bd812b02f227f20bfc0031c162e0a0bdc12b02d605ec0bf839d0fa215820bfc17b030a143a0bdc17b023a2754266812a82f704ac0bcce0b02d504ee08a881c82570244588813b02562bd209dc18513e9011e2a18beb0a96178c2c388f511f2011c09d408b8b22022a0b9cd050bea06b2045c08b0db505c60d18b0682d7024458a816b140200544808b2a82d72ca458a8171011a05aa0b8c08d030a29aa0b7ca2d030a2a820b5c4cd13d1056600a815882bf39645a8415d818a) (ReplayFast.packedGroup 6 0x112c22484d1074a11ba019c4ad095e1132018c0031379008e0ec832106c500860138ae0803b03f45fb401985de00544c9401785de2bc40118aea801f0d442128c510aa2158c2cd800f017d001e0038013002e022c00c80330062023410d80ed19c6024400e8003004204c44ed87d1146500860018389073a24dc021401d811a338c048801d004228aa00ec08d0436338c048801d141e031c51f40338066023404580190026338c048803b000628b44ed8385146500ee009808b002e00cc01d808d0032338c0488a3f145628e44ee8295083e290c26e8c8b02e617d41a88c09140a087c308403381160064009803319c602340018a5d00060614582403b811600640098ce30122023401d803d000628bc4ed8149146500f6045808d003200ec0018a5d0116006401d8003160200ec009808b19c600f40c280a4807b00ec009808b0032338c02981388077022c009808d0032338c0488033016628fa019c01301160076671808d003a297a010ca9f030a2e8a00ec185162100660098ce305c6006200bc013002e007401980210033004c0038465003233d4058803b080a371201dc2bf057206e46da403385c6005a00ec013000e00ec6da831f057e30fc00c840519ea0ae405883308033103c6e24017802e022c0098ce3058e000c048821b0032285c0a7859e803330fc1d78091000627cc0018b0900ca000c26f84310bfe320c2df8ad6802f004c04582c719c6024410d8c3f075e27d45738b11010601d42a585fd192210c2009c08d002e004c00e809101160064001803300ce2872019c033000e0b8c01e40198122005c50f8a9102ba005c548809100da287a00bc08d002e004c019801d000e012c045801901da013c171814302260112027c09102690066003801901220534048804f0006285c51a8a37050e15bc0048298809f02440a68015012212f42668a32809702ec00bc08d002d00f60a181130212011400cc2c102ea00cc0a181130162042401e840501220dcc00c8199086e0dba023c1a1158501160228466807b0ae40dc836c80370d1455540178382297c00b801300660074048801b0116050c089810901420174027803d15ce011627a836e8037005c0488d210089005e1718a5f03aa2bfa009c013002e02444f84017811a004c00b82e3003629d406c8a9a8037004c00b801d00360b8c0838047018a39045a68b9b05ee035c1ca8b71185e2e5a023c007002e0b8c233401b95ea004e00b8091002627b4048808d05c6006c4f38425034213cc2bc860313d231bc17089e080370234048801b05c60a4c0cf804709e6016c7018383096e302417d83770b0206d41708521149d011e04889fe8037283c4ee8e39147e0054170804a802707040468017003a02441718047009e014406c8119002600b455a893f003601d40cf81650a96150c06b85870afa2fac57381b5195e060c6728c2f050a109c2968bcd0b42337c627405194f234845b040178122005c04e8017011a01440018067951e06140628afb002a2e12028ca9116f612ac5a44017811a005a025ca0f147629040338a42802f005c00e80910096014400a806f185e000c4ed8a0d146e28d403b8a2e80df024403840518006276c5068e391465012e00b809113ba283c515804b1c7228fc00a83171481005e046801d0122005c04f800300de028c617805114ee03145ac4051800616fc66c80510a960e542be84f3176d028e03780a188ce001a037c01d0122005c04f8003002a01bc0bf8bbe813f00b4050809f002a30bc022804f0342348402d8505155d028653c813d16a1027e016809f156604f45d1409f877a378c2a7401783820244573809f008a005c0d080d7009d027e00a8155005a01d42a585fd0b0e0c3c1a2819f156502760798a1e81370e445cb4071829a02440018a35013e28da023cd5f0a9617f4038804715662ad46798a78808f357c0238b1080e3357c2a385b304de357c2a18beb002e0ef45d1812d156501be04881c102a10076048801c80d3138c1138ca0803b0234034801d14422a4c03880c51725007600e8069000601bc4ec8a1d00e2289c0d1808b058228a41cd8c7f01360b84511408b8076001a038c01d00d201bc4ec8015099a2892037c06914b601bc03480c515f901be0348a5b00d201b600a818515f501a603489f700d22984037806900d901be016801d000601a400a82e31542301c5d6406d9a422c6a034c01d00d201b400a89d5015227fa036c069003a275426689fc80d7007c03a40699b820076048801c80cf1414065405d802a06840cf8ab4807711ac00a8468803f152c0ab8542803b2bd44fa81011891006e6af82b50a95005e5a88a79059e2d82003c01d05c205ac003801d002e338c02e801f1b6a0c7c214803b00d2330400a808d0122006c27a84e906ca30e467d82df019d0176003801d0042005a00dc20f003500f614380cc800f007400b816b05c2001a00ec08d003a017400b801502d602441ce800305f6276c29c8aa8803b005c02e801502d601bc00e8ce3013a02040018091073a054c0d1806b146212ec036401d802e0054040816b00de338c02e8003012200f4045801d1462283450b8169073a13fa00ec00301220074073403d800600f40628a2d00ce31fa01ec003007a28d202ec071002e00540378ce301420234051809d0356068402e87bc8147)) (q (ReplayFast.packedGroup 6 0x1d1a00bc009135a05f401c808905de00342148465004e0064044801b0012009c00682ef0852119400b817d108a0a7c01080fb11722a0a013c009135a2b7c6d98ac28037022400d8023000200f417a4023800200342668a9a80370224004801b05ea17442e4858717d6008c6288abb02da102a011c4c90019006e044801b004602dc1cb812500622962011c089003602dc00683971a9a172c2eb8c5301261334546401b8012003400d804705ea172c2e48c5317d631440a0817680370bbc004800d085211944d6817d0036003431683971a9a377439d85cb021e314c34383571be1006e004800d1a9a172c2bc804500460ed419d8488802f05f42a040098012390c68c800900060b944f94009802e0004001800d0112006c0048b7f170e0e5408b401f9be2123c00f400985c6002400d8089002e0fdc0068027099a048c0008003001a2a6c35085cb0ba2314c2bc85e30085009e0008a95120a2e5a004c01b0112005c024802702ce00a46c4800102ce009c00688db11ae2a741c886a108da13fc63b8de90b96002413382890ae204a409380410776162c0e640298002059c0138d891529006e044804b0006003402782f50b96314c01d80ef0052133400d403b8112005c025800d009e0bd42e58c530bae000c01d8253012602dc014404f8112012c00182f50b9a14f408f885b14b9012e0448017001a10a417782bd1a1a305c1d782e30096013c1ca846700bd013e6ba800c8097003417a85cb0b9a314c29e8177157e216c5b34049800200342668a74808f2d8c6d88abc808b0034011802702ce15d2011c00d070a2a0a00bc2e11a32000c1738023002e276c4828a34802f005c01182e7001a011402480eb18c2136c0f4404585ce011200bc02305ce00040018017151e24145c2401780460b9c023804b0006005c550840116a5005e0018017072e0492025c0470093000c5548db116b1011e001800d07a21a3418c80b705ea172c2e485d718a62fac0238c51154237cc5434047801a2ebc2738b76808b0fdc0008003001a048c17a85cb0ba2314c2bc85e302a6010e5f881ad091e104c6ed811b003d00ee00180ff001900c600682f70b96175c6298092805300342668a868047022468c8134803f0c546be4015803e31e2006c00d004600c40018001004600344d880150052127405689bb01a20f5c1cb813706a203844cb4015804600344ce8023001a00044d8802900720bbc00a89bf007626ec72289a90916270201dc023001a0bbc00a89bf07ba3532014c2ef002a008c00689bf1202257a011c003001a2c14006803b0046000c00680890089008e006803b001a000c48089f2802f0ab453b400d801a2644177801505ca00344c980a712d5003600682e50e0e299a006c00d008600a41528dff135a03dc17282ef002a003401482a5008600e46ff84a702fa26b40d5804705c203ac01180490712045463b8469002e156c11d872080930bbc00a81a1157e2a341c8804a808f37fc152817d05de0054023404385ca00340148039094e010c24e818f021e038438382ef002a012402781a11579013e6a685c914d2296423c8a5480932984177801503560e5c3a7404385ca0bbc00a800d00520a944d68039094e0124019819f00860e5c6a685cb0ba217342eb85310a7a01841708c77009e0c641a48c991ac9013e0d08abf05762a32025c73b0e1231dc03e84370d0208fc39e404985de00540068029054a0bbc172817d035626b4023c4690e2d010e0218abc8067067c023402985de105a00cc05f07860c6a007c16d1bd100360198001003200a457d803700020bbc00a849d094e03ac07082e1001a2bf400785c917d631441fa400d95262e445b6800d1671003e17c8a9515d6003c59d403d8b922fac6288a5a80670224014c2ef0132000457d82ef002a00040148a27004a01d42a285cb05d2026c17b4029800224044f8401980022bec0008ad500020bbc00a82ad15f9000600c84cd00010066014870700030064177811d00062974000801905de04741718a68800300cc1778019023a00044b54033899a0004014c019132100060008019005216b418c82f50b96314c177811d120a127c01980eb08ee0dc2019c0290b5a241460f400180660064177811d0382259c44a889112ae068c673800305260bd40428ddd1a36174400080490bc606f42d6860f07720ec46be830d17bd00ce00c82ef120a047401e89d4803300cc001898705de005401989930032012c02780ef00660d1c4c0404f8032012c075849d00660a4c028805d009e016c032896e809f013c29b89a480cb068414980c112fa016e0d08e0300b60de425b405d80a2006402580eb093a0b840198aeb12ea26840d189cf061e160c2bc866280a3022400c404f870625b2025c019011200cc4c580a912d5006602580330031012e480803312b101164828a5c8077000c1778015160d00ce01d804b006634ec0fc403385de0054027804b006600ec075849d05ea17442e485cd0b0e2fac29e805110b60112029ce3b14d1014671d8a82809f0224025c2ef002a00cc01e89fe808b059c0db8a59050e29aa021c2ad14f500ee01d8033805210a414982f5084616b42e585d10b0e178c2bc84f309261094019830d0b3500ce2bc81a10312376c0d983fb006500f6014859e807736fc1778015163500ce01984210b36) (q (ReplayFast.packedGroup 6 0x2411284a5064e0c4c16c80950002001406880d50042009412580c90bbe03c4684400580260254000841d000e096418c8cad19f2176c0028cb88017019c007400980260b74004802105b2004a004c017002a0f941fb82ab001600dc0098019004e0cb402b8009001d005601b8027002e00640058013065a00cc00780310036059c6dc801e801700740058023002200a400b8013074200b400a402985ba004a011c02b0001002e009809700260e840158001005a10a4007800b05b20084663807909ea008c03a8c49111a328c2a585430632124c0b1857d0b7234c415780251c0e0f9a005c02b0002003c009816d0016008c63c854b0b0e0cfc0144033812e004a00ac41d0065001e00a800f002e00ac0038000802b00dc013400f802a003a01bc2db05d2004a019ce1b17b900c62918146802b023c00a402f811200ae04a8012800300044ea4029800229aa013c00114c500960008a548047000452c40218002297200fc00114ad00760008a5a803700045324017800229a200ac00112d5004e000801a80230004533400d80022982003c025069e171c03a801117dd00060038001033e01ea005c4f501da3852003c007012a002a000c001012e001a000c00d0001002e006800a800f001c006c00d012a0b9c0208013007e0b8c00a855319c900562dd8db70071004e00b800d85ba00a402c8366800300044c9400b800227fa003c03d000303140008095002627e4003838b06aa020400e83251c9e000422281ab03461e9c17e87b48003000401080031af2063c0038013010211140d581a100820e2c3a74007810203140064001805e0254040800100e600340058007002a37d40304015810201cc0068013002a0e2c18e8293083a369c16b85af09ba18ac01840159bea0142005c081000201cc0068013000e002c022804701f2013a005c00701020004039800d0026002c05b806500a611140d1805100c20d3c1c5841d1be600542fa84650b8631bc02f400b802602040008073001a002c01f805502ce009c061805c801702040008073001a004c02880610046030c005805a802b10740348d3506320a5424c82bd00650006040801d000e0054000802b00190056023801f0092012c00a804e802700bc04a8063002600bc01b80e90322371c0214037809a004c017806b0076038401b406b98a215442bc8e0700c9018e040802f00e600346fa804c802700bc04a802f00260dd4031806501d2364c0358c510aa2155c62985790b0e178c03684f300b901b60d1841d0c1e10bc10081b505161894265406b80c2008c20e845f05c200ca031c02f010201cc006804d00a731442a88c531be6014a026c013001d00be04080c5005d000601681a300f60002009c0810122004a017c01d001a019c4f88df512b100ae00f8df500c5004e00e809700250076062801c8053001c007401d803a000c6dc802905b227ca014c49513f5007600e8021012e01b40068029063a37d44ad802f05b220ac14d8c4d17fd00a6505840112b90076015802100d603140378029012e0b64006804d003a0f84231844500e236a4286840112be25a4196886a809b068c038840112ce25a420e804c80e310044b1402980de003404b840112c625941a7838b12d2141401482d912bd01be508809712b631442a985bb1b6e0b64506406b85b60082014c627065a16f2000c029000201ac030402b8032019c010802b00db01b42008d2115a901b64c281a3056e0b644c3402b8042019c036801900561004628855305b60b642dd8add1b6e2b5a015c4451302227444c802b074201ac4c88463079a007421d82db063e0b6461c898d065e261c43289948043019c010800e80db019c0368adf0802263a036c067003201b472c898080db00944d6826a80cf025c003401d85860a82006c019003a0254006401d93ee006600c8067012a006c075800f003a00de24e8020803b003c222801d18a2068c010855701de161c0328467061e017a00ec0eb108a31842508021006e03bc03f806500da319400e406d98a215442bc8e0700750086200802080cf000c00c89d512b20b6c16c89f308863114628400180022292032c00115cd018e000896080c300044e2405d80022d7a029c0011621014600089c2809f00044d9404b8002246a024c001123d011e0008b8a808b00045c4404380022bd2020c001161900f60008b1280770004565403980022bfa019c001137100c600089c680530004454402780022d72011c001133d00860008ad8803f000450f401b8002297a00cc097000202ea00bc00101222622007c001131100360008b0a8013096416282251b521212001c9f500030bbc0038009000600044c3400985ca000400684cd12d5000668c8009000204d2004c2ef082e00060008003001e2bcc00682ef001e0bd42e58c530012142a007c2e305de003421480090002119400d8089002e006400f80ef01d606ac0838699001e00040068009152e248c5b7803f010e105414c401f80120034214817d135a0f7c3a089050ead006600b80890045005e00c801702da06846f4401780320224000801702460034004800300660bd40318de91a36172c0b18c53003d006604482f50b922fac029401780360bbc0068429001211940be89ad01d6005c17a80630b9617441d78c530b0e35946f881b709b6318402f8dbb0a4a) (ReplayFast.packedGroup 2 0x28037005e002c00180410002037401c400185ca0002002c08f000300dc01180011ad600240064001801200340148027003a004c00382d904b236a401a82c50012000400b802100220cb4671814519c2006a000c01707160d3c009800704b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18919 : (runProg 6 (evenMask 217) (s18919,get4 s18919 0) p18919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5716 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1399 27),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2670 u36 36) u56 56),Z3818⟩,⟨⟨Z300,(R Z5857 u56 56),Z300,Z300⟩,⟨(R u91 Z1598 91),Z7092,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2941 121),Z5081⟩,⟨⟨(R u80 Z810 80),(R (R Z6222 u10 10) u74 74),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u103 Z2045 103),(R (R Z7259 u10 10) u74 74),(R u103 Z2045 103),(R u103 Z2045 103)⟩,Z3211,(R Z5308 u56 56)⟩,⟨⟨(R Z1041 u88 88),(R (R Z6750 u10 10) u74 74),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2414,Z7737,Z2414,Z2414⟩,Z3545,(R (R Z5477 u22 22) u56 56)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5750,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1455 21),Z6995,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u37 Z2712 37),Z3875⟩,⟨⟨(R Z455 u74 74),Z5986,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1759 u97 97) u102 102),Z7139,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u121 Z2978 121),Z5120⟩,⟨⟨(R u65 Z866 65),Z6550,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z2160,(R (R (R Z7286 u10 10) u74 74) u128 128),Z2160,Z2160⟩,Z3274,(R Z5348 u56 56)⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z6801,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u80 Z2476 80),Z7772,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3593,Z5516⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5778 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1519,Z7014,Z1519,Z1519⟩,(R (R Z2804 u102 102) u117 117),(R Z4957 u22 22)⟩,⟨⟨(R Z644 u5 5),Z6068,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1854,Z7167,Z1854,Z1854⟩,(R Z3100 u128 128),(R Z5156 u36 36)⟩,⟨⟨Z928,(R Z6628 u128 128),Z928,Z928⟩,⟨(R u44 Z2230 44),Z7371,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3359,(R Z5404 u56 56)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z6855 u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2565,(R Z7796 u128 128),Z2565,Z2565⟩,Z3661,(R Z5583 u56 56)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5819 u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1549,(R (R Z7047 u10 10) u74 74),Z1549,Z1549⟩,Z2891,(R Z5020 u36 36)⟩,⟨⟨(R u80 Z699 80),Z6146,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7213 u10 10) u74 74),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,Z3174,Z5191⟩,⟨⟨Z989,Z6723,Z989,Z989⟩,⟨(R Z2353 u38 38),Z7544,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3441,(R Z5443 u22 22)⟩,⟨⟨(R u91 Z1380 91),Z6896,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2593,Z3754,(R Z5665 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5729,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z1403 27),Z6928,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2677,Z3825⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5869 u56 56),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u24 Z1624 24),Z7122,(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R u57 Z2947 57),Z5085⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6368,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u72 Z2056 72),(R (R (R Z7264 u10 10) u74 74) u128 128),(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z3234,(R Z5320 u22 22)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z6756 u10 10) u74 74),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2435,Z7743,Z2435,Z2435⟩,Z3551,(R (R Z5490 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5760 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1495 u85 85),(R Z7000 u128 128),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2753,Z3883⟩,⟨⟨(R u91 Z554 91),Z5999,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7143,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u121 Z2982 121),Z5125⟩,⟨⟨(R Z906 u22 22),(R Z6568 u128 128),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R (R Z7291 u10 10) u74 74) u128 128),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3283,Z5366⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z6830,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2523 121),Z7782,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3615,(R Z5544 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5783 u36 36) u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1533,Z7027,Z1533,Z1533⟩,(R (R Z2829 u39 39) u56 56),Z4979⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z6094,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1865 u108 108),(R (R Z7179 u10 10) u74 74),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3105,(R Z5174 u56 56)⟩,⟨⟨Z932,Z6693,Z932,Z932⟩,⟨(R u44 Z2239 44),Z7523,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3376,(R Z5413 u56 56)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6869,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2574,(R Z7807 u128 128),Z2574,Z2574⟩,Z3689,Z5601⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5833 u56 56),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u27 Z1559 27),(R (R Z7051 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2910 u88 88) u128 128),Z5029⟩,⟨⟨(R u80 Z711 80),Z6162,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7242 u10 10) u74 74),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,Z3192,Z5242⟩,⟨⟨(R u24 Z1002 24),(R Z6730 u128 128),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2374,Z7564,Z2374,Z2374⟩,Z3456,(R Z5459 u22 22)⟩,⟨⟨(R u91 Z1384 91),(R Z6900 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2618,Z3780,Z5690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1423 91),Z6954,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2688,Z3854⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5953,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z7129,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u57 Z2953 57),(R (R Z5092 u22 22) u36 36)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z6394,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u121 Z2093 121),(R (R Z7269 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3260 u128 128),Z5333⟩,⟨⟨Z1141,(R (R Z6761 u10 10) u74 74),Z1141,Z1141⟩,⟨(R u44 Z2440 44),Z7754,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3568,(R Z5494 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5767 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1503,Z7005,Z1503,Z1503⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z4913⟩,⟨⟨(R u80 Z596 80),Z6018,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1789 u36 36),Z7148,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 (R u91 Z3029 91) 121),Z5136⟩,⟨⟨Z916,Z6584,Z916,Z916⟩,⟨(R Z2219 u108 108),Z7347,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3326,(R (R Z5378 u36 36) u56 56)⟩,⟨⟨(R u24 Z1206 24),Z6839,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2547,(R Z7786 u128 128),Z2547,Z2547⟩,Z3633,(R Z5548 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5788 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1539,Z7034,Z1539,Z1539⟩,(R u103 Z2838 103),Z4997⟩,⟨⟨Z671,(R (R Z6102 u10 10) u74 74),Z671,Z671⟩,⟨(R Z1869 u108 108),(R (R (R Z7187 u10 10) u74 74) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z3117 57),Z5178⟩,⟨⟨(R u27 Z941 27),Z6704,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z2285 37),Z7531,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3384,(R Z5426 u22 22)⟩,⟨⟨(R Z1354 u74 74),Z6879,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2583,Z7813,Z2583,Z2583⟩,Z3694,Z5636⟩⟩,⟨⟨⟨Z191,Z5844,Z191,Z191⟩,⟨(R u27 Z1572 27),(R Z7067 u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2931 121),(R Z5038 u56 56)⟩,⟨⟨Z724,(R (R Z6198 u10 10) u74 74),Z724,Z724⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R Z7247 u10 10) u74 74) u128 128),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,Z3202,Z5255⟩,⟨⟨Z1025,Z6740,Z1025,Z1025⟩,⟨(R (R Z2380 u102 102) u109 109),Z7695,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3489,(R Z5463 u22 22)⟩,⟨⟨(R u91 Z1389 91),(R (R Z6907 u10 10) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2642,Z3794,(R Z5703 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5744,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1429 91),Z6988,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2696,Z3864⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5961 u10 10) u74 74),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7134,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2974 121),(R Z5111 u56 56)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6536,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z2117,(R (R Z7280 u10 10) u74 74),Z2117,Z2117⟩,Z3267,Z5337⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z6771,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2447 44),(R Z7762 u128 128),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3575,(R (R Z5505 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5773 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1510,Z7010,Z1510,Z1510⟩,Z2797,Z4925⟩,⟨⟨Z621,(R (R Z6034 u10 10) u74 74),Z621,Z621⟩,⟨(R Z1815 u97 97),Z7158,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z3052,Z5145⟩,⟨⟨Z924,Z6610,Z924,Z924⟩,⟨(R u44 Z2224 44),Z7356,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3351,Z5398⟩,⟨⟨Z1254,Z6848,Z1254,Z1254⟩,⟨Z2558,(R Z7790 u128 128),Z2558,Z2558⟩,Z3642,(R Z5568 u56 56)⟩⟩,⟨⟨⟨Z141,(R Z5798 u56 56),Z141,Z141⟩,⟨Z1543,(R (R Z7042 u10 10) u74 74),Z1543,Z1543⟩,(R u103 Z2849 103),(R Z5008 u56 56)⟩,⟨⟨Z691,Z6130,Z691,Z691⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z7207 u10 10) u74 74),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u121 Z3144 121),(R Z5187 u56 56)⟩,⟨⟨(R u91 Z971 91),(R (R Z6714 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2345,Z7537,Z2345,Z2345⟩,Z3390,(R Z5432 u22 22)⟩,⟨⟨(R Z1358 u74 74),Z6891,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2587,(R Z7817 u128 128),Z2587,Z2587⟩,Z3746,(R Z5649 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z5850,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1590 91),Z7087,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2936 121),(R Z5052 u56 56)⟩,⟨⟨(R u80 Z751 80),(R (R Z6203 u10 10) u74 74),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R Z7253 u10 10) u74 74),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56)⟩,(R Z3206 u128 128),(R Z5294 u56 56)⟩,⟨⟨(R Z1036 u88 88),Z6745,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2398,Z7728,Z2398,Z2398⟩,Z3519,(R (R Z5468 u22 22) u36 36)⟩,⟨⟨(R u91 Z1393 91),(R (R Z6912 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2649,Z3813,(R Z5712 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5720,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z1400 27),Z6923,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2673 u36 36) u56 56),Z3820⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z5858 u56 56),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1606,Z7093,Z1606,Z1606⟩,(R u121 Z2942 121),Z5082⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z6225 u10 10) u74 74),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u103 (R u72 Z2046 72) 103),(R (R Z7261 u10 10) u74 74),(R u103 (R u72 Z2046 72) 103),(R u103 (R u72 Z2046 72) 103)⟩,Z3214,Z5310⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z6753 u10 10) u74 74),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2415,Z7738,Z2415,Z2415⟩,Z3546,(R Z5478 u22 22)⟩⟩,⟨⟨⟨Z35,Z5752,Z35,Z35⟩,⟨Z1470,Z6996,Z1470,Z1470⟩,(R u37 Z2714 37),Z3879⟩,⟨⟨(R u27 Z518 27),Z5990,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1760 u97 97) u102 102),Z7140,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u121 Z2979 121),Z5122⟩,⟨⟨Z883,Z6553,Z883,Z883⟩,⟨(R Z2164 u108 108),(R (R Z7287 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3276,Z5356⟩,⟨⟨(R u24 Z1158 24),Z6804,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7773,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3595,(R Z5532 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5779 u36 36) u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1527,(R Z7015 u128 128),Z1527,Z1527⟩,(R Z2805 u102 102),(R Z4959 u22 22)⟩,⟨⟨Z647,Z6070,Z647,Z647⟩,⟨Z1856,Z7168,Z1856,Z1856⟩,(R (R Z3101 u108 108) u128 128),(R Z5161 u56 56)⟩,⟨⟨Z929,(R Z6672 u128 128),Z929,Z929⟩,⟨(R u44 Z2233 44),Z7383,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3372,Z5405⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6858,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2570,Z7803,Z2570,Z2570⟩,Z3663,Z5591⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5820,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1550,(R (R Z7048 u10 10) u74 74),Z1550,Z1550⟩,Z2897,Z5021⟩,⟨⟨(R u80 Z700 80),Z6150,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7238 u10 10) u74 74),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,Z3178,Z5192⟩,⟨⟨(R u24 Z995 24),Z6726,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z2354 u38 38),Z7555,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3443,(R (R Z5444 u22 22) u36 36)⟩,⟨⟨(R u91 Z1381 91),Z6897,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2594,Z3756,(R Z5671 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5732,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1404 27),Z6949,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2679,Z3830⟩,⟨⟨(R u72 Z383 72),(R Z5870 u56 56),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1629 u16 16),Z7124,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u57 Z2948 57),(R Z5089 u22 22)⟩,⟨⟨(R u80 Z816 80),Z6370,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u72 Z2057 72),(R (R Z7266 u10 10) u74 74),(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z3251,(R Z5321 u22 22)⟩,⟨⟨Z1138,(R (R Z6758 u10 10) u74 74),Z1138,Z1138⟩,⟨(R u44 Z2436 44),Z7745,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3563,(R Z5491 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5761 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1498 u85 85),Z7001,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2758,Z3890⟩,⟨⟨(R u91 Z557 91),Z6006,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1765,(R Z7144 u128 128),Z1765,Z1765⟩,(R u57 (R u27 Z3003 27) 57),Z5127⟩,⟨⟨Z910,Z6570,Z910,Z910⟩,⟨Z2170,(R (R (R Z7292 u10 10) u74 74) u128 128),Z2170,Z2170⟩,(R Z3290 u56 56),(R Z5369 u56 56)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z6833,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2529 121),Z7783,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3619,(R Z5545 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5784 u36 36) u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1534,Z7028,Z1534,Z1534⟩,(R (R Z2830 u39 39) u56 56),Z4986⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6098 u128 128),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1866 u108 108),(R (R Z7180 u10 10) u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3106 57),Z5175⟩,⟨⟨Z933,Z6694,Z933,Z933⟩,⟨(R u44 Z2242 44),Z7526,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3378,(R Z5414 u56 56)⟩,⟨⟨(R Z1328 u10 10),(R Z6873 u128 128),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2577,Z7808,Z2577,Z2577⟩,Z3690,(R Z5604 u56 56)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5834 u56 56),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1560 27),(R (R (R Z7052 u10 10) u74 74) u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2911 u88 88) u128 128),(R Z5032 u56 56)⟩,⟨⟨(R u80 Z712 80),(R Z6166 u128 128),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7243 u10 10) u74 74),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,Z3193,Z5244⟩,⟨⟨Z1005,(R (R Z6731 u10 10) u74 74),Z1005,Z1005⟩,⟨(R (R Z2376 u102 102) u109 109),Z7688,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3460,(R (R Z5460 u22 22) u56 56)⟩,⟨⟨(R u91 Z1385 91),(R (R Z6901 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2619,Z3783,Z5691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5736,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z1424 91),Z6957,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2690,Z3858⟩,⟨⟨(R u72 Z392 72),Z5954,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7131,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2954 57),(R Z5095 u22 22)⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z6398 u128 128),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u121 Z2100 121),(R (R Z7270 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3262 u128 128),Z5334⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R (R Z6762 u10 10) u74 74),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2441 44),Z7757,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3569,(R Z5496 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5770 u36 36) u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1504,Z7006,Z1504,Z1504⟩,Z2790,Z4914⟩,⟨⟨(R u80 Z608 80),Z6022,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u103 Z1797 103),Z7149,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5138 u36 36)⟩,⟨⟨Z920,Z6586,Z920,Z920⟩,⟨(R Z2220 u108 108),Z7351,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3337,(R Z5379 u36 36)⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z6840,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2553,Z7787,Z2553,Z2553⟩,Z3635,(R Z5550 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1540,(R Z7036 u128 128),Z1540,Z1540⟩,(R u103 Z2840 103),Z4999⟩,⟨⟨Z679,Z6114,Z679,Z679⟩,⟨(R Z1870 u108 108),(R (R Z7204 u10 10) u74 74),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z3124 57),Z5180⟩,⟨⟨(R u27 Z945 27),(R Z6706 u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z2291 37),Z7533,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3385,(R Z5428 u22 22)⟩,⟨⟨Z1355,(R Z6882 u128 128),Z1355,Z1355⟩,⟨Z2584,(R Z7814 u128 128),Z2584,Z2584⟩,Z3696,Z5644⟩⟩,⟨⟨⟨Z247,(R Z5847 u56 56),Z247,Z247⟩,⟨(R u91 Z1580 91),Z7084,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2932 121),Z5039⟩,⟨⟨Z739,(R (R Z6200 u10 10) u74 74),Z739,Z739⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z7248 u10 10) u74 74),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,Z3203,(R Z5276 u36 36)⟩,⟨⟨Z1029,Z6742,Z1029,Z1029⟩,⟨(R Z2381 u102 102),Z7699,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3495,(R (R Z5464 u22 22) u36 36)⟩,⟨⟨(R u91 Z1390 91),(R (R Z6908 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2644,Z3799,Z5705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5747 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1430 91),Z6990,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2699,Z3866⟩,⟨⟨(R u65 Z443 65),(R (R Z5962 u10 10) u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7135,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2975 121),Z5115⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6537,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u44 Z2119 44),(R (R Z7281 u10 10) u74 74),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3268,Z5339⟩,⟨⟨(R Z1147 u88 88),Z6795,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2449,(R Z7768 u128 128),Z2449,Z2449⟩,Z3577,(R Z5506 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5774 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1512,Z7011,Z1512,Z1512⟩,(R (R Z2800 u102 102) u117 117),Z4930⟩,⟨⟨Z628,Z6046,Z628,Z628⟩,⟨Z1845,Z7159,Z1845,Z1845⟩,(R u44 Z3069 44),Z5146⟩,⟨⟨Z925,Z6614,Z925,Z925⟩,⟨(R u44 Z2226 44),Z7357,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3352,(R Z5399 u56 56)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6850,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2559,Z7791,Z2559,Z2559⟩,Z3645,Z5574⟩⟩,⟨⟨⟨Z155,Z5799,Z155,Z155⟩,⟨Z1544,(R (R Z7043 u10 10) u74 74),Z1544,Z1544⟩,(R Z2854 u117 117),(R Z5013 u36 36)⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z6131,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7209 u10 10) u74 74),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,Z3158,(R Z5188 u56 56)⟩,⟨⟨(R u91 Z977 91),Z6717,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2348,Z7540,Z2348,Z2348⟩,Z3432,(R (R Z5433 u22 22) u36 36)⟩,⟨⟨(R u27 Z1377 27),Z6892,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2588,Z7835,Z2588,Z2588⟩,Z3749,Z5650⟩⟩,⟨⟨⟨(R u72 Z285 72),Z5851,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1591 91),Z7089,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2938 121),(R Z5053 u56 56)⟩,⟨⟨(R u80 Z753 80),(R (R Z6204 u10 10) u74 74),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7254 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R Z3207 u128 128),Z5295⟩,⟨⟨(R Z1037 u88 88),Z6746,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2401,Z7733,Z2401,Z2401⟩,Z3521,(R (R (R Z5469 u22 22) u36 36) u56 56)⟩,⟨⟨Z1394,(R (R Z6913 u10 10) u74 74),Z1394,Z1394⟩,Z2651,Z3814,(R (R Z5713 u36 36) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5721 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z1401 27),Z6924,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2674,Z3823⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z5863 u56 56),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u24 Z1615 24),Z7118,(R u24 Z1615 24),(R u24 Z1615 24)⟩,(R u121 Z2943 121),Z5083⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z6230 u10 10) u74 74) u128 128),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u103 (R u72 Z2047 72) 103),(R (R Z7262 u10 10) u74 74),(R u103 (R u72 Z2047 72) 103),(R u103 (R u72 Z2047 72) 103)⟩,Z3219,(R Z5316 u22 22)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z6754 u10 10) u74 74),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u103 Z2425 103),Z7739,(R u103 Z2425 103),(R u103 Z2425 103)⟩,Z3548,(R Z5488 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5754 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1476,Z6998,Z1476,Z1476⟩,(R u37 (R u21 Z2716 21) 37),Z3880⟩,⟨⟨(R u27 Z529 27),Z5997,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R (R Z1761 u97 97) u102 102),Z7141,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u121 Z2980 121),(R Z5123 u56 56)⟩,⟨⟨Z898,Z6562,Z898,Z898⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7288 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3277,Z5357⟩,⟨⟨(R u21 Z1164 21),(R Z6805 u128 128),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2490 57),Z7774,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3613,(R Z5538 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5780 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1530,Z7022,Z1530,Z1530⟩,Z2806,(R (R Z4962 u22 22) u56 56)⟩,⟨⟨Z650,Z6086,Z650,Z650⟩,⟨Z1857,(R (R Z7177 u10 10) u74 74),Z1857,Z1857⟩,(R Z3102 u108 108),Z5165⟩,⟨⟨Z930,(R Z6688 u128 128),Z930,Z930⟩,⟨(R u44 Z2235 44),Z7513,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3373,(R Z5408 u56 56)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6860,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2571,Z7804,Z2571,Z2571⟩,Z3666,(R Z5594 u56 56)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5822,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1552,(R (R Z7049 u10 10) u74 74),Z1552,Z1552⟩,(R Z2908 u88 88),Z5022⟩,⟨⟨(R u80 Z701 80),Z6154,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7239 u10 10) u74 74),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z3181,(R Z5204 u56 56)⟩,⟨⟨(R u24 Z1000 24),Z6727,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2367,Z7558,Z2367,Z2367⟩,Z3451,(R (R Z5454 u22 22) u36 36)⟩,⟨⟨(R u91 Z1382 91),Z6898,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2600,Z3763,Z5688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1421 91),Z6950,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2680,Z3835⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5871 u56 56),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u80 Z1635 80),Z7126,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u57 Z2950 57),(R Z5090 u22 22)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6372,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u57 Z2070 57),(R (R Z7267 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z3258 u128 128),Z5329⟩,⟨⟨Z1139,(R (R Z6759 u10 10) u74 74),Z1139,Z1139⟩,⟨Z2437,Z7746,Z2437,Z2437⟩,Z3564,(R Z5492 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5763 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1500,Z7003,Z1500,Z1500⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z4299 u56 56)⟩,⟨⟨(R u91 Z558 91),Z6014,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1787 u36 36) u39 39),Z7146,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u57 (R u27 Z3012 27) 57),Z5131⟩,⟨⟨Z913,Z6572,Z913,Z913⟩,⟨(R u44 Z2175 44),Z7311,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3321,(R Z5376 u36 36)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z6835,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7784,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3620,(R Z5546 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5785 u36 36) u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1535,Z7029,Z1535,Z1535⟩,(R (R Z2831 u39 39) u56 56),Z4989⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6100 u128 128),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1867,(R (R Z7182 u10 10) u74 74),Z1867,Z1867⟩,(R u57 Z3111 57),Z5176⟩,⟨⟨Z934,(R Z6698 u128 128),Z934,Z934⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7529,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3380,(R (R Z5421 u22 22) u36 36)⟩,⟨⟨(R Z1330 u10 10),Z6876,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2579,Z7810,Z2579,Z2579⟩,Z3691,(R Z5616 u36 36)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5839 u56 56),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1565 27),Z7057,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2923 57),Z5033⟩,⟨⟨(R u80 Z713 80),(R (R Z6178 u10 10) u74 74),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u103 Z2009 103),(R (R Z7244 u10 10) u74 74),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3194,(R Z5248 u36 36)⟩,⟨⟨(R u24 Z1008 24),Z6734,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z2377 u102 102) u109 109),Z7691,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3463,(R Z5461 u22 22)⟩,⟨⟨(R u91 Z1387 91),(R (R Z6903 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2621,Z3786,Z5699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1425 91),Z6982,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2691,Z3859⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5955,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7132,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2955 57),(R (R Z5098 u22 22) u56 56)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6526,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u121 Z2106 121),(R (R (R Z7271 u10 10) u74 74) u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3263,Z5335⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R (R (R Z6763 u10 10) u74 74) u128 128),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2443,(R Z7758 u128 128),Z2443,Z2443⟩,Z3570,(R (R Z5503 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5771 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1506,Z7007,Z1506,Z1506⟩,Z2792,(R Z4917 u56 56)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z6026 u128 128),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1800,Z7150,Z1800,Z1800⟩,(R u121 (R u91 Z3040 91) 121),Z5141⟩,⟨⟨Z921,Z6590,Z921,Z921⟩,⟨(R Z2221 u108 108),Z7353,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3339,(R Z5381 u36 36)⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z6846,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2554,Z7788,Z2554,Z2554⟩,Z3639,Z5552⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5792 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1541,(R (R Z7037 u10 10) u74 74),Z1541,Z1541⟩,Z2841,Z5000⟩,⟨⟨Z680,Z6126,Z680,Z680⟩,⟨(R u37 Z1885 37),(R (R Z7205 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z3132 121),Z5184⟩,⟨⟨(R u27 Z954 27),(R Z6710 u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2329,Z7534,Z2329,Z2329⟩,Z3386,(R Z5430 u22 22)⟩,⟨⟨(R Z1356 u74 74),(R (R Z6884 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2585,Z7815,Z2585,Z2585⟩,Z3727,(R Z5647 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z5848 u56 56),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1584 91),Z7085,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2933 121),Z5049⟩,⟨⟨(R Z745 u16 16),(R (R Z6201 u10 10) u74 74),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R Z7249 u10 10) u74 74),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,Z3204,Z5285⟩,⟨⟨Z1031,Z6743,Z1031,Z1031⟩,⟨Z2382,Z7701,Z2382,Z2382⟩,Z3496,(R (R Z5466 u22 22) u36 36)⟩,⟨⟨(R u91 Z1391 91),(R (R Z6909 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2646,Z3810,(R Z5710 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5748 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1446,Z6992,Z1446,Z1446⟩,(R u37 Z2703 37),Z3868⟩,⟨⟨(R u65 Z447 65),(R (R Z5963 u10 10) u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7136 u128 128),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2976 121),Z5116⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6538,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u44 Z2128 44),(R (R (R Z7282 u10 10) u74 74) u128 128),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3270,Z5346⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),Z6797,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u44 Z2452 44),Z7770,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3579,(R Z5507 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R Z5775 u36 36) u56 56),Z88,Z88⟩,⟨Z1513,Z7012,Z1513,Z1513⟩,(R (R Z2802 u102 102) u117 117),Z4935⟩,⟨⟨(R Z640 u5 5),Z6062,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1847,Z7161,Z1847,Z1847⟩,Z3074,Z5147⟩,⟨⟨Z926,Z6618,Z926,Z926⟩,⟨(R u44 Z2227 44),(R Z7361 u128 128),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3353,Z5401⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6853,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2560,(R Z7793 u128 128),Z2560,Z2560⟩,Z3647,(R Z5581 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5811 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1545,(R (R Z7044 u10 10) u74 74),Z1545,Z1545⟩,Z2886,(R Z5014 u36 36)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z6134,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z7210 u10 10) u74 74),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,Z3172,(R Z5189 u56 56)⟩,⟨⟨(R u91 Z982 91),Z6721,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2350 u38 38),Z7541,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3433,(R Z5436 u22 22)⟩,⟨⟨(R u91 Z1378 91),Z6893,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2589,(R Z7836 u128 128),Z2589,Z2589⟩,Z3750,Z5656⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5852,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1592 91),Z7090,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2939 121),Z5070⟩,⟨⟨(R u80 Z754 80),(R (R Z6214 u10 10) u74 74),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u103 Z2042 103),(R (R Z7255 u10 10) u74 74),(R u103 Z2042 103),(R u103 Z2042 103)⟩,(R Z3208 u128 128),Z5300⟩,⟨⟨(R Z1038 u88 88),(R Z6747 u128 128),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2403 u39 39),Z7735,(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3524,(R (R Z5470 u22 22) u36 36)⟩,⟨⟨(R u27 Z1397 27),(R (R Z6914 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2656,Z3816,(R Z5714 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5727,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1402 27),Z6927,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2675,Z3824⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z5864 u56 56),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u24 Z1621 24),Z7119,(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u121 Z2945 121),(R Z5084 u56 56)⟩,⟨⟨(R u80 Z813 80),Z6362,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z2054,(R (R Z7263 u10 10) u74 74),Z2054,Z2054⟩,Z3221,(R (R Z5317 u22 22) u36 36)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z6755 u10 10) u74 74),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R Z2431 u109 109),(R Z7740 u128 128),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3550,(R Z5489 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5757 u36 36) u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1494 u85 85),Z6999,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨⟨(R u91 Z548 91),Z5998,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1762 u97 97),Z7142,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2981 121),Z5124⟩,⟨⟨(R Z904 u22 22),(R Z6566 u128 128),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R (R Z7289 u10 10) u74 74) u128 128),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3280,Z5360⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z6829,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2516 121),(R Z7775 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3614,(R Z5542 u36 36)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5782 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1531,Z7025,Z1531,Z1531⟩,(R (R Z2827 u39 39) u56 56),(R Z4963 u22 22)⟩,⟨⟨(R Z665 u69 69),Z6090,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1860,(R (R Z7178 u10 10) u74 74),Z1860,Z1860⟩,(R (R Z3103 u108 108) u128 128),Z5173⟩,⟨⟨Z931,Z6690,Z931,Z931⟩,⟨(R u44 Z2236 44),Z7522,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3375,(R Z5412 u56 56)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6862 u128 128),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2573,Z7805,Z2573,Z2573⟩,Z3670,Z5595⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5832 u56 56),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u27 Z1558 27),(R (R Z7050 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2909 u88 88) u128 128),Z5026⟩,⟨⟨Z706,Z6158,Z706,Z706⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7240 u10 10) u74 74),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z3183,(R Z5215 u22 22)⟩,⟨⟨(R u24 Z1001 24),Z6728,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2371,Z7559,Z2371,Z2371⟩,Z3452,(R Z5457 u22 22)⟩,⟨⟨(R u91 Z1383 91),Z6899,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2616,Z3776,(R Z5689 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5734 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1422 91),Z6951,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2686,Z3839⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5879,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u80 Z1644 80),Z7128,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u57 Z2951 57),(R Z5091 u22 22)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6390,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u57 Z2076 57),(R (R Z7268 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z3259 u128 128),(R Z5330 u36 36)⟩,⟨⟨Z1140,(R (R Z6760 u10 10) u74 74),Z1140,Z1140⟩,⟨Z2438,(R Z7747 u128 128),Z2438,Z2438⟩,Z3566,(R Z5493 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5765 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1501,Z7004,Z1501,Z1501⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z4909⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z6016,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R (R Z1788 u36 36) u39 39),Z7147,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u57 (R u27 Z3014 27) 57),Z5135⟩,⟨⟨Z914,Z6580,Z914,Z914⟩,⟨(R Z2217 u108 108),Z7312,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3322,(R Z5377 u36 36)⟩,⟨⟨(R Z1199 u88 88),Z6837,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2541,Z7785,Z2541,Z2541⟩,Z3632,(R (R Z5547 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5787 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1537,(R Z7030 u128 128),Z1537,Z1537⟩,Z2837,Z4995⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6101 u10 10) u74 74),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1868 u108 108),(R (R Z7186 u10 10) u74 74),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u57 Z3112 57),Z5177⟩,⟨⟨Z935,Z6702,Z935,Z935⟩,⟨(R u37 Z2278 37),(R Z7530 u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3382,(R Z5424 u22 22)⟩,⟨⟨Z1344,(R Z6877 u128 128),Z1344,Z1344⟩,⟨Z2580,(R Z7811 u128 128),Z2580,Z2580⟩,Z3692,(R Z5634 u56 56)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5843 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1570 27),Z7058,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2929 57),Z5037⟩,⟨⟨Z717,(R (R Z6194 u10 10) u74 74),Z717,Z717⟩,⟨Z2011,(R (R Z7245 u10 10) u74 74),Z2011,Z2011⟩,Z3201,Z5251⟩,⟨⟨Z1018,Z6737,Z1018,Z1018⟩,⟨(R (R Z2379 u102 102) u109 109),Z7693,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3465,(R Z5462 u22 22)⟩,⟨⟨(R u91 Z1388 91),(R (R Z6906 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2641,Z3789,(R Z5702 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5739 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1427 91),Z6983,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2695,Z3861⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5958,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1712,Z7133,Z1712,Z1712⟩,(R u121 Z2973 121),Z5103⟩,⟨⟨(R u80 Z826 80),Z6534,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7279 u10 10) u74 74),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3265,(R Z5336 u56 56)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z6770,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 Z2446 44),Z7761,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3572,(R (R Z5504 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5772 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1507,(R Z7008 u128 128),Z1507,Z1507⟩,Z2794,Z4918⟩,⟨⟨Z618,Z6030,Z618,Z618⟩,⟨(R u103 Z1808 103),(R Z7151 u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 (R u91 Z3041 91) 121),(R Z5144 u56 56)⟩,⟨⟨Z922,(R Z6600 u128 128),Z922,Z922⟩,⟨Z2222,Z7354,Z2222,Z2222⟩,Z3341,Z5391⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z6847 u128 128),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2557,Z7789,Z2557,Z2557⟩,Z3641,Z5567⟩⟩,⟨⟨⟨Z139,Z5793,Z139,Z139⟩,⟨Z1542,(R (R Z7039 u10 10) u74 74),Z1542,Z1542⟩,(R u103 Z2842 103),Z5007⟩,⟨⟨Z681,Z6129,Z681,Z681⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z7206 u10 10) u74 74),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R u121 Z3138 121),Z5185⟩,⟨⟨(R u91 Z967 91),Z6713,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2339,Z7536,Z2339,Z2339⟩,Z3388,(R Z5431 u22 22)⟩,⟨⟨(R Z1357 u74 74),Z6887,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2586,(R Z7816 u128 128),Z2586,Z2586⟩,Z3743,(R Z5648 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z5849 u56 56),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1586 91),Z7086,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2934 121),(R Z5051 u56 56)⟩,⟨⟨(R Z747 u16 16),(R (R Z6202 u10 10) u74 74),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z7251 u10 10) u74 74),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,(R Z3205 u128 128),Z5293⟩,⟨⟨Z1035,Z6744,Z1035,Z1035⟩,⟨Z2386,Z7703,Z2386,Z2386⟩,Z3517,(R (R Z5467 u22 22) u36 36)⟩,⟨⟨(R u91 Z1392 91),(R (R Z6911 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2647,Z3811,(R Z5711 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5749 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1447,Z6993,Z1447,Z1447⟩,(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨⟨(R u65 Z450 65),Z5974,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1752,Z7137,Z1752,Z1752⟩,(R u121 Z2977 121),(R Z5117 u36 36)⟩,⟨⟨(R u65 Z859 65),Z6539,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z2148,(R (R Z7283 u10 10) u74 74),Z2148,Z2148⟩,Z3271,Z5347⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z6798,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u80 Z2465 80),Z7771,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3589,(R Z5508 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5776 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1516,Z7013,Z1516,Z1516⟩,(R (R Z2803 u102 102) u117 117),(R Z4948 u56 56)⟩,⟨⟨(R Z643 u5 5),Z6066,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1848,Z7165,Z1848,Z1848⟩,(R (R Z3099 u108 108) u128 128),(R Z5155 u36 36)⟩,⟨⟨Z927,Z6623,Z927,Z927⟩,⟨(R u44 Z2229 44),Z7366,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3357,Z5402⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6854,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2563,(R Z7795 u128 128),Z2563,Z2563⟩,Z3649,(R Z5582 u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5813 u56 56),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1546,(R (R Z7045 u10 10) u74 74),Z1546,Z1546⟩,Z2888,(R Z5018 u36 36)⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z6138,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z7211 u10 10) u74 74),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z3173,Z5190⟩,⟨⟨Z985,Z6722,Z985,Z985⟩,⟨(R Z2351 u38 38),Z7543,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3437,(R Z5441 u22 22)⟩,⟨⟨(R u91 Z1379 91),Z6895,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2590,Z3752,(R Z5659 u56 56)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5853 u56 56),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1597 91),Z7091,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2940 121),Z5076⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z6218 u10 10) u74 74),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u103 (R u72 Z2044 72) 103),(R (R Z7257 u10 10) u74 74),(R u103 (R u72 Z2044 72) 103),(R u103 (R u72 Z2044 72) 103)⟩,(R Z3210 u128 128),(R Z5307 u56 56)⟩,⟨⟨(R Z1040 u88 88),(R (R Z6748 u10 10) u74 74),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2404 u39 39),Z7736,(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3525,(R Z5474 u22 22)⟩,⟨⟨(R u27 Z1398 27),(R (R Z6915 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2662,Z3817,(R Z5715 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18919 ok18919)
