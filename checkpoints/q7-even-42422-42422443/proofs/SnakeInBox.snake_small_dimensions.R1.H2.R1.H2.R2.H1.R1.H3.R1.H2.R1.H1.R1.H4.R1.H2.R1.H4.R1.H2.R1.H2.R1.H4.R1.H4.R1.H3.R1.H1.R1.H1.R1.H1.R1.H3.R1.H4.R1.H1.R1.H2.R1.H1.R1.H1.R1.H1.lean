import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 15570108484) (lf 57349)) (node (lf 7315365933) (lf 131956428505155) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553853078) (lf 126457259802652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 1117024664016584800) (lf 8389566517) (lf 8389566517))) (node (node (lf 147337511018500) (lf 107212584484888) (lf 8191345245313766752282) (lf 147337511018500)) (node (lf 8120639529) (lf 1134999474738790440) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 8412724190796216795166) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719085) (lf 12013043760) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 981886983751221386) (lf 878297596123529256) (lf 108857020432452) (lf 981886983751221386)) (node (lf 4228243487) (lf 1008889885857382424) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 1135039058768003112) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141303419248833) (lf 1152996279988027400) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1008911880453030032) (lf 864793392365174842) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 127556839325832) (lf 963857187447488540) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091627) (lf 1080969475765305396) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506487) (lf 8191246158425383026700) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597587) (lf 3441021) (lf 17180917840) (lf 1597587)) (node (lf 15973466287) (lf 1144039662764933220) (lf 15973466287) (lf 15973466287)) (node (lf 6241869851) (lf 1144031961552699420) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 98415417884680) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 131954482806808) (lf 990879885126303776) (lf 1204243)) (node (lf 855787295844221082) (lf 1026916382216585262) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338129) (lf 9371720700947792756776) (lf 6510338129) (lf 6510338129)) (node (lf 2089087) (lf 127555362160708) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1116999921246863400) (lf 1044957166320730180) (lf 1302559)) (node (lf 35738222010417) (lf 6641584554839210524696) (lf 35738222010417) (lf 35738222010417)) (node (lf 57731273498665) (lf 1080969475228434476) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227913) (lf 9395896332) (lf 3227913) (lf 3227913))) (node (node (lf 6912598055) (lf 109964250579008) (lf 6912598055) (lf 6912598055)) (node (lf 1925327) (lf 131952669949980) (lf 1925327) (lf 1925327)) (node (lf 69826438324327) (lf 9150593969139103825978) (lf 69826438324327) (lf 69826438324327)) (node (lf 3195205) (lf 8781695091172493295628) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 92368641548328) (lf 6936696432321592819738) (lf 11208302727)) (node (lf 1482805) (lf 86871082516508) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 1135043453861691420) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 1071955127001006092) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 117660831105052) (lf 9445804910420125663264) (lf 2080579607)) (node (lf 35738221977645) (lf 126457260146790) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212065) (lf 900822191330246696) (lf 123710025212065) (lf 123710025212065)) (node (lf 2105473) (lf 76974940848136) (lf 2105473) (lf 2105473))) (node (node (lf 999903581619609754) (lf 1035935128222482476) (lf 1071978764487606352) (lf 999903581619609754)) (node (lf 869299194305118368) (lf 7896044216647034552344) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789388457) (lf 9298167914032467279916) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522845) (lf 8781343810401557757964) (lf 3522845) (lf 3522845))) (node (node (lf 57727649128457) (lf 123158725681248) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 837765192095219740) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107241) (lf 1008922878186094676) (lf 132507192107241) (lf 132507192107241)) (node (lf 3293521) (lf 10737975328) (lf 3293521) (lf 3293521)))) (node (node (node (lf 110510650499205) (lf 117660831580246) (lf 8560136011600552755226) (lf 110510650499205)) (node (lf 1564839) (lf 954849992085504030) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 8264952079822667284510) (lf 1826911) (lf 1826911)) (node (lf 70926889607277) (lf 14899634270) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10805780617) (lf 864777999202385950) (lf 127550328799280) (lf 10805780617)) (node (lf 106115557138605) (lf 1144037460319125600) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971973) (lf 131954818482216) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304359002305) (lf 7305604282303086018568) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10625756967207516225560) (lf 1116999921649516590) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630279) (lf 9150548914451132366872) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 1080981569990737966) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 1062926485121531916) (lf 3309867) (lf 3309867))) (node (node (lf 4094042157) (lf 1135023663659057236) (lf 4094042157) (lf 4094042157)) (node (lf 8043744303020015894674) (lf 1116991671687872540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 138554572865660) (lf 2023651) (lf 2023651)) (node (lf 3408231) (lf 15838576688) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 13288210502) (lf 1106053)) (node (lf 12617883788) (lf 1135030264486920288) (lf 12617883788) (lf 12617883788)) (node (lf 5839167513) (lf 139651399532572) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 1080990369707769956) (lf 16712114405) (lf 16712114405))) (node (node (lf 112711552868493) (lf 878297595049787416) (lf 87965494018080) (lf 112711552868493)) (node (lf 12416622745) (lf 864785696119324716) (lf 12416622745) (lf 12416622745)) (node (lf 140202699514015) (lf 9150611968144450551838) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304224653501) (lf 103366106054716) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129505521691) (lf 864783491928686632) (lf 1062958370958917700) (lf 51129505521691)) (node (lf 12953575599) (lf 1116976278524887064) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643239) (lf 6862999537914772619308) (lf 128108608643239) (lf 128108608643239)) (node (lf 9482770506746634698944) (lf 1044909887320621064) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 6778363945) (lf 954870335869190202) (lf 6778363945) (lf 6778363945)) (node (lf 647235) (lf 1116979577059786780) (lf 647235) (lf 647235)) (node (lf 132507057823949) (lf 9150620987438333214772) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440955) (lf 999876089399083020) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73733) (lf 3383707) (lf 140752253354076) (lf 73733)) (node (lf 35737416622121) (lf 1144040762276560998) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 1117015860944044060) (lf 14967087323) (lf 14967087323)) (node (lf 2023655) (lf 1071955126732570632) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 86870746972188) (lf 891800692518862880) (lf 10403111059)) (node (lf 1126004372998078618) (lf 864793392700719162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 9150368779262130241576) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358985967) (lf 1153057307581481030) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10551816850933027127318) (lf 878297596391964716) (lf 1062958370958999622) (lf 10551816850933027127318)) (node (lf 70922862534705) (lf 1080956279746527256) (lf 70922862534705) (lf 70922862534705)) (node (lf 1621361843598295080) (lf 131954818514988) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3244301) (lf 129751768203276) (lf 3244301) (lf 3244301))) (node (node (lf 15503532199) (lf 1026926277485690944) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 810742494416699420) (lf 1925339) (lf 1925339)) (node (lf 140203907735787) (lf 9150620990736868098106) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342661) (lf 103364428267546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 891803995751907463) (lf 95667176431662) (lf 8191075029336124031002) (lf 891803995751907463)) (node (lf 1098981675520925874) (lf 102264245534748) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718556701) (lf 900812295054360606) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 417840) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671562903) (lf 125357412614172) (lf 1062952873400696880) (lf 10671562903)) (node (lf 68723839311901) (lf 1008922874427998292) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 1080966176425066536) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023808609) (lf 9127198728) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 18144022470681) (lf 1116999921515298860) (lf 8707863122861712195676) (lf 18144022470681)) (node (lf 1153027620231119008) (lf 9150422813661565763608) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803273) (lf 9372062976718496792620) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490079) (lf 8117288045344570212364) (lf 3490079) (lf 3490079))) (node (node (lf 101166412513416) (lf 16107765955) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040714439) (lf 963865983540641820) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990184) (lf 1008923977697722454) (lf 132507124990184) (lf 132507124990184)) (node (lf 3277149) (lf 122056528871456) (lf 3277149) (lf 3277149)))) (node (node (node (lf 110512261177481) (lf 125357412974692) (lf 990876586591420442) (lf 110512261177481)) (node (lf 2023591) (lf 1116979578671136798) (lf 2023591) (lf 2023591)) (node (lf 69825364451415) (lf 9297969747952281223198) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889361469) (lf 15973376110) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 828750302635278472) (lf 963877533244899358) (lf 1062970465587003440) (lf 828750302635278472)) (node (lf 1135012671898730676) (lf 139654084034686) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7315693637) (lf 1080980470076440616) (lf 7315693637) (lf 7315693637)) (node (lf 141304358904033) (lf 74771354484744) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 123705863954585) (lf 878307492533633076) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 9150593950447406153752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 1080990366083891246) (lf 16040960235) (lf 16040960235)) (node (lf 3260721) (lf 8117414146134136815628) (lf 3260721) (lf 3260721))) (node (node (lf 368653) (lf 1008923977362178134) (lf 368653) (lf 368653)) (node (lf 16443482325) (lf 1026922976333217820) (lf 16443482325) (lf 16443482325)) (node (lf 2056371) (lf 1080990368634028116) (lf 2056371) (lf 2056371)) (node (lf 3228009) (lf 108864268189756) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 129755660517446) (lf 1597573)) (node (lf 129754989961356) (lf 131956697292900) (lf 129754989961356) (lf 129754989961356)) (node (lf 8120967253) (lf 1135023662652096540) (lf 8120967253) (lf 8120967253)) (node (lf 16980549845) (lf 1117024664419237990) (lf 16980549845) (lf 16980549845))) (node (node (lf 918828891648401546) (lf 878307490654584856) (lf 1044923081459892256) (lf 918828891648401546)) (node (lf 16711688377) (lf 1008900884195442732) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 1117024659587399710) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664395965) (lf 1044938479656304700) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537319477261) (lf 963877533915988008) (lf 122052099571780) (lf 33537319477261)) (node (lf 12819325087) (lf 6641539518842936737816) (lf 12819325087) (lf 12819325087)) (node (lf 127008828350631) (lf 900822191598682156) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227907) (lf 9445732839631948070920) (lf 3227907) (lf 3227907))) (node (node (lf 1315079681447624708) (lf 1026922978950807610) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 1486246157188972610) (lf 810740295393411100) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127590573) (lf 1117002671233892410) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277117) (lf 1152998479011381260) (lf 3277117) (lf 3277117)))) (node (node (node (lf 565253) (lf 3211649) (lf 140752387571806) (lf 565253)) (node (lf 1369129474381430828) (lf 1135043454868357240) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967070931) (lf 1117018059967332380) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 1112473779751305228) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295670937) (lf 107214463729692) (lf 1153009474127659040) (lf 14295670937)) (node (lf 35738222026781) (lf 131953878761530) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321697) (lf 7084360464600666636328) (lf 6510321697) (lf 6510321697)) (node (lf 141304358756543) (lf 135805658841168) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282395) (lf 864785695783780396) (lf 8781650087062056714310) (lf 105014166282395)) (node (lf 96718788228421268288241696) (lf 6862972505321892069400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 128108608659625) (lf 8265096202707324796972) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408153) (lf 693631311650439180) (lf 3408153) (lf 3408153))) (node (node (lf 15503581351) (lf 1116998270033264704) (lf 15503581351) (lf 15503581351)) (node (lf 15906611405) (lf 954857684640038940) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 9298276008120105762874) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342663) (lf 120956614574106) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188972292462395396) (lf 107214867136570) (lf 846761396367917082) (lf 1188972292462395396)) (node (lf 1515699) (lf 123154966773788) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 7822194193255813709854) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 557107) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 136348770959388) (lf 122052099473456) (lf 14429642887)) (node (lf 95509714830349899919687724) (lf 1144030863249358932) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140752589652128) (lf 8265006128515753967656) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889590849) (lf 9127460872) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53328528793625) (lf 878307492130979886) (lf 9445804943405474496604) (lf 53328528793625)) (node (lf 581699) (lf 963880281621315608) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 7822257252446690033710) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326241) (lf 8781370831999322030092) (lf 3326241) (lf 3326241))) (node (node (lf 127555698237576) (lf 963886881576763476) (lf 127555698237576) (lf 127555698237576)) (node (lf 22549241934) (lf 1116988373152940060) (lf 22549241934) (lf 22549241934)) (node (lf 1007715) (lf 1135030264822464608) (lf 1007715) (lf 1007715)) (node (lf 3211615) (lf 140748226822176) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7379454313395251101828) (lf 16107724944) (lf 1153006175592677402) (lf 7379454313395251101828)) (node (lf 4362543157) (lf 810740301567524904) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 8486340030305348829214) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 135800021352474) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738724379) (lf 131954482855966) (lf 1062977062656868400) (lf 50031738724379)) (node (lf 1564735) (lf 711652306021744664) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611234) (lf 1080987067146305576) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224751841) (lf 1044909887320358920) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 106113677861009) (lf 1026919680415924276) (lf 106113677861009) (lf 106113677861009)) (node (lf 8486466157489772093634) (lf 9150611964845915668504) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846282987) (lf 1135039059170656302) (lf 16846282987) (lf 16846282987)) (node (lf 3424565) (lf 891789696731480076) (lf 3424565) (lf 3424565))) (node (node (lf 7315234829) (lf 131955758227542) (lf 7315234829) (lf 7315234829)) (node (lf 52232641470535) (lf 1135009369000722460) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 8412724221582542372950) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3244397) (lf 127555966140476) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 14898937936) (lf 1204363)) (node (lf 61026184060967) (lf 1117018065000661092) (lf 61026184060967) (lf 61026184060967)) (node (lf 1549304248956272724) (lf 1035945568885194780) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443416757) (lf 1144050660901109880) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731932296) (lf 1008913529116033048) (lf 8560136014899087638560) (lf 9731932296)) (node (lf 1531963) (lf 1135001673762045996) (lf 1531963) (lf 1531963)) (node (lf 6510338141) (lf 6862963506918730334248) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345000124) (lf 12013142084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10478020867438799962124) (lf 1035935127954047016) (lf 140746078945348) (lf 10478020867438799962124)) (node (lf 17114325151) (lf 8412426949922274918424) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 1080966176693501996) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 9395634188) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927599370633220) (lf 1116999922454822970) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1925325) (lf 954855485616750620) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 8265105217603160948794) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3440961) (lf 8560289126291302236172) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 9664815132) (lf 130857722298476) (lf 1543577607)) (node (lf 1482931) (lf 1144052853146370172) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 1135033558256893980) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 990890333708189708) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954862087250788484) (lf 13422911516) (lf 9445723845626832846880) (lf 954862087250788484)) (node (lf 68723570860085) (lf 1026926277821235264) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838161) (lf 9150395800859894513704) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106302) (lf 1071977669606621276) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218076311) (lf 1008900883859898412) (lf 1044956066809086032) (lf 122606218076311)) (node (lf 141300197744801) (lf 8412526029114077249560) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915977) (lf 8265105209906579554348) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244315) (lf 8117261023746805940236) (lf 3244315) (lf 3244315))) (node (node (lf 3825606697) (lf 1144019867797536832) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 1116987273641295900) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 9371954901322555981888) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342667) (lf 130852219371546) (lf 3342667) (lf 3342667)))) (node (node (node (lf 110510650499207) (lf 13423370384) (lf 999883785980215322) (lf 110510650499207)) (node (lf 2023609) (lf 138548129792028) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520916) (lf 7895990176750040891422) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 13289021510) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598984) (lf 139647305891868) (lf 1062958370958917680) (lf 10330428900450345598984)) (node (lf 106115557187757) (lf 1026943870007279712) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504007331) (lf 9371810772940340330536) (lf 15504007331) (lf 15504007331)) (node (lf 14167680481138641207360) (lf 129751499767816) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 53330676293657) (lf 1026916381881040942) (lf 53330676293657) (lf 53330676293657)) (node (lf 1459221260487139394) (lf 7896161310237346398232) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9150666052578913616040) (lf 1080966176827719726) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326245) (lf 76971183046668) (lf 3326245) (lf 3326245))) (node (node (lf 1342130966965370924) (lf 1026937276360065108) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5839167571) (lf 963869282075574300) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1135032463845720164) (lf 2056437) (lf 2056437)) (node (lf 3375461) (lf 655408) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155211) (lf 138551552508028) (lf 999883785980477466) (lf 1155211)) (node (lf 4362543145) (lf 954855489643642920) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 1080980469405351966) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768189) (lf 846775146974248992) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10404369013426366930962) (lf 1135014319085289502) (lf 1062952873400762428) (lf 10404369013426366930962)) (node (lf 8523358271) (lf 837753097467166744) (lf 8523358271) (lf 8523358271)) (node (lf 134156258156770) (lf 9298185926231953539112) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304224555201) (lf 74772159954952) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 864779649745617040) (lf 1116991672963498036) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8486466157489704943750) (lf 9298275989428408090648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639370194860933164) (lf 8264979113515059462196) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3359031) (lf 1044912086343778316) (lf 3359031) (lf 3359031))) (node (node (lf 33538393350157) (lf 1144031966183538774) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609976533143) (lf 1135012667535654940) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 1080989269927690336) (lf 8121131093) (lf 8121131093)) (node (lf 3211631) (lf 13288128580) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 15838576708) (lf 155655)) (node (lf 7315234829) (lf 131956429316192) (lf 7315234829) (lf 7315234829)) (node (lf 9076798001593970114710) (lf 16107765788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 1135039062526099552) (lf 7852564533) (lf 7852564533))) (node (node (lf 147337511141389) (lf 711652308504789016) (lf 8560280126788628873242) (lf 147337511141389)) (node (lf 8120639513) (lf 783720902826508332) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 8486511167091189219358) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719069) (lf 16576446512) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618172539877081226) (lf 878300894658461736) (lf 990900775847247940) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 1026904284635299864) (lf 8523341871) (lf 8523341871)) (node (lf 108203214755541699262988326) (lf 9298275998224501112872) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482770506747171700960) (lf 8191246156226359771144) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15235080355) (lf 878307492936286266) (lf 15235080355) (lf 15235080355)) (node (lf 127556839325832) (lf 1008893184392282140) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057873069) (lf 8486511179185817124916) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522871) (lf 8707754992490189996044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3473789) (lf 127558113624156) (lf 1597603)) (node (lf 130854635823270) (lf 131956831969382) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376087635) (lf 1026943867054456860) (lf 6376087635) (lf 6376087635)) (node (lf 974935) (lf 846775145363636232) (lf 974935) (lf 974935))) (node (node (lf 1237139) (lf 1116999920173121560) (lf 999887084515262496) (lf 1237139)) (node (lf 1126004373065261234) (lf 131953073455150) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838175) (lf 6641611585233067819048) (lf 8657838175) (lf 8657838175)) (node (lf 70927023726687) (lf 135805256138820) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52229017165851) (lf 1134999473396146216) (lf 1071978764487606340) (lf 52229017165851)) (node (lf 35738221944865) (lf 6862945483724127797272) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500754985) (lf 963880282963492908) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326217) (lf 120955675049996) (lf 3326217) (lf 3326217))) (node (node (lf 11342766243) (lf 954870336271843392) (lf 11342766243) (lf 11342766243)) (node (lf 1695883) (lf 1116985074618007580) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 9298167921729048674362) (lf 69826438291503) (lf 69826438291503)) (node (lf 3227973) (lf 9445777877827245113356) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 107213659177000) (lf 720660607338283034) (lf 13355786375)) (node (lf 11363716799950966136882) (lf 92368640737308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057749) (lf 1144050653250650140) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 12013748250) (lf 8523849851) (lf 8523849851))) (node (node (lf 5838675991) (lf 123154631229468) (lf 103358656905264) (lf 5838675991)) (node (lf 35738221977629) (lf 16107765904) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490593) (lf 7822257249148155150376) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841401) (lf 630578717843881992) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 999903581619609750) (lf 131952939196460) (lf 1153043558988234832) (lf 999903581619609750)) (node (lf 1153027620231151800) (lf 8264979098121896673304) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835899593) (lf 9371954890327439704108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 720652909414711308) (lf 3359007) (lf 3359007))) (node (node (lf 89464347826477860678582280) (lf 125357748478052) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449731143) (lf 864786790262095900) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363565) (lf 1026937276695609428) (lf 141303419363565) (lf 141303419363565)) (node (lf 3342673) (lf 108862389141536) (lf 3342673) (lf 3342673)))) (node (node (node (lf 92919001325701) (lf 123154967126112) (lf 8707709964190497603610) (lf 92919001325701)) (node (lf 1564823) (lf 963857191340261406) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 8412526032412612132894) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019293) (lf 15570722920) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12416458905) (lf 878307491057238046) (lf 130849266335792) (lf 12416458905)) (node (lf 139101174472885) (lf 131956697333860) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315726437) (lf 1117002670025932840) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969585) (lf 693629114774667272) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10625756967207516209176) (lf 1135014320159031342) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56630687948871) (lf 9298122867041077215256) (lf 56630687948871) (lf 56630687948871)) (node (lf 893035) (lf 8486511175887282241582) (lf 893035) (lf 893035)) (node (lf 3326251) (lf 1071933684510490636) (lf 3326251) (lf 3326251))) (node (node (lf 3288702989) (lf 1135023667417153620) (lf 3288702989) (lf 3288702989)) (node (lf 1744981) (lf 864793387331960860) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8265105231896812109908) (lf 2023635) (lf 2023635)) (node (lf 3457383) (lf 15972810800) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 120959567364166) (lf 1138821)) (node (lf 15839232173) (lf 1144037459983581280) (lf 15839232173) (lf 15839232173)) (node (lf 8120967255) (lf 1026937269984591900) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 9150621013826612281444) (lf 16712114389) (lf 16712114389))) (node (node (lf 774698310208405636) (lf 810731505138958360) (lf 87966299324448) (lf 774698310208405636)) (node (lf 16711622837) (lf 109962706681900) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 1080990365010149406) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224522429) (lf 135802303053884) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537051025421) (lf 878307491728326696) (lf 1071965570347876420) (lf 33537051025421)) (node (lf 12953575583) (lf 1134990677302804504) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 7084360466799689891884) (lf 131407277777095) (lf 131407277777095)) (node (lf 9482770504547611443392) (lf 8191345235418162102280) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 6778429481) (lf 963877535123947578) (lf 6778429481) (lf 6778429481)) (node (lf 745551) (lf 1134993975837704220) (lf 745551) (lf 745551)) (node (lf 132507057823917) (lf 9298276004821570879540) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506491) (lf 1044912086343876620) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 127558247841886) (lf 4630585349)) (node (lf 35737416605737) (lf 136355549569144) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853203) (lf 1135030259721961500) (lf 14832853203) (lf 14832853203)) (node (lf 2023639) (lf 12013633548) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 107213658325020) (lf 990879885126402080) (lf 14161240211)) (node (lf 1548349) (lf 109963646206010) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 9297942731852075089960) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985951) (lf 135805256138832) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 86441664369572614550798358) (lf 878300894926897196) (lf 1071965570347958342) (lf 86441664369572614550798358)) (node (lf 70922862469153) (lf 9150341748868272947224) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789404901) (lf 1135017068803883052) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260685) (lf 130851279847436) (lf 3260685) (lf 3260685))) (node (node (lf 11745419427) (lf 1026927930309902400) (lf 11745419427) (lf 11745419427)) (node (lf 1794187) (lf 837764092583575580) (lf 1794187) (lf 1794187)) (node (lf 140203907735783) (lf 1117024661466447930) (lf 140203907735783) (lf 140203907735783)) (node (lf 3162439) (lf 10335322138) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 107214061830190) (lf 8560009910810986151962) (lf 1122313)) (node (lf 516153) (lf 105562780467228) (lf 516153) (lf 516153)) (node (lf 12839492374438441861204) (lf 7822176178857304195102) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833147) (lf 1466416) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429659287) (lf 126453166161948) (lf 108856349327408) (lf 14429659287)) (node (lf 33538661785629) (lf 1026937272937513044) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 9150422822457658785832) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808577) (lf 103363220307976) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 35736342749213) (lf 1135014320024813612) (lf 9445732885811436437596) (lf 35736342749213)) (node (lf 1153027620096901280) (lf 9297996766251510611992) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136905372803241) (lf 6862999539014284247086) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178785) (lf 8191075021639542636556) (lf 3178785) (lf 3178785))) (node (node (lf 127555698237606) (lf 136352865214584) (lf 127555698237606) (lf 127555698237606)) (node (lf 16040845519) (lf 1008901980485435420) (lf 16040845519) (lf 16040845519)) (node (lf 140753663541484) (lf 1117010368754810966) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293533) (lf 127554087092256) (lf 3293533) (lf 3293533)))) (node (node (node (lf 110512261243017) (lf 126456924602470) (lf 1044919782925172762) (lf 110512261243017)) (node (lf 2023575) (lf 1134993977180651550) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 7822257243650597011486) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 16577839214) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 1008893187278503966) (lf 1071977664975962160) (lf 1269787)) (node (lf 1135012671898730668) (lf 1135043455203901560) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 107598678076773038304280644) (lf 9298113868637915480104) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358904001) (lf 74772159791112) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 106113677910161) (lf 109964250480692) (lf 106113677910161) (lf 106113677910161)) (node (lf 12027736550504384708614) (lf 9298167903037351002136) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726115) (lf 9150620984139798331438) (lf 15906726115) (lf 15906726115)) (node (lf 3309873) (lf 8560136003903971360780) (lf 3309873) (lf 3309873))) (node (node (lf 892973) (lf 1026938372113596502) (lf 892973) (lf 892973)) (node (lf 134155184283858) (lf 1035930175722176540) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859795) (lf 1117024663211278420) (lf 1859795) (lf 1859795)) (node (lf 3309929) (lf 12617121852) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 130855172161606) (lf 1138823)) (node (lf 1433647) (lf 131956696973379) (lf 1433647) (lf 1433647)) (node (lf 6510256153) (lf 1144030862041055260) (lf 6510256153) (lf 6510256153)) (node (lf 16980549813) (lf 1135039062928752742) (lf 16980549813) (lf 16980549813))) (node (node (lf 918828891447050372) (lf 109964250251288) (lf 1062937480237809696) (lf 918828891447050372)) (node (lf 12416524441) (lf 1026915282704957484) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 1135039058096914462) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104127525053) (lf 1062952878165819452) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129505521677) (lf 1008913530189774888) (lf 127550328799300) (lf 51129505521677)) (node (lf 17114325179) (lf 6862900447727854010392) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 7822257251347178405932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 9445777875628221857800) (lf 3252619) (lf 3252619))) (node (node (lf 1315106070263595048) (lf 1035935129162006586) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 1695949) (lf 837761893560287260) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 8486457139288823463994) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3350935) (lf 8191345237617185357836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3277185) (lf 129757942218856) (lf 9463472261)) (node (lf 1369129474381414440) (lf 1135043458626453624) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16846151899) (lf 1144039658134208540) (lf 16846151899) (lf 16846151899)) (node (lf 141303956283625) (lf 135799081828364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 98966248243332) (lf 102263909990428) (lf 8191345248612301635616) (lf 98966248243332)) (node (lf 68723839311931) (lf 1116994971833925690) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313297) (lf 8264952085320225423400) (lf 70925010313297) (lf 70925010313297)) (node (lf 140204578824415) (lf 140749501890640) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122606352326811) (lf 878307491996762156) (lf 9445732873716808532038) (lf 122606352326811)) (node (lf 96718788228421268019740704) (lf 6862999526919656341528) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136905372803303) (lf 9150539918246993887276) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490073) (lf 6936669403027247153164) (lf 3490073) (lf 3490073))) (node (node (lf 15503515783) (lf 1116999922857476160) (lf 15503515783) (lf 15503515783)) (node (lf 14832738445) (lf 1008900880973791260) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 1008916280579457088) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162443) (lf 122056126218266) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188972293469052934) (lf 105562781081664) (lf 84666959134746) (lf 1188972293469052934)) (node (lf 1564857) (lf 125353990062108) (lf 1564857) (lf 1564857)) (node (lf 139103322218709) (lf 7895981169550786134046) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 1466436) (lf 17114816747) (lf 17114816747))) (node (node (lf 7895918115861830975622) (lf 136352529055772) (lf 127550328700976) (lf 7895918115861830975622)) (node (lf 95509714830349899919622172) (lf 1008923973939626070) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913040483) (lf 1080969474959999016) (lf 6913040483) (lf 6913040483)) (node (lf 70926889394241) (lf 120955406614536) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 53330676293663) (lf 109964250431534) (lf 9445804944504986124382) (lf 53330676293663)) (node (lf 1630403) (lf 1008916277895102488) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063144) (lf 8264979110216524578862) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 846753699786522636) (lf 3195173) (lf 3195173))) (node (node (lf 3959808045) (lf 1008922874092453972) (lf 3959808045) (lf 3959808045)) (node (lf 184724396580942) (lf 1135002771930857500) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007667) (lf 1035953272043389028) (lf 1007667) (lf 1007667)) (node (lf 3244383) (lf 12616958000) (lf 3244383) (lf 3244383)))) (node (node (node (lf 7379454317793297612932) (lf 136349106659448) (lf 8191246166121964421146) (lf 7379454317793297612932)) (node (lf 3825639465) (lf 837761899331797032) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 9150422816960100646942) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852565098911132447113276) (lf 990890334647713818) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 50031738740763) (lf 1116979578335592478) (lf 891816085010546748) (lf 50031738740763)) (node (lf 4362592315) (lf 756688302966538264) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 9150593959243499175976) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224751809) (lf 846751501300236296) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 123705863905425) (lf 1026927929504596020) (lf 123705863905425) (lf 123705863905425)) (node (lf 7896134315035445444742) (lf 9298185917435860516888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764565946594) (lf 7084387492795500675124) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3473717) (lf 76971183210508) (lf 3473717) (lf 3473717))) (node (node (lf 4094042157) (lf 1117010368419266646) (lf 4094042157) (lf 4094042157)) (node (lf 47834326425623) (lf 963875879145439260) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 9150593984532266614870) (lf 2007157) (lf 2007157)) (node (lf 3260781) (lf 129754989428796) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 15570108496) (lf 1335435)) (node (lf 12752117926) (lf 1135032459752079460) (lf 12752117926) (lf 12752117926)) (node (lf 1794139) (lf 131955757334556) (lf 1794139) (lf 1794139)) (node (lf 9298276040562678857908) (lf 1144052859924365436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10738606220) (lf 1026904287253135384) (lf 8707709967489032486944) (lf 10738606220)) (node (lf 4094124059) (lf 1144008873016803372) (lf 4094124059) (lf 4094124059)) (node (lf 53332690051153) (lf 7084324435803647606824) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513899808129212) (lf 16576544836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478164998020239958042) (lf 131952670761000) (lf 1044956066809086020) (lf 10478164998020239958042)) (node (lf 1581121) (lf 8486213926217247342616) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 9297996777246626889772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 103363488743436) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 1135009370007896122) (lf 1368103) (lf 1368103)) (node (lf 1679499) (lf 1008898681950502940) (lf 1679499) (lf 1679499)) (node (lf 9298226494919463764140) (lf 9150548933142830039098) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3522881) (lf 8781650055176219508748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 13087408156) (lf 140753327095916) (lf 2617319431)) (node (lf 1532083) (lf 1144052856904466556) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 136355548954652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 1112511163147206668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116560313335940) (lf 13423370268) (lf 8781650066171335786528) (lf 116560313335940)) (node (lf 33539064438813) (lf 1135012668878323776) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510223393) (lf 9297969753449839362088) (lf 6510223393) (lf 6510223393)) (node (lf 9445881521099733975230) (lf 1153042462899437660) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 855771900802187414) (lf 1008913530458210348) (lf 1062970465587003472) (lf 855771900802187414)) (node (lf 106115557171361) (lf 8486313005409049673752) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608430249) (lf 1080981569856520236) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375389) (lf 8191048000041778364428) (lf 3375389) (lf 3375389))) (node (node (lf 3288670217) (lf 1144021520621748288) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 1135001672419213340) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 1135039060378615872) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3178833) (lf 140747824168986) (lf 3178833) (lf 3178833)))) (node (node (node (lf 92919001325703) (lf 116557897359444) (lf 1071941381091885082) (lf 92919001325703)) (node (lf 1564851) (lf 139647641436188) (lf 1564851) (lf 1564851)) (node (lf 1135030266232520908) (lf 8264925058224903012382) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16846119099) (lf 16577511494) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780631) (lf 139651063988252) (lf 1071965570347876400) (lf 10805780631)) (node (lf 139101174472891) (lf 131956428898400) (lf 139101174472891) (lf 139101174472891)) (node (lf 8634112179769926238370) (lf 963880282695057448) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002361) (lf 130851011411976) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10625756950164884652056) (lf 1035935128356700206) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1459212463387459588) (lf 8265096191712208519192) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925227) (lf 9150422825756193669166) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 990868890009862156) (lf 3424553) (lf 3424553))) (node (node (lf 163834346553388) (lf 1035944475614822484) (lf 163834346553388) (lf 163834346553388)) (node (lf 14430150867) (lf 1008905279020367900) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 131956832010342) (lf 2007267) (lf 2007267)) (node (lf 3457381) (lf 14764703792) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1269899) (lf 139647641542782) (lf 1044919782925271066) (lf 1269899)) (node (lf 4362543129) (lf 1008898685172187176) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862863) (lf 9150539910550412492830) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067180253) (lf 98417028661280) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 837756402512576650) (lf 1144001176099864606) (lf 1071960072789721148) (lf 837756402512576650)) (node (lf 4228341807) (lf 864774695634042904) (lf 4228341807) (lf 4228341807)) (node (lf 134156258181349) (lf 1080990365681238056) (lf 134156258181349) (lf 134156258181349)) (node (lf 141303956250849) (lf 990866690986770440) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1008894837821472912) (lf 1116999922052169780) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128106595147913) (lf 810734797835190300) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441399517228) (lf 8486340042399976734772) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3408183) (lf 1062926485121695756) (lf 3408183) (lf 3408183))) (node (node (lf 59927477755949) (lf 1026943869671735392) (lf 59927477755949) (lf 59927477755949)) (node (lf 1108007568553951430) (lf 116561655005212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 9150612004428334268512) (lf 8121131061) (lf 8121131061)) (node (lf 3285391) (lf 655428) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 15972810820) (lf 548871)) (node (lf 59927477723149) (lf 1117015865977405536) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272597) (lf 136352864600092) (lf 6510272597) (lf 6510272597)) (node (lf 7852433461) (lf 1144046261780856928) (lf 7852433461) (lf 7852433461))) (node (node (lf 1206988891270258692) (lf 878294296514854936) (lf 8707854079378573721626) (lf 1206988891270258692)) (node (lf 12953526453) (lf 810742500590780460) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579599) (lf 9150593953745941037086) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224719037) (lf 12013142064) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143888236557) (lf 837761894164414504) (lf 999907975236206660) (lf 18143888236557)) (node (lf 8523341855) (lf 1035911484024258584) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777123) (lf 9372062974519473537064) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482770506747171700928) (lf 8560181037701221892104) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 124256760676515) (lf 109964250529850) (lf 124256760676515) (lf 124256760676515)) (node (lf 127556839325832) (lf 1026907583170199580) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639725) (lf 9150593965840568942644) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359035) (lf 9445624755439914237964) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 129757136912476) (lf 7158066364012550996100)) (node (lf 26941189365801) (lf 1117019164512288870) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255168603) (lf 1035951066443415580) (lf 8255168603) (lf 8255168603)) (node (lf 2040055) (lf 990890333439754248) (lf 2040055) (lf 2040055))) (node (node (lf 1269907) (lf 1135014318682636312) (lf 1044923081460056096) (lf 1269907)) (node (lf 9224227824150620029082) (lf 864790094165835828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338081) (lf 6862972514117985091624) (lf 6510338081) (lf 6510338081)) (node (lf 115457138711704186634747966) (lf 130853897093188) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52229017165847) (lf 1135014319756378152) (lf 1071984262045827140) (lf 52229017165847)) (node (lf 70922862567473) (lf 8264898033328603856920) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500738601) (lf 1008916279237279788) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178765) (lf 122055186694156) (lf 3178765) (lf 3178765))) (node (node (lf 11745435815) (lf 963877535526600768) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 1134999473395925020) (lf 1794243) (lf 1794243)) (node (lf 13503516619794991923246) (lf 9150611983537613340730) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3260741) (lf 87971265249306) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 94567664803884) (lf 720660608143589402) (lf 13355901063)) (node (lf 12685090997) (lf 94567664025628) (lf 12685090997) (lf 12685090997)) (node (lf 53332555767837) (lf 6346436652957855711262) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 12013797408) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838725143) (lf 123158389325852) (lf 990895278289027120) (lf 5838725143)) (node (lf 68723839311925) (lf 136352864796792) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474209) (lf 8264979106917989695528) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841377) (lf 630578719991365640) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999903581552459926) (lf 131954482970668) (lf 1062977062656868432) (lf 999903581552459926)) (node (lf 9445602264933595545760) (lf 8412553050711841521688) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899561) (lf 1080989266438029356) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408159) (lf 6936696424625011425292) (lf 3408159) (lf 3408159))) (node (node (lf 128104447402121) (lf 125357748936804) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 109962840096796) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363561) (lf 131955624050772) (lf 141303419363561) (lf 141303419363561)) (node (lf 3227993) (lf 10738073632) (lf 3227993) (lf 3227993)))) (node (node (node (lf 92919001391241) (lf 123158389719136) (lf 8781496940485470027802) (lf 92919001391241)) (node (lf 2023615) (lf 1008893187614048286) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 8486313008707584557086) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492573) (lf 15839158380) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12416393353) (lf 109964250300446) (lf 999920069864292400) (lf 12416393353)) (node (lf 139101174472877) (lf 136355549151352) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258181) (lf 1135017068535447592) (lf 7047258181) (lf 7047258181)) (node (lf 141304358969569) (lf 8707556831907562078216) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88521357598865) (lf 1144021519413788718) (lf 88521357598865) (lf 88521357598865)) (node (lf 12027736550504854511682) (lf 8412724187497681911832) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255299691) (lf 1080987067548958766) (lf 8255299691) (lf 8255299691)) (node (lf 3178801) (lf 846753700323491852) (lf 3178801) (lf 3178801))) (node (node (lf 7315267629) (lf 1144030866671910996) (lf 7315267629) (lf 7315267629)) (node (lf 6241820741) (lf 954865381221548060) (lf 6241820741) (lf 6241820741)) (node (lf 2056419) (lf 9150548947436481200212) (lf 2056419) (lf 2056419)) (node (lf 3539303) (lf 17180917808) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 122059079008326) (lf 1204357)) (node (lf 15839109260) (lf 1144037463741677664) (lf 15839109260) (lf 15839109260)) (node (lf 6510272537) (lf 131955623100444) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 1117024664285020260) (lf 16712114357) (lf 16712114357))) (node (node (lf 918813498284261508) (lf 837753102903230488) (lf 990879885126139936) (lf 918813498284261508)) (node (lf 12953526441) (lf 954857688666898476) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 9150620975343705309214) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527069) (lf 990895284127760444) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237069837) (lf 109964250382376) (lf 1153030364848504900) (lf 51129237069837)) (node (lf 17114341567) (lf 6198817661073102192664) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 9297969755648862617644) (lf 128108608413863) (lf 128108608413863)) (node (lf 9482761497348356702400) (lf 8560280116893024223240) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6778331141) (lf 1008908580441292858) (lf 6778331141) (lf 6778331141)) (node (lf 876623) (lf 1144001175226662940) (lf 876623) (lf 876623)) (node (lf 139104396091565) (lf 1080969476167958586) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522875) (lf 1062926485121794060) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106501) (lf 3473791) (lf 129757271130206) (lf 106501)) (node (lf 11215908654132681343016) (lf 138554572824700) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846135515) (lf 1144037459110920220) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 16577036300) (lf 2039929) (lf 2039929))) (node (node (lf 12147957907) (lf 95666840125468) (lf 999887084515360800) (lf 12147957907)) (node (lf 35738222026805) (lf 954865385248292922) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321745) (lf 9371729708147047514152) (lf 6510321745) (lf 6510321745)) (node (lf 141304358887647) (lf 129754385449040) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10551960982613844549654) (lf 837764098019508268) (lf 9445723866517553774662) (lf 10551960982613844549654)) (node (lf 96716463925156082222497824) (lf 6862963498122637312024) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136904835916005) (lf 1144024268058640428) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293453) (lf 140746884644876) (lf 3293453) (lf 3293453))) (node (node (lf 15503515811) (lf 1035935129564659776) (lf 15503515811) (lf 15503515811)) (node (lf 1925259) (lf 864785690750451740) (lf 1925259) (lf 1925259)) (node (lf 132507192058031) (lf 1135039059975962682) (lf 132507192058031) (lf 132507192058031)) (node (lf 3227975) (lf 108861986488346) (lf 3227975) (lf 3227975)))) (node (node (node (lf 22541666164741) (lf 107214464483380) (lf 8707583863400931000346) (lf 22541666164741)) (node (lf 516135) (lf 13422952476) (lf 516135) (lf 516135)) (node (lf 12839366271999406669852) (lf 8264898036627138740254) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 2023472) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 126456924258332) (lf 5369266224) (lf 14429642899)) (node (lf 68723570810909) (lf 131955623592020) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 9297996775047603634216) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023611969) (lf 9127362568) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53328528793629) (lf 1144021519279570988) (lf 9445777921807710224476) (lf 53328528793629)) (node (lf 1597507) (lf 8265006119719660945432) (lf 1597507) (lf 1597507)) (node (lf 132506789159081) (lf 8264952088618760306734) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211553) (lf 8560009903114404757516) (lf 3211553) (lf 3211553))) (node (node (lf 127554691580040) (lf 138551888470140) (lf 127554691580040) (lf 127554691580040)) (node (lf 184724396580942) (lf 1026916379263352860) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663541480) (lf 131956429357152) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342685) (lf 129753110380576) (lf 3342685) (lf 3342685)))) (node (node (node (lf 6198790635083801870468) (lf 16107307147) (lf 1062934181703090202) (lf 6198790635083801870468)) (node (lf 9076653869361316282518) (lf 1144001176435408926) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 8264979101420431556638) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672658419804) (lf 846775146571595802) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 32437673631771) (lf 1008913529518686238) (lf 1044957166320730160) (lf 32437673631771)) (node (lf 1135011022429913260) (lf 1144050654458658936) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 130307766132963) (lf 8265105207707556298792) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358772929) (lf 990866690986606600) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123705863954577) (lf 963877534721294388) (lf 123705863954577) (lf 123705863954577)) (node (lf 127008023060679) (lf 8486529178191163850776) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 9298194936729743179822) (lf 16846266603) (lf 16846266603)) (node (lf 3375413) (lf 8707709956493916209164) (lf 3375413) (lf 3375413))) (node (node (lf 4094009357) (lf 1026938375871692886) (lf 4094009357) (lf 4094009357)) (node (lf 1761367) (lf 131953878056988) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 1135039061720793172) (lf 1859763) (lf 1859763)) (node (lf 3178861) (lf 120958896275516) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 140750776959046) (lf 1204359)) (node (lf 4228259887) (lf 131956697751652) (lf 4228259887) (lf 4228259887)) (node (lf 8120868889) (lf 1008923970718318620) (lf 8120868889) (lf 8120868889)) (node (lf 16443547861) (lf 9298276032309361573990) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520417976457) (lf 954870333587488792) (lf 846764695439769632) (lf 88520417976457)) (node (lf 16711622825) (lf 131952939237420) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 9298275992726942973982) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131228) (lf 1071960077420576828) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384602653) (lf 1026913083346157608) (lf 129749620490308) (lf 51131384602653)) (node (lf 12819226783) (lf 7895918115857467949080) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 7896044227642150830124) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 84671790792716) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069726691332) (lf 131954483085370) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1679555) (lf 864783491727163420) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 1080980471284400186) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375425) (lf 8560280119092047478796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122437) (lf 83572548526104) (lf 130857453863016) (lf 1122437)) (node (lf 434227) (lf 1144050654123114616) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 131956831207452) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 98415686582284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 116558434287748) (lf 107214866432028) (lf 8560280130087163756576) (lf 116558434287748)) (node (lf 33539064504365) (lf 1135009370343440442) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 8486313014205142695976) (lf 53332555735073) (lf 53332555735073)) (node (lf 140203773386943) (lf 1112511168515915868) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606352326807) (lf 109964250415148) (lf 9445795924111591833670) (lf 122606352326807)) (node (lf 106115691421857) (lf 7896017195049270280216) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404873) (lf 9298113870836938735660) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162395) (lf 693631312992616460) (lf 3162395) (lf 3162395))) (node (node (lf 8486285992611741450374) (lf 1135012668542779456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480269) (lf 1026915279751708700) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017742) (lf 9298122889031309770816) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3195211) (lf 127553684439066) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188972293469052932) (lf 107215269789760) (lf 84667764441114) (lf 1188972293469052932)) (node (lf 1515687) (lf 16107307036) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344076) (lf 8264916051025648255006) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816731) (lf 974916) (lf 17114816731) (lf 17114816731))) (node (node (lf 1253401) (lf 138547794247708) (lf 129749620391984) (lf 1253401)) (node (lf 95509714830349899516968988) (lf 131955757809750) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504023779) (lf 9150449844055423057960) (lf 15504023779) (lf 15504023779)) (node (lf 70926620958785) (lf 122054918258696) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342732825) (lf 963877534318641198) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728707) (lf 131954818351128) (lf 1728707) (lf 1728707)) (node (lf 9150634525732254580904) (lf 8412553062806469427246) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227941) (lf 76970377740300) (lf 3227941) (lf 3227941))) (node (node (lf 163831125229612) (lf 1008922877850550356) (lf 163831125229612) (lf 163831125229612)) (node (lf 184724396580942) (lf 837768490630152220) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 131956697792612) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3318163) (lf 557104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767399558) (lf 136352529252472) (lf 8560181047596826542106) (lf 7379454317793767399558)) (node (lf 3825639449) (lf 864783497096069160) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 8265006123018195828766) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 1112511164086730778) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10404368998033204142098) (lf 1116999920575774750) (lf 990895278289092668) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 783709901133414424) (lf 4362592303) (lf 4362592303)) (node (lf 129757943210210) (lf 9298167911833444024360) (lf 129757943210210) (lf 129757943210210)) (node (lf 141304224686305) (lf 8117414143935113560072) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 123708011454617) (lf 1035935128759353396) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 9150620972045170425880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 900822192135553076) (lf 1941613) (lf 1941613)) (node (lf 3506485) (lf 990868890010025996) (lf 3506485) (lf 3506485))) (node (node (lf 3288702989) (lf 1135024766928781398) (lf 3288702989) (lf 3288702989)) (node (lf 122609976631495) (lf 1008911876090232860) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389599349) (lf 1080989269256601686) (lf 8389599349) (lf 8389599349)) (node (lf 3309933) (lf 130854501072956) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 15838576720) (lf 1597579)) (node (lf 130854635823270) (lf 1135032463510175844) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376104027) (lf 1117010363385823260) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 12013600776) (lf 991351) (lf 991351))) (node (node (lf 10738606216) (lf 1026927927625547800) (lf 8781496943784004911136) (lf 10738606216)) (node (lf 94905178124558541550665754) (lf 810743600102408238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 7822194198753371848744) (lf 70925010329693) (lf 70925010329693)) (node (lf 9335178535360133824700) (lf 135804450734148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 131954482937896) (lf 1062970465587003460) (lf 85837127663781805736280076)) (node (lf 35738356260913) (lf 9150296712871999160344) (lf 35738356260913) (lf 35738356260913)) (node (lf 1908841) (lf 9371783753541599313964) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 9395798028) (lf 3178761) (lf 3178761))) (node (node (lf 3154452519) (lf 1135014320964337722) (lf 3154452519) (lf 3154452519)) (node (lf 1695939) (lf 1026913080728420380) (lf 1695939) (lf 1695939)) (node (lf 9298240007367613317292) (lf 8412724206189379584058) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3547567) (lf 9445732841830971326476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 86871083409438) (lf 140753461313646) (lf 4764803079)) (node (lf 1466531) (lf 756688309945958424) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 138554572242972) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 1112516660705427468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 116560313385092) (lf 116557561364508) (lf 9445732852826087604256) (lf 116560313385092)) (node (lf 68723570860077) (lf 123158725263456) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010214945) (lf 9371756729744811786280) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881518900173848766) (lf 1112516666208354398) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999887088878043286) (lf 1026915282369413164) (lf 1071977664975962192) (lf 999887088878043286)) (node (lf 141300197728417) (lf 9297969744653746339864) (lf 141300197728417) (lf 141300197728417)) (node (lf 136905372803301) (lf 9371909854331165917228) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 8559982881516640485388) (lf 3391773) (lf 3391773))) (node (node (lf 7046832169) (lf 116561655914580) (lf 7046832169) (lf 7046832169)) (node (lf 6376005711) (lf 1144008871808172060) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 1144046259633373248) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3211601) (lf 10737811488) (lf 3211601) (lf 3211601)))) (node (node (node (lf 110511187370119) (lf 116561319952468) (lf 846761396904886298) (lf 110511187370119)) (node (lf 1466535) (lf 756691608480841758) (lf 1466535) (lf 1466535)) (node (lf 1135028616763703500) (lf 1080959578684112926) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9372081034554964132026) (lf 1466448) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10268893321) (lf 878294296917508126) (lf 120952453726256) (lf 10268893321)) (node (lf 103916399665325) (lf 1117015862554853472) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 1026930677478359080) (lf 1876069) (lf 1876069)) (node (lf 141304359002353) (lf 140746616209416) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 87046201075363972919820312) (lf 131953073414190) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1459221259480481796) (lf 9150539907251877609496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 1080969475362652206) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 999876089398820876) (lf 3162411) (lf 3162411))) (node (node (lf 1417261) (lf 131955624009812) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1026919677798285340) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 1117019164847833190) (lf 2007251) (lf 2007251)) (node (lf 3539301) (lf 14898937904) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155085) (lf 139651064135806) (lf 1071941381092147226) (lf 1155085)) (node (lf 8120705081) (lf 131952670801960) (lf 8120705081) (lf 8120705081)) (node (lf 123710025097375) (lf 8265105202209998159902) (lf 123710025097375) (lf 123710025097375)) (node (lf 139105067180221) (lf 135800424005664) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 981871590588432522) (lf 1144021518340046878) (lf 8707755018878469062716) (lf 981871590588432522)) (node (lf 4228341791) (lf 954846689523630104) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 9150620980841263448104) (lf 1892455) (lf 1892455)) (node (lf 141303956250817) (lf 999873890375729160) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1008911880453079192) (lf 1135014320561684532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15570903238) (lf 837756396002066460) (lf 15570903238) (lf 15570903238)) (node (lf 13429788191944845590572) (lf 9150422829054728552500) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424567) (lf 1152998479011282956) (lf 3424567) (lf 3424567))) (node (node (lf 59926672416781) (lf 1026943873429831776) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951382) (lf 123158724870172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 9298185957018279116896) (lf 8389566565) (lf 8389566565)) (node (lf 3309935) (lf 14764703812) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3539315) (lf 17180917828) (lf 1161964988953313284)) (node (lf 130304812884109) (lf 1135030260728823904) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120885333) (lf 138551887888412) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 9298276029010826690656) (lf 16980582645) (lf 16980582645))) (node (node (lf 95117487743109) (lf 878296495538143256) (lf 8707908122574102265882) (lf 95117487743109)) (node (lf 12416622761) (lf 837764098355052588) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 9298167906335885885470) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 135805256138800) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537319477275) (lf 878304193193394216) (lf 1044943972181000260) (lf 33537319477275)) (node (lf 12953575611) (lf 131951596109848) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643271) (lf 1080959579623637036) (lf 128108608643271) (lf 128108608643271)) (node (lf 9482770506747171569856) (lf 990866690986868744) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 3557138473) (lf 954865384912748602) (lf 3557138473) (lf 3557138473)) (node (lf 15570903176) (lf 131951998779420) (lf 15570903176) (lf 15570903176)) (node (lf 139104396091621) (lf 9298167918430513791028) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391803) (lf 990868890010124300) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3359103) (lf 130856648556636) (lf 872488965)) (node (lf 35737416622125) (lf 1135033563021803622) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087579) (lf 131956428505116) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 1112511162878771208) (lf 2089207) (lf 2089207))) (node (node (lf 1728659) (lf 1144021517937393688) (lf 1071944679626932256) (lf 1728659)) (node (lf 1126003273486450842) (lf 131953476108340) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329681) (lf 8264925063722461151272) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634616894) (lf 135805658841156) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915351) (lf 1144021519011135528) (lf 999907975236288582) (lf 52228882915351)) (node (lf 70922862567457) (lf 8486258962213521129496) (lf 70922862567457) (lf 70922862567457)) (node (lf 1621353597059760168) (lf 1026930677746794540) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3195149) (lf 127552744914956) (lf 3195149) (lf 3195149))) (node (node (lf 11342766215) (lf 1008913531800387648) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 783720896249823260) (lf 1925315) (lf 1925315)) (node (lf 13503584176538449985582) (lf 1080990366889197626) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3293509) (lf 10335158298) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 107213927612460) (lf 8117288053041151606810) (lf 13356032135)) (node (lf 16443220149) (lf 95667175669788) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057693) (lf 6862945487022662680606) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 16577200160) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893331) (lf 125353654517788) (lf 999902477677985840) (lf 10268893331)) (node (lf 35738221912093) (lf 138551888052348) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589668572) (lf 8486340035802906968104) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841345) (lf 84671522357256) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1318945) (lf 1116987274916986924) (lf 1071986461069115472) (lf 1318945)) (node (lf 1153027620231151776) (lf 8486340027006813945880) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 128108474212521) (lf 1144046258291195948) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440927) (lf 720652910756888588) (lf 3440927) (lf 3440927))) (node (node (lf 128105521160329) (lf 126457260564582) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966972615) (lf 954858784151683100) (lf 14966972615) (lf 14966972615)) (node (lf 141303419347177) (lf 1135023667752697940) (lf 141303419347177) (lf 141303419347177)) (node (lf 3195229) (lf 120957017227296) (lf 3195229) (lf 3195229)))) (node (node (node (lf 110511187435657) (lf 125353990381668) (lf 84667764604954) (lf 110511187435657)) (node (lf 1368215) (lf 131951999713310) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 9150395795362336374814) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492541) (lf 16577822828) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 101715631349897) (lf 963857191004717086) (lf 1044956066809086000) (lf 101715631349897)) (node (lf 139100905971885) (lf 138554572406908) (lf 139100905971885) (lf 139100905971885)) (node (lf 7852630117) (lf 8265096200508301541416) (lf 7852630117) (lf 7852630117)) (node (lf 141304358969537) (lf 720650711733633032) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 106113677910169) (lf 878304193998700596) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027664488512300269574) (lf 8486511163792654336024) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909419) (lf 8486529190285791756334) (lf 909419) (lf 909419)) (node (lf 3211569) (lf 7305757406889440149516) (lf 3211569) (lf 3211569))) (node (node (lf 499757) (lf 1008923973604081750) (lf 499757) (lf 499757)) (node (lf 14832804051) (lf 1008908577555300380) (lf 14832804051) (lf 14832804051)) (node (lf 2056403) (lf 9150593983432754987092) (lf 2056403) (lf 2056403)) (node (lf 3211625) (lf 12617023548) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 127556637229126) (lf 1335429)) (node (lf 129754989961356) (lf 1035953271707844708) (lf 129754989961356) (lf 129754989961356)) (node (lf 8120885273) (lf 1117009263874179100) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 9298276031209849946212) (lf 16980549861) (lf 16980549861))) (node (node (lf 7527046280383705464964) (lf 878304192119652376) (lf 999887084515098656) (lf 7527046280383705464964)) (node (lf 12953526425) (lf 963864887921655852) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 9298194927933650157598) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664527037) (lf 1112510066856788028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569883) (lf 954870334661230632) (lf 120952453726276) (lf 51131384569883)) (node (lf 12819325103) (lf 6420178589958019465240) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 7084387488397454164012) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162371) (lf 9445723832432693313544) (lf 3162371) (lf 3162371))) (node (node (lf 6778429485) (lf 1008913531397734458) (lf 6778429485) (lf 6778429485)) (node (lf 876635) (lf 774711497837576220) (lf 876635) (lf 876635)) (node (lf 132507057627309) (lf 1008916280176803898) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195197) (lf 1071933684510752780) (lf 3195197) (lf 3195197)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 130856782774366) (lf 4630618117)) (node (lf 1369121227842879528) (lf 139654084452478) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832853147) (lf 1035953265466703900) (lf 14832853147) (lf 14832853147)) (node (lf 8658034793) (lf 806229005090111500) (lf 8658034793) (lf 8658034793))) (node (node (lf 12147957893) (lf 98965375057948) (lf 1044923081460154400) (lf 12147957893)) (node (lf 35738222026797) (lf 1008908580776837178) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838173) (lf 6862999535715749363752) (lf 8657838173) (lf 8657838173)) (node (lf 141304358887615) (lf 130853897093200) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357615255) (lf 878304193461829676) (lf 8707863110767084290118) (lf 88521357615255)) (node (lf 96718788228421268288241712) (lf 1080958478769815576) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608659657) (lf 7896161321232462676012) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326221) (lf 5903651734897633214476) (lf 3326221) (lf 3326221))) (node (node (lf 11745419399) (lf 131954483134528) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478226382986) (lf 109962705862684) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735759) (lf 1144046259230720058) (lf 140203907735759) (lf 140203907735759)) (node (lf 3293511) (lf 10335420442) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188963496369373188) (lf 102264246198330) (lf 8781370839695903424538) (lf 1188963496369373188)) (node (lf 93696104730989123072213014) (lf 116557896908828) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 9150341752166807830558) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 12617932860) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429708439) (lf 16107724828) (lf 120952453627952) (lf 14429708439)) (node (lf 68723570745373) (lf 1135023663994601556) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668512) (lf 9371783751342576058408) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889590881) (lf 108860778528776) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 35736342749209) (lf 837765197531136046) (lf 9445795936206219739228) (lf 35736342749209)) (node (lf 565315) (lf 9298023787849274884120) (lf 565315) (lf 565315)) (node (lf 136904835670185) (lf 8486313017503677579310) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277089) (lf 8707583855704349605900) (lf 3277089) (lf 3277089))) (node (node (lf 1044936279962468488) (lf 139651400097918) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184724396580942) (lf 131953072652316) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663525096) (lf 1117015866312949856) (lf 140753663525096) (lf 140753663525096)) (node (lf 3162463) (lf 130852622024736) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7379382255801213173892) (lf 16107307075) (lf 1071941381092048922) (lf 7379382255801213173892)) (node (lf 1515577) (lf 774711504548495400) (lf 1515577) (lf 1515577)) (node (lf 105784551419033653416149022) (lf 8412553054010376405022) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419772) (lf 846761400327438362) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 32437539397651) (lf 1026907585788018718) (lf 1071978764487606320) (lf 32437539397651)) (node (lf 1135012671898681516) (lf 1144052853481914492) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 134706081112293) (lf 8486511172588747358248) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751857) (lf 999873890375565320) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 123708011454623) (lf 1008913530995081268) (lf 123708011454623) (lf 123708011454623)) (node (lf 118210990497927) (lf 1080989265095852056) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943843) (lf 1117024660661141550) (lf 16040943843) (lf 16040943843)) (node (lf 3391797) (lf 8781496932788888633356) (lf 3391797) (lf 3391797))) (node (node (lf 7315365933) (lf 1035945575126450262) (lf 7315365933) (lf 7315365933)) (node (lf 6376054855) (lf 1116994970222805020) (lf 6376054855) (lf 6376054855)) (node (lf 1728691) (lf 1144046260975550548) (lf 1728691) (lf 1728691)) (node (lf 3195245) (lf 122058407919676) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 14764703824) (lf 1597575)) (node (lf 7449485359) (lf 1117018061242564708) (lf 7449485359) (lf 7449485359)) (node (lf 8120967193) (lf 1026938369496236060) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 1135043461646352504) (lf 16443547829) (lf 16443547829))) (node (node (lf 87970662154376) (lf 963877532842246168) (lf 8117414157129253093408) (lf 87970662154376)) (node (lf 16711622809) (lf 1116987275252531244) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 6420241649148895789096) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 135802974158916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569869) (lf 1026927928699289640) (lf 130849266335812) (lf 51131384569869)) (node (lf 17114325167) (lf 8264852997332330070040) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 8486340038001930223660) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 87970325725196) (lf 3514795) (lf 3514795))) (node (node (lf 1315106070263595012) (lf 1116994971498381370) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1794253) (lf 109962437394460) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 9150539925943575281722) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3408193) (lf 8707854071681992327180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155205) (lf 107212585435160) (lf 140753058660456) (lf 1155205)) (node (lf 483379) (lf 1144050657881211000) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 1117019159478976540) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 135799081926668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 116560313385106) (lf 107215269134364) (lf 8707854082677108604960) (lf 116560313385106)) (node (lf 33539064504349) (lf 1008911879311720512) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313249) (lf 1080962877890134056) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106334) (lf 1112516666074136668) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122608365609119) (lf 954857688331354156) (lf 999920069864292432) (lf 122608365609119)) (node (lf 141300197744829) (lf 8264952076524132401176) (lf 141300197744829) (lf 141300197744829)) (node (lf 132506789404841) (lf 9371900847131911159852) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195163) (lf 693631313797922828) (lf 3195163) (lf 3195163))) (node (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 129757137707148) (lf 131952938418204) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372026984762366017710) (lf 1080987068756918336) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3244363) (lf 129752707727386) (lf 3244363) (lf 3244363)))) (node (node (node (lf 84122371432583) (lf 13422952587) (lf 990876586591256602) (lf 84122371432583)) (node (lf 1515671) (lf 136349106503708) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329612) (lf 9371720695450234617886) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 17114816699) (lf 2023492) (lf 17114816699) (lf 17114816699))) (node (node (lf 2214797321) (lf 138551552344092) (lf 130849266237488) (lf 2214797321)) (node (lf 106115557187765) (lf 1144031962760986710) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789603) (lf 9298023796645367906344) (lf 15369789603) (lf 15369789603)) (node (lf 14167680482238421467200) (lf 127552476479496) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 53330676293661) (lf 1008913530592428078) (lf 53330676293661) (lf 53330676293661)) (node (lf 1859779) (lf 1117002668952191000) (lf 1859779) (lf 1859779)) (node (lf 9150666052579047833768) (lf 8486340039101441851438) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309861) (lf 891789696731316236) (lf 3309861) (lf 3309861))) (node (node (lf 163834346455084) (lf 1026937272601968724) (lf 163834346455084) (lf 163834346455084)) (node (lf 22549364817) (lf 864790088797028380) (lf 22549364817) (lf 22549364817)) (node (lf 2023669) (lf 1117018065336205412) (lf 2023669) (lf 2023669)) (node (lf 3514795) (lf 13288128560) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767399556) (lf 138548129915004) (lf 990876586591518746) (lf 7379454317793767399556)) (node (lf 8120639541) (lf 109962438246440) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 1008916278297755678) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768221) (lf 135800423841824) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10404369013426501156891) (lf 1134993976845107230) (lf 1044938474622844988) (lf 10404369013426501156891)) (node (lf 4362592287) (lf 810731499300290584) (lf 4362592287) (lf 4362592287)) (node (lf 134155989721314) (lf 1080989266169593896) (lf 134155989721314) (lf 134155989721314)) (node (lf 141304224686273) (lf 891787497708224520) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 123708011454609) (lf 131954483036212) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466154191170060422) (lf 9298194924635115274264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429613) (lf 7822257255745224917044) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522869) (lf 999876089398984716) (lf 3522869) (lf 3522869))) (node (node (lf 7315267629) (lf 1144031962425442390) (lf 7315267629) (lf 7315267629)) (node (lf 118211661586583) (lf 131954280759324) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 1080990368768245846) (lf 8121131109) (lf 8121131109)) (node (lf 3342701) (lf 140750105870396) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 15972810832) (lf 1335443)) (node (lf 15973343398) (lf 1144039659006836836) (lf 15973343398) (lf 15973343398)) (node (lf 6241869907) (lf 1135024762163740700) (lf 6241869907) (lf 6241869907)) (node (lf 1040503) (lf 806232303356608520) (lf 1040503) (lf 1040503))) (node (node (lf 87970662154376) (lf 1035935126880305176) (lf 87966299488288) (lf 87970662154376)) (node (lf 138001394393243) (lf 109962840899630) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690051105) (lf 1080958479843557416) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872510601273245884) (lf 135804584968260) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10478164998020239958028) (lf 1116985074618228776) (lf 1071977664975962180) (lf 10478164998020239958028)) (node (lf 70922862583857) (lf 9297870665461944008728) (lf 70922862583857) (lf 70922862583857)) (node (lf 66527500755045) (lf 900825490133614636) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211529) (lf 108861046964236) (lf 3211529) (lf 3211529))) (node (node (lf 6912548903) (lf 1144021520219095098) (lf 6912548903) (lf 6912548903)) (node (lf 1794255) (lf 1035920280117379100) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 8486511182484352008250) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 8707908114877520871436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 107212988088350) (lf 720660605996105754) (lf 10134560903)) (node (lf 1466515) (lf 131951597060120) (lf 1466515) (lf 1466515)) (node (lf 53332555816989) (lf 139654083887132) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186360) (lf 1112518859728715788) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 116561319460892) (lf 8707908125872637149216) (lf 1237015)) (node (lf 68723570860061) (lf 125357748519012) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 7084387486198430908456) (lf 141302345490653) (lf 141302345490653)) (node (lf 9408965512754617893054) (lf 1153057309192093790) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843104918) (lf 1026927928967725100) (lf 1153042459476590672) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 900822190256504856) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789388489) (lf 1080987067414741036) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490077) (lf 8707556834106585333772) (lf 3490077) (lf 3490077))) (node (node (lf 7046766601) (lf 117661167542358) (lf 7046766601) (lf 7046766601)) (node (lf 7449747535) (lf 810743593928343580) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 9298276011418640646208) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3244369) (lf 103364830920736) (lf 3244369) (lf 3244369)))) (node (node (node (lf 84122371432581) (lf 117657408987222) (lf 8117414153830718210074) (lf 84122371432581)) (node (lf 1466519) (lf 774706006990356510) (lf 1466519) (lf 1466519)) (node (lf 1135030266232471756) (lf 6862999530218191224862) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2072701) (lf 2023504) (lf 2072701) (lf 2072701))) (node (node (lf 88520954929289) (lf 774706006654812190) (lf 122052099571760) (lf 88520954929289)) (node (lf 139100906021037) (lf 1135030261064368224) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693667) (lf 1035937876733116456) (lf 7315693667) (lf 7315693667)) (node (lf 141304359002337) (lf 693629113969360904) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10625756967207516225564) (lf 131954482987054) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11953940565910645915652) (lf 8265105198911463276568) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742819) (lf 131954818531374) (lf 7315742819) (lf 7315742819)) (node (lf 3195179) (lf 1044912086343614476) (lf 3195179) (lf 3195179))) (node (node (lf 401453) (lf 1117009268907638868) (lf 401453) (lf 401453)) (node (lf 14430134419) (lf 1035926877187244060) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 136355549610104) (lf 2007219) (lf 2007219)) (node (lf 3359079) (lf 15570108464) (lf 3359079) (lf 3359079)))) (node (node (node (lf 147336437276676) (lf 83572212072472) (lf 1153006175592775706) (lf 147336437276676)) (node (lf 3825541145) (lf 1116985076229275688) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 9298122870339612098590) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067049149) (lf 98417028759584) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 981886983952621706) (lf 878296496611885096) (lf 8560280145480326545468) (lf 981886983952621706)) (node (lf 8523341883) (lf 963853888912588824) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 1117024660258488360) (lf 61029942616135) (lf 61029942616135)) (node (lf 141303956119745) (lf 1044909887320522760) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1008911880453079184) (lf 1144021519816441908) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490503816) (lf 954849988058529820) (lf 13490503816) (lf 13490503816)) (node (lf 1639378441399468076) (lf 9297996781644673400884) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3473719) (lf 891789697402585100) (lf 3473719) (lf 3473719))) (node (node (lf 4094009357) (lf 1035951072684589152) (lf 4094009357) (lf 4094009357)) (node (lf 1108003719927611542) (lf 125357748158492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566549) (lf 9150621011627589025888) (lf 8389566549) (lf 8389566549)) (node (lf 3342703) (lf 14898937924) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p31778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53491c887710c612fc229834705c602ea8f1c14716b9217e1d583a3092249242454827a3d2209a41ac8190fdd05660a3815900f248820acc14700f2026c908887723c647ac03d8147027a11e49178159249a3f94378887310be20d2926c6c1240645ee312917aa3c705648f5814700f6032409d921110ee099409e91e31fca12fc91c8838a3c71b04925920282b3051c0ac91e323d505660a38079013605628f5c14700f247aa925c29722f5492603d830b019e04ea923c8c30d8a2362916c60b10a7152c916415982b2214a922c30d0dd60d22919c14700f604f4919521180f2051c04d92110cbe0eac1cd88392487116c91c52218136218c4298157107148460a38079242248ec1d59243028e48841a4830d04ca3f9432f839b00f248f491c845d07d2026c31d88730d8621ea91ec14700f2026c41c5221a4863f94148828f028e48849188079013621cc41a86c310f611dc42fc40f10bd488691e9220a3cb0c248f25243a422051c03c9243247548e603d807924723cc40899056a4871c040a38079013621b2920c23701da0a7291fc237053948f6908814700f601e409e8479247a026c42f885306161bfc09d88730192103c41a523d828e484403c921f2477026c429522f80f6095c129813aa43f01ec90f5211828e01e49088fe50d8e48bc8f1809b10f548be9179220812f019404b52118d8248bc908814700f2026c91091e3247620d40aa8838a47721ec321861f00f6051c09e846100f2032409d82f10622213c3538237056620e4415881f0f0e0a7491cc10502123d6a91bc795246b20a4413522f8636051c03c812123d7026c8f55211828e01e49179235097e026c7f292110d8e1b44436887b10e6189c8d0854910ad48d69179233a46248860a38079244148c67ee807b02463e9a917c14700f601e48f1813d097e026c7f286c710f548b631282950c7148ae1318348a453484c04047a190321e82913d1b106b948960398098a44701e404c5221813620f290fc30b0692095c09d521d869e4856017921500fd0a4e2a78292a437033c90cc3db07fd485e1a78081242b0d6c909c72f0f261ea25aec07901351e6e3cd879d104905660a3807b003a006c00580130746484c09e8487063204ec5ae886302b220d2909c83d02a6218a908c83d029e20d2907c07900d202623b8c8110ee148364148784929f0bcc17a894ea417069410d82530395482618a821aa3d720e48f5883ca40f14dc90052058c2602ea901c85310e61b2c43d520183521462398c73104850cb63cb832ca3ff0c248fd51fd89da17c20a0c1410485470e3128295238547ee0d2821aa3f318942a28638a3ef18948e151a5846e0bf4076861d050603048d251f58c4a0a54303854b0c7147ce18b85b8a3a7183c8e951f1851a47be1868342a34b04ac12791a50e8d478646186cf11a91dde18991e08e331c643bb4243846a090a8f6c6270c961ada8f5c14b10a547a6414880aa3cf21dc3688852a3cb0d2412a821aa3c701ec23f813ca3c301ec8efc23b0cae0aa28eec0790411476e3cc880f9022203a8ecc53f0b9d475e2d8821ea3ab01ec150c23b0541474e2c3869682831dbc406413d827a098c0a051d18e4e20643a65049853641228e7c6130d31473638c879aa397420c7ca810521690a8618382a08fc720043f151c98c4a18248e382550c71200e312860d051618e238dc71b10061752398c76f0e61471e26a85188edf207c3b751c58cae1aea3bcc71b0ef2093a3adc79910221d6a3efc8290fbd470e30386388e671e5419647178e2e1cca8aec23b22b9470611d86270cae17c28dfc239049128d603c8a3183d207ac7b049b1946228d436389b0a2bb195c8ae51bd83e2158c2bd42218c961ae210fc21f04c2088234fc42f01f91a6e34f85d90d352e565ca8cb1056e32fa8ddc23b0ca20a9a8dcc6250c122d825afc23b054113ee31291b889eb18945af434b89ea176c27d43478696094c1a351b9852a182c31e51b78c2a13c28dac6ed061a1aea8d4c07923511fae3d385270e2b1c543f551b3a32a465c8d8c7f1235f20243d151ad84c20d0a8d5c3b3235300dc04651a7852218fa8d2c8110ef90dd61a98374a3471894149c2950c7d07462ec85e707d5031e149823f018e457a0e6c1cd04aa07425b0c2950c792d7606480c7091a0eac0124b5b96b62d745b0840516d1468614b863e96bf0a5c31e4b5b96b22d7c2038b5a96b3102c2088b58a33f182431b519d805a07d4040822f23371c9c40c8766a333205c3ae5197869e1384015835c8e27020439487130f460d728cac4e10af1464e3fd87c8a3230d3c274835ca31f0d3c274803106b9463638a8760a3170384059419780620d3c1ae819723131e9c3abc7d50ead461e21885f08ebf20643af5185886a0eba8b4c02d22d202028c1c031230306ec8bfc03d00a145f62b3821703ad45ee303863aa2f300c40de84e5032945de1478348a2eb207c4025173902e1eaa8b8c5630af145be127876d10521de28b6c75d102e1c928b1c3190c96458a06fc0df04d945ae3fa87d50e5945a60ca87290eab20243aa516789c615e28b2c4430bfe19c28b1c62708fe1b7c35d5161879616f28afc629035209b28aec3130551456e189865705494566147817101d116ce31385b31c2306c428d4cff9c22148467f515781960ff28aac4d30a01) (ReplayFast.packedGroup 6 0x1944151528586ae17c209cc13920111e3e40c878ea4e31274227526ba3321fb2839cf81021641ca928c213063608c27c1c1fb03f23e0a87ec29b05a51e8e3c9872e82730e3487e926b20223fa42bd87f50faa1cb43f888090f461fb440b8735077a40341c481391f8604cc7d692711e3e01e4928810f2016130421483b32356115c04a8ff907c63b3c015835aa4a30ef480681331f5a04841c59250a4e3042c04141398fea1f5439687f30ff61f243c887ef10321d3472d83bd201a0efc809812107720c8c938900b0852499c78f8079250a041c7d68139014a00dc9438101202a0a6425e816185a2058412080d501654a1619187ef10321d340909284a50f1ab421483b3097e115c943848aa51b171435485ba8e9f1fec3a75253a4a615ea945c76704614a263ae88170ec9494e92987ec8f8f20643e3528787ce0ffa942c4bb02bd49ae1df90fd077a0ee41c6838b24d6404c808900d202a3fa493d86ad0af6402c3f987fb0f9249c47e184c3092210d47d6810f095a113a938c38b24e14a0e31583fea5031ef493fc4bb07ad49c625a9270a4fb0e34109829b03b149ee21486ad097e124287ec1e103ca43f293cc4b307ad49d62609274a4ef12f41eb5275876610a4248845708b61acc939c6110d2d49c608a844ea4b312f492c526f80f649b6052869ea4d70e34808857b0fde20643de926989720f5a933c11101054996052843501f9498e39787930f860f5a930c0270101497e1eb925d8466496e4da87c0a4b31ef41eb52578c56189c24a523d872e0e4c863c62b0c4e122a3f5c7eb06b926e625c89b9200d28e60138050937326e41dd8ff89373431c4dc923d14720efc1c58497072e0e4c80290031fce1ab425d820509223f0409081331f56042c92ac0830e4a494e40b873524a30a6c07b49b993720ecc78e524f89764282926c6ad092148f68638a39077e125c03e9005097648f41db52498cf21a142f8523d872e0e4c356848b0c5648f424883990d163f0419e81370e0e116427d860b0c7a13d412a81810132010c01a807306da491e10d85bea47b0e641c985c50a1616d2918c1bb045d48868f38080a43f19ac1028117240715ec8b58082a3d70ce419f826ca3d308fc11e8024a3cf45ac2bd51e1895a12ec85951c5895a3e4a863c3bd1ffd1d863ea876103ad39de32f857a94730ec44dcc4ad1ff926d63ea876a8947128c4da84a1095a452a4dac4a3227e12648a144a3894612e425791369363071c07280729337067c8aa4997896a0f5a249c7d50fe9123e249839f091d26061d083a9091923862d785a9075d212606683fc8d77189c18991c48c77189c35d424984760b74124426b907a05641d5839b00f2002c00c8849218e09ac12282e901661ddc071829711e626c422d88e11fc909ae31d826b218e20f40ac83ab073601e4470845b11e605f40bf80e1013123860ac8fbd098a39da31dc26b218e20f47f2863b11c203b44d887771302266c3688996936326c451c89b50d8626e231dc84900160064312863b048e182c05d4a398d961b4451c4e7780f23f6c0868f1884d709ac73b80791e3139de863810d1fb523ce7a1810d211909ae41e815907560e6c03c845b08ba0fa413584c1097e11fc73b8fe501364782135c39b075611741f4845b024220f403d813d098a05b47f2826b028a099418c91e084d73f9441e826b0c7623ca47bc25704a60512479c8e102da479c43948e191c223dc36888f2a3c7130422d51e18c76480a863c07b1f4d431604090598e5e1e4c3e183d08f731ee41c85051869e00bc1e7835b10f71e843de484982b20eac1cd807b00f2212481f90511e6221ec0f6845b092e130482c905520a60ef446fc02f11b30204459c3cf10ef1cbc3c987c2909301e47e9810b1e3120f61d5839b00f247a441e817708b6212443b887b1166043c0868f5291673d6c08590c490f701ec03c923090ef21248ea91e9107a05ac0b88177118621fc45988771fca21ec373841711a121ee45488c3075601ec1d1849111b2119c863829b20b121de46a86c12472491c14891ee909347a441e817702e2002c00c833d06763f9442491e111a2213c30580b4909f189431d4849909247a419e8fe5073620f40bb83ab08b605ac0b8884f095e01ec03c800b00323d6c82b80b305c207a449680ed11bd213e03d807900160064475898d01da3cc405982e103d224e2424d1e9107a05c443d483da3d221dc424817502de487c427883c853b08dc32382fd01da0a743c2c78510521cec08d484f907201ec03c800b003221ec42780ed1e6202cc17091e290f7002c00c9248909321dc9108fe523d20eac1cd807b00160064431923d0d8a0a4443d886d0eee0c348eb884f0686212422d8839088e415c0e991eb108a059c17080b2a4930b5c05942938c4a0a4a921c8090e4148f643986cf10c548e68f088d08c7f189414885490c7d48ce312863ea4634144798811720ad48868f4833d23aa01e443b884f24420af41048844a4430cf47e9521fa3aa213c03d816f107220f415f80ed20a1484610d81b10b6947ae41e884f01da20e28f4c1591f79478e0f4884482b347a48f18159028e48448f5921f02b2051c370885f2465484690f921107560e6c92188d4a43f478c908887723d2478c0ac81470df247ae90f883ca3d3478c0ac9211028e002c00c9231247a)) (q (ReplayFast.packedGroup 6 0x1ff2893c6a30b4d43f607081809e9303847a45097805e080c94e5045807e4112823c203010101de04a8076a08b01041364f499e9202d2820c3cb085213042464f49802a01b2391d1b10af101de03c83b30066023203ac7930e45002603a800900ed28e601e8a38877300f41dc4f45849e17548ba877a9e730a3c0594f33850e02ca797c42b0be11c4e01787129d1f449c1e083c322813a3685485b4838f071c1364783849e1e743c1473790321cda72fce5f021e04548224e5fa156041c83b4e5b8ab2155c26a851a97f32fe47a28f3302123da25fccbf9020a044c82f4bf9a12e0434820472790321c9a402ce8d1d1e09b23f9c355075d1f2611d915a8f4b1f243fd87a48fdf104c22847ab8f563e4c0878f3a8f57042c08b90808f23195431d475d8cd615ea3a6d19b04650ffe01a806c8773035c02743898712044408381151e710e261c48117021e3cba1c4cf490216411a1b5c8ff126608a449442a584760a92169c5f121520d5c1d7415d8c560d541ff413982720eec7f5815d02720f0c1e083bb0772397c80c901f203a0b4c09981351f5e0dac085810f1e42405c94383b3098210a422b845b0c220f9c34b83ff0d66122a1b5c3bb078240640998faf024207ec1c6838b06d6201480b436b87760f0480c83c3203e0dac03c813503f6397c1dc838d076613047c1865f0af61fcc3fd8791250e46ac810816b064a2fe21b5c1331f5e04840fd87ef1e410b4e09c83c30776407c1e0901902ba0ee4169836b1e4201e45259017021e49947d7436b8216045c7d7926f202d0b4e09c83bb203a07ec1e1901f078240640ae83b9071a0e2c3a68f211496405c335857b0fda1fcc40b87fb0eba1eac3c887c9089e125c1698faf06d605fc18d90fc85a701e421a80ff249a0a64810832505a50dae1dd8faf06d6408419290fc86d70eec04a8ed1007a0f0c80f83c120320ee41c486ad249a123c1d483ed1cb616fc27e836a9cb749f47d74a4ba4f649d23a6c1fb071a1d3490f90168e9b0ee41c6927b0e9a4082402c66b24a51fbe1c592548e9b199c901415d82720eec0ae8fea85ab20142ea415d82720eec80e874d02ba04e41dd838d071607ec3f78323202e19ac08a857b0fe61fec3c887c905aa0b4c228824107c6292c5f9c037014a02ea525c3bb243120c614d907e8fdf479c09c476b848202ea3a6c15d02720eec1c68f21202e487c80e47498e022eda0b0c7d70e9105763b58e5b099e04e41dd901d02721dac5258e5b068e479c191842900f2125c1dd838d03f64084333857b0fde1fcc40c87fb0e9a20c43c886d92252048423c815d020e3ebc052803702020a640b0415da252048424b815d081e2fca894c0792252041c9368faea25301e489482d2a4330a6c7d751e787763f1272dc1390ed60f041dd84bf2031292e1dd8e5b097e0d1c7908fc5013604441918a4a9cb70f041dd90188ed704e41e083bb071a1dac1a38e5b00f20ecc80c901d1f8a408421481fb0646199c2bd87f30ff61e445fc810708b6115c7d78611014a1a5c328810097f30f041dd901908520f0c80f8e5d1cbe0ecc03c83b905a60a6414d8bf91f5d44a614c829b01fe3eba5fccbf9116e040422b83af015618448544e5b87760e34790901d1f8a40840fe866723ce499a3fac10721f91dae09c83bb203a04e41e183c107760ee43b58e5f2032407c21486ad24f6122c06792868ed70e340fd876b0af61fd43ea872d02720eec79092671f891dae09c83c307820eec1dc865f0ed60ecc72d476b8cbe04e41e183c107760ee43b58e5b9cbe406480f842922511dae32f81fb07860f041dd83b907324064790901f1f8a3fec35681110106396c396901b0faa17143b59218a4a300bc2708712a47b12c4226413982723fa2913c38b07ca0f5c22687c70f79486e3f788190f79486638492510b751cbe017926301011c8639787930f8649a202ac8090e42014e02a800100a5478e1f2921ca267098c1a0512f80f246aa839d19509c2489a72dc38d005e46548b580848f5318ac90d474b834a0872151c23b054504e609c90088e6b1cd440b874a827304e483983bd0f5240323a8c7930ea11ea63d483b3077e04e432f83b90852396c80851058c564862854c5710ade17c23d4c1390f5241ce808866b20153e06191815e8f5304e485487a923c6402432f8389077a3e0489786672266131491e842f20e6117c1f19215220948f632f845aa3c7197c7c1c42923c51ea68548397247a40247c181390cbe0ef47c0912f220a199c017808122661cbc3c987a9098a0e241ad83e308b148f6854900920220efc260923d072e04e432f83b90cce404c80a924d0d5a04d4245921908b142a68549299a01244ae1de900ca153402480883bf085242a409c865f0772396e3338e5b2026405425f9129a4f61ab422a921b091542a67c1838d25324a7c8948f7f215244048959266a53f3e0c1c483bd1f0244bc882802f253b13a438952999f060e3494f929922523dfc94e9100a5334a7c94c9010a53f3f0c0888f1ea53304e433383bf07323e0c1dc838d1f863c7c7fc9013202a0c8c04186ad0e5a1f543fa876b232a08c4807821325314a76041912b8e5a1f543fa84e90af1449e94d912b078a449a94dc3bf077a44c294cc5c50b754a5e0f2857aa52b00841d7524d89864932949c6b509214a4635685baa51f) (ReplayFast.packedGroup 6 0x1c543d75341a68220ca43bc11310ee4d329b7c3190d7d4db61f092d4a6d71dfc3f6857a93030e844c0848b06321ae29b4c1a103ad0c461889200a6cf10bc22b53658752115a9b1c4bf251d4d861388f44a6bf10d4900535d822601fa1dcc3bb09760f3c3df802924860ee2947c3cb251d4d6e1e793598f7a1c9c9605357826648029aac6250aa54d4e0038728a6a31a1c262845b0752164a0bfc13302fd4d3e3bf87baa69707ac9a5534d896a0f3a9a5c56309c615e40ca87598eb21fda9a4c7bb07994d1e03a87c2a2ff45fc1b45345837e07a48b453438d0e11529a0c7ad0f7d21de43b807ea67f1f041e8516b8af245ac040533d906621dc040533b88421e028bfc52122fd4ce6286826ca66f0f1c1ba5073869e41ca99ac43502854cce015924aa66315a42dd532f8c2e46fa995d32b06b94cb62ba820a81cf0f94073530380524c0a91ec03124794b9e01892e6a65746240ca530f83ca4c3a91ec3e5247a1e941ad52cb87864b2a98ec56303ca4c72994c78310294c9e01884e906bd4c9628985bea647050c12b80c9240d4c862b18780a63f1ab42da531d8efe1fb42bc531b8ac607940eb52ef82024bbc07e40e786b61e94073531984ee18c298bc45b08ae184432685f08627195c18986b886230c4408053158f9e19ba91ec3e524794c4e0d684d903094c4627492f8838f07140e3530f8ac64652986c42726170f143bf5213a4260212984c1e322f94c1e1f392d481cf127c0735305814a0402981c3b924cb00f41e083ef24c94c061d781010cb20a8a0adc0d502b5175691f878d0ba94bfe2b381d6a4070f0c901521586a2485297ec0e520894b961a992e4a5f7011c13652bd80f60ec42b485c1079646141ab92bca5f315742bc52f787621a341f4845ca5eb00bc03f8729235e4a7a979c569230b01ec8c252f188ba0404977c3110fad4bb614480e8a5d7484c03f49b1879226c2974c03701254b9e8bc87570f4e4a7a972c56922514b2630692c8a5c7116c09887d6a5bb0fbc96e521587ca4852970c0b30c3202d296fc4c508b54b761e184ff06c94b6e01781f525b3139496bc0812427484c1ae52d58ada15ac2f852078166481c05a52d38e2a14a2968c3ef06cd1ee63d187b8a59f3cbc2f8856d075d4b363c087d0a597159c3c051f58ad20f242e091f4a5930a2c42752c7832202f612080b7817a003405b52c58e4e4b0e0f18080a58307a404052bf886e17c295ec3b10b261fce346867b1e5e1fcc2f852bb861e1f5a95cc75f22f94ade34085f0a56b0ec4959c6870b254ac6016808522da45f2957c65f0b254ab618986570d7d47f627791fc89b7135426d52ab8fc61df2954c7550e520212953c3db07f94a9604a808ea54715a42e0859681cf107422640df81ce037a93ac41d24e94a863d1807ea53f13941ae529d8c221a6294dc20b01154a4e01b80baa51f1ab4245528d87c60d6a943c20b012549f600a806ea4f702548d45275893211328c2c3cb23091c3e387871d00a149b630b9267851246fa932c71d22e60d9a525c3cb1495494e92981d6a4ab075c9358578a4a71d8c3dc525185aa1f82926c02f24970f941ad52278af60e3c2274817886a205a90cc6ad0e11481e30c91bea40713fc1b45201814a03f21ffc0e107fd47e6017835aa3eb142c2dc40e383fa498206dc0db01c609b28d2c2171a0d455605280b49d1f195c18982a296b3007c05949b18a160dd23f5c34f0fd5266e256922690670eec1e84829869e494240fc149234920762b8928c903300d44d8481787964932408c3cb25252026310899a900f077c5184801882e2d623fdc62122a9140e31085028a031884280435b869e0d6a1afc34f06bd0d661a7835886bb0d3c1ae46318c3a18c2353c61f0d4d1a9630f86a486cb0d441b2436986a20da23f4c51f1bbd0d9e1a883668faf08ec947479d9d1e0eec94d4793879649ea3c6c79d0f191d063ce87408ef720443bd47638f261d8a3acc7930eb11e0640c87808ea720643a9473f8fae1cfa3edc8010fb50b5640f82d48f9f207c40e4787903e1e1a39ec81f0e791d0e41487428f8b1fec41940079012001a3dbc8090fd11ed640487c48f5b20243d6477f902e1dfa387c8170e1d1ece40b87ce8bab201c2ea43918f6e0e423c0c7b507211dfe3d98390849f1e04127477d8efe093a3bdc77d049d1c463bd824e800f1c44003470f8e1e001a8f8c625249518fe37e863ea3cf18a490048498c52481a1efc3df109108863138220852b0a548fc51c98a5a47228e3c629238d46d637591f0a34f189c8da469f80f61a7a8d0c6252341467e312919e9c2318948d34b618c4a2d8207fc07b01fd03ee03d80fa820301ec080410380f6040a1bcc35306f10dc61a983708d6f189c35b42a984760aa2153c23b054d1afe31386be8d73189c35c40fd80f603f21f0c35507c1024603c8090812701e4049408b80f2022a31ec6250c7918e631286388c6f189431b46bd8c4e1af228cc6290a31146e3148e108a2f18a428d45158c52145226dc6290a2d0dde1a9837686e70d4c1b9423d86ae136a0c2c23d0309023e03c808e811b01e404651578c56455a1fdc62b07f5100e315840287fb18ac1fe44018c5610028dcc6ef23e946ae2a291b8a2eb0f8c22b515b8c5e14a284bc34f212d44a61e483ae9e5f10b479747fd87260e7c22b47d58faa))) (q (q (ReplayFast.packedGroup 6 0x500c50d89a90bea09f417a83310f2e1f3c33786470c8626443bb8a1e84d7170c10f895910ce01e404d81470b8e15d436083ad07361bf437186ef1352287c50d859b05ea190c8ee82ab28c22d8448a822904d551862f9860d0cde25c44128271239a0cc28d1c54b2345517e142945d8c2646faa2dc6f3052245eaa2cc1d31279515e7df829b1f4951560f58f4ea8a71dc412154518c8e48faa27c3170d795136363944b8c861a9aa24c411082e275c058889aa88f0c3c2dd426b84d6231aa22c67128871f3c406544188ba13741f1835ea87f1a2c22d543d8c921a9aa1dc60d051618f2a1cc28b0c1a46fa503c2e708b9278616b91d493a72784503844913a550de1878b5ea86b1a4c2cc49e1a86a111422389e0a86b22f422188d491cf118c23388e690c70d4c1aa93e286df2194431802481a303441b79104a8671b6c8bd51ef85221b9c8f754318c1613d2a17c1b1044550b63588137092150ae3de8832a853496c118542787a650963de8727284143e687c81f91ef5508e037854d00d9508601692c2a58b20cc96287bca83f009ca0ec0810e4e1ef49b846918d2217c201dc03900750bbe34582eea83707cc9fd5419874e16fa0ecc56703b1505e3df927e80a300f40288832a82b1bdc0c054138b4a1ffc0eb5411808601c2a07c53f069550361d38024a80f501c1e8469f814a480421b869f28174b841f580b4a80f1ef439394068fff1d8c3ff540980860dd29acc4d50a294d1e9ac83d080a34d1c0285407805a4b0207cc29b021e03e2054c0a9025e03f2a02c1151f010bbe19e82eea777126c9dd49b987a226e41eb5403867a1732a00c23705fa1e0a281c19f09a6140a8bfc02b0f7a1eec3df87a122e6490c8bf835ca7ff0efc1e9529580f610e414f9294a7fb15a41d893730f220eba8c8c03123221e9c8c6849309d207ac2b18197273615f412082990cbe0bb2048c3b5040e02429fdc32304654fe60f2856327ef0f4c9fad21b0af14fce015835aa6d34da43fd53f187620ea42c0845c86d300f41b453ef837601429f6c1fd01011e961ad87a508954a86089844f25421f329efc4bb01ae4f7a9a1d1af06b14bee21484bf2685011602292fa82cb059424643d589720f529f5c1e30e5d00ee01d8778a7d307fc0415263897a498c9c9407f916601fa894c35322514f9e3b682429e8b134c7a253e5820a4e4a9f1c0cb25054f86131825301d14f7e02993dda4861efc1eb5295a52a04029edc03301194f6652b841114a14f5e8cc81d4a7ab0eec25d83cea7a712a41e753d18a9a073202ac0550e514f260ff80809583147c560537788fe0c6435e5337a66e13942749032a66f400c27190009ae7026c2688d1b8766024a684d283266e0ff25d6c61d050603043bd42cb80d615341c242c7858e0b2c15d8d72975334246858ba9055a2eb2685cd0905620adc6854d0d8472346c9bb8d0d057e2ea2687c50b043616e2684cbab1a120b0c68753779a360ae415b8bba9a3708ec11c8d1b1a120b345d54f53847608e49e44dcf9ea64ddc6e74f539eda07c40f78f529edb3db47b053cf90f60f3a027c02b009d4f360178080a52708e411f9292a7971a2c22c53c9867a1a2c17453c7837a33da8cbce651cba38748cb8e52a6ef07f47b6518989d2138c7bc47558b864dda39cc7550e7106668c48198a78b13b479752eb805e4baa9e1c3a9073e171428285b8a193143c1bc4f6d83ea07fc8644dcf83ee07cc7b64dcb89d23e7a6e4c6830c2a11625abc64326fa19c45a9c7cf1055070e17a8229033a070a5a8cb511b922d4c2058b569b93103c2068dce96a337245a884171b954f0601a803701314efe96d8fa6a77b12849ddc3bd07a94ee643d83d0a76f21ec1ac53b587520e5c2e18592a63317ec98c533f8e32209261ac5231869369e2918da6a42f483440d4df3805e485a6f3c3a9073e379631486270b69378e7ef8f1910523f52024c3a50756097c02491e896fb08c409c89b5267d2d6e5c58b7b05722df2400cb5b1002378c20684091bcd378e6f284131be5200620a8801081e378a9d9c52f238d4ec66708dd50a4a377a9d7c55d077e1dfa9a7d34f07a54eb60fe857aa7571ef41e853a9877a4ea43de93a6a75310741de878088bf1ca439391af0f7a0d6c1e783e3092e116622c839708bd4e9e25683cea74b04140fe8082a74700bc9ae53a1886a04cc246539f86b61e94226539d876a46a2072c0e5048a02ca9cdc56303b54e6601e8366a72f12b41f283cf272b21ec1ad5393805e01fa0e1c27903854e462ba820ca71f1af435b82530bb2213a2cec54f16c116562ca83990b394e363258477234d4e2e21a80fe8eb711dc8d385e722ad193e01291e9035609b20e1c1c30eb60cca326c64d0c9e0eba9c4c3030d494e1e28f87fa83b3085c0ec49b186f6010c4d853858766115a8b5c02d09c645aa389c34f0e254e0e32586df0d294e06324923ea6ff17fc2248670a6fb190c352537b8bfe09ec1628242a3671b7418b85b1044137763638dd785f20cc26e9c5d90bba11dc1fe82630c75338e2d586bc99bf374c6718cdf0a3e33726e9cdd70a4a148c6e94dd79bba14846eb5197a32e46cc8d79379871a1efc1e853778ad216629bac64b0c7549c620e9270a6e710a41e583aea08f00b48235371877e0f423d7c4ff0f5d45863569160a4074d0490147af8a4e) (ReplayFast.packedGroup 6 0xd72a69c87b231d4de68c7803109d207dc8d793790e45534643d93bca99f53243d354cd895247821acc3e306b14ce61bd881926720dd2a0bd1af282d0c3e187821ca7af07849eb51958ace46527c0c1071f01532e27494c9892645c2a63c1fb0eb945c60f29170a6d71084a634a118aba4daa503cbf3076610bca3a8a071421531e084844ca98b0cac255815ea4d7085c0f2926a88df048c213846ea7af0c8c14d823127ae1d92a61c7870e2149ae97f926b2621530627481f70af152fe41a9310a32b085c2d2517983d6158c8ca875922f14fd69fa8bf8a8d30ecca3454bd8222057aa5dc42f260952e6210810d089d52de1cb83a90b314fc61d8859527e2166aa5ac3db07d552ce1df83d4a963126c2598f109e070eec1de8f02a17b126c25990bca95f139468554ad8c520de2a55c37d00e14b3e1d892cea8df0e4ca37517f877600f48bf54a9a8ce2fe2a53c3bd084e1dfa985c41d0ace4c2aa52c421083a41e2a51c427024603daa50c23904760bb2a4fc23f04760402a4ec4a9097a452aa4dc02f218952661f28df2a55300bc0fa92a922f14afe21c92bea92f1efc5fc549586b6524e43d83d6a9230ef49cb548f872e52361d4859a93374e8c08987270f7a266c9a6548b877e488aa44c3930742166aa43c7bf27755216267845aa90718ac067826ca6ab18a49aa548187621a4c7c15127878a449aa3fc60f09ed4bae08992eaa8fb21ec9dd43f789ca4f4a066c0cd07ed342e018932a858f0b1c685547b87764d329a8c3b126a145ae101916aa563078c95840f9884203e2a16c4c32859039601a80e480930974024547980624a7aa26c2f9289950f617f943c8a07148428150c987924322a3bc4c527954e0617f9380902f04cc40b48098a422022391c72306b951d61d992e8a8bf0b8ca2f54738de247c2a38c0cb22090f7e31583de852b182414a546f87421662a36c56703b551aea3383d0a86b0ec4a1a5469885e44a2a33c87b06b9519625383d2a8c30cac118545983c637caa24c69325e14f4e1ae937b90f64dc29abc3e326950fde06583f728154d2e01a80e122a947ce8f985b4a3f3130422b5175a2ea47e29a2c03d009d0da61dd8368a62307dc98852f1885e1172968c133086a03f295dc297109d4a1627f87eaa44b08249514f49806a3d22911c02f272d484625d920fa84a0f5a8f2c3c7075d47561de93b9231d46ee1e793210f79467605680249b9f0f8c6f94bf9877a4f4a5b0c41d089d28d608991e2943f13949a2482983fa20a250dc3af142f0d549424a118766029421792f124012646014899093f700a44f5c1bb00a12786305863693af085c8ce49c386a210741e0877e8b6f16e42db83190ae226a623f863a932306fc9a54971886a4d5a4acc03d11dd253e1d993668b7b107498542df85be4aea2dbc5bd074216da49ec3b50125245605280fa91df0f0496846718c8e19c2463c60304850e261c48bf8913715dc337486787560e8c42f816709211e6e2fb8525065b0a04318426b875a0e8c908821e8387033c0a24013838609ac43383ad073601e400580130f36165c2cd832d142e468c30391f10c6e1524912432d918e25c40e1893d04d6219c5ae91bb13520b0444d89fb0daa0cb244dc14704ee17ec03c816d02e60264477889b00961cc6060873101b1231e0e183ad07361e6c2cd893d04d6219c03c92c9142e231c4d48b5d129e27ec0b980991136103c20a89c313d6275c0348453122a131c11584771fca1b2c50f494f84d64b24a248a16918f09ac9648a1703860eb41cd879b0b36219c17191d48f371e6c50b88c71352070c49e826b10ce253c4f0899123764794a2c494f918e26a44338b5d001600640b880b28f37231c4d481c3127a09ac03c945b05224b2441e884f0bb2373c4a78959044a1e6a4a7c07b06120aa417648c7838628d449e479b922a468c508432d9fca08ac90741c38f3609ac0e18a17118e26a41968a1b0da23f942fa8b6110ce0eb41cd85750b26253c4ac8229241d253e10f91d70b3e287c17c864326fa2d4c337432d80f208342c68a10838709ac00580192592070c8f880b28387231c4d4826b259225c41388b6110ce01ec03c8a1b2446468c48a820d038618dc8d092330bb2182c44d8b5d04aa094c4eb81470552086c9bd894f12b21dbc114832c8387245403c800b002614742a485c1043e026c04c8959028e012c03981c302e61b4c4fd5223875a0e6c03c85930419231e1359223118e285c148884f0c16002c00c80ba918f488c4b88b6110ce518417282d91436264432388c702ee2d72463c8c7143617ec13b89fb28c71b3c223867128a62082a30c26b23aa219a911c26b10ce4b241708a1723ab46ec1a34b6185564772135c26b00f208345b089a904d6219c03c893d23aa026a907d20f1229475603c833d1b9d1676305859c96c32d8449e826b146b475448a822b1469483e90789c2a3ab47549118866a8b3074c4ac51d590ce01a44e14b6184d61e6e03c820c8eef1804121426b94221b0443380790b86026c10f814712b209ac50b8b610eee26443cd89a9237705dc0b889fb082e226a3cdc2fb0aea1e6c50d858d28b11e6e13e85f50566191c198879b0cdd1dde50b886700f61ddc8ea8b5f054e46ec38382630bce05cc261889b07fa103c4f54b618b86087c4ac81470b8e15d436082ab0d12)) (q (ReplayFast.packedGroup 6 0x4bfa55cc25d04b6086a544d25b07ad117e017845f0101016651e82091c9e392c51e8e45154a096c1288341064648ec5448933013e016468f4aa583be392a549c38b273d2a16214845c94e325dc1568994947b3914725825b04a229c451e83411c9e0c8c11d93352a02390a51ec3b5147a00cc103809294e3394c72593791cc928f670e8e4b14e22a1410381dd013a094412e81c903762a4c73d825104be03a451e4a93837653a47324a8594e20274128825d1c9607242f685df0472077c5378a8503162a4c04884f894e30274128825d1c9607245528a7114eb06ec0ef8a6e94e3392c04e8aa504b609441a0825d039229d455c81bb047608e45388a73055a568255cce8926f23a4a53ac1dd1c960274552825b04a20d0412e81c9157239e474481bb14ea52bc1958e911fee171c53e4ab99c960274552825104ba072411d8239157206ec53882ad14e52ae6725809d154a096c128834104ba07240dd8a74954b096c128834104ba07242f685df0472387c71181f306462a24a4f8aa51572164427c42c3858632ba554d2b90f7928f606b8a3c80a307040284151955205440a48bf495532d340a68afa954b08ec11c8aa515520ae455d4e29837638a2ad0c23b04722e52a4fca7503162a9299ac25b04be08ec11f80fb266a527aacfc0371279528634994a0a3d30ec4972406183d2237a02cc05900c247a2acec6010ce1566e103893cab331f049345597885e527a967c4ef259d565600293aeab271c949d1429f814a0a7c08046358e1a1c2431a86b104d9564630b85f0a28744fc24f9142ab1f00b499e435989ba0d629e2c4ef278956361cf845ca2db0ec48b6551183ce54429fbc1eb0ac6138c9fb53e982164fa2a09c4c915794be625c8dfea407159ca0940018002480a90dc02d218923be495818b127d100606584008fa7133c70247ada4364be2237c1eb032903d61f7812308de109c08387d10fa61cdc3d688ef01e90fde01883f6ab1712ec43d537ba6f6463a718c567261938be7188e2f04d951fe1ab8395074e1664a3f8596ab13061c4bb4f6783ce3d9a942c4e52509525ea3c91af292d3e6e1df83bd1f35561e2cc85950ad613da0ccd47909ca06629f8c02f0f424fc2aaac56d0d7145b634995548d2345b497f467f8cfe1a42a4ec4b52939426e25b9136814f0f9c05380b49bbf377c6ed852319c10e3e30a83eb0bd613da07bc0f7071e076a831d09b20c604448265585a66a0402a9ed53d0e51560e0f4802f25b10756109829903a94fc61ae835b09ba0f8c9f85581a05e26c480648ef800623baabfc3b1296352dc22d40a1a87202e2003c0a1000d3c2ea588f0b094e3c3a8fcc42923f149c63349270aafb0ea422e557b877e40ba05ec3e300a7014c0c880d5017955e605280b2aaef0dec1b95493a9260d72abac6750be155ce34983b10b35178e2f183ea87ab1efc1ea55718d264fc297ec03500e24bf4004556f8e5246bc8c7556da2f6213c305845caa7f08e4a9f5077822e042c83b517fa2fe20caab5c7c126e155a63de94b28f7315743dc556780860ddaa75c4e929d6463a1e6c3bb0799559625c872ea5af137496b5563871a15ea8dec6672379558631286270e15557e99b8712aabb0f8ca3b52238776488a946d28d28ed556e1f19395a72a0f42a08c37b28215566a4c8f068afb158c2be55578ab2155c26a84f8a2eb1e848ba54c5820a048ca625555885e116a43dd47910f64ffaaa9c02f267955462608458aa9f4b6c8a2405583760154a10477f83fa1dfa06ec4a501b92d8624f8b60aa9b12e49f5554b877a12840f188deaa930ef425088dea5031c9c940509b8216041484d5547867a05f23bfc4e90e2515961958162884b1594212877eaa8b183c27c45a5877e1692aa1c3bf29355506a128832aa7f0a14136553da35e51e2a9dcde724ad54e605383ea902313042148810aa6f49ac86e5535853607622d2c55d0b4954ce3dd93baaa6347ac0c049eb805627aaa97d28309294d261df9348a497126c1de924aaa5b486c1e6524b879a1ef43d08031249554ae1a58ae2aa5313a498e5253842e159c9294d0b89ca077c68542218dc20882a93c1a503955496a3e918eaa470c241a15453a8a61e22a90c1db053252ea2bec35d236215f2a51c12124dd1cd608394a30e6a5362a8fc4e903ee06ec685476b81421daaa8ec701068d53d64da94f4aa370fbc4df551987de545e1fd89beaa2b1d3c3b45513861a1af232cc659054d544614d946caa1f048c2138470aa1b144c1bc550b820e528e14d94a2aa130f942569494aa0f20cc3de87a127e61efc92187bb22e60eec9cc840926895416a7f87bd2a071e849994cdd870e337273bd47529f2077473b52978ac64a5a9ebc21727ad540614d810717c553fe25683d6a9fb07ec33594fb8aba15ea913c1fb0cd6045491354f987661172a7bc32329eb085ca79c1e1046153c63cd88138fc6204a16ac2d50fc22022a65d18f29961e9aa77c40f13e153b61f580b8a9d71e9c249857ea9d313a468553cfa79e463aa73c4e9142953961c68723806213a40fb8722a9c712d487254e180624e5aa6fc3d124b608baa6ec83329b721eca3c519589fa46529dcd18f235e1efc9ea40dd87de11ba069d18f07764ee2051c0dd0146034aa6cc1231f01535e2b181eb03ad53563e087d52329505e01884e5282e) (q (ReplayFast.packedGroup 6 0x176c0c255db82ce0c2c09f48c391862342aecc2bd1765575e3618c2caa1b011c1e4950cabab33fcad94be597ca2fbc2088be6918722f420888c2aba71b3c7fb55d19e7a3dac0878f94ab9f02bc04555ab8bae46fa831d0632b5557360848fa8ab97517422c55c985125172ae3c6fd1005571648a95c382ce56baabec3992af957065d88be5057a30426e5cdcb1ef156fe5cb8bff03122eba604cc090d863012569cae115a611ac53255bb892a133a87fc84f28b61bfc22c4bfd8c4a189c3814bfb97f6301c2218bfca13356ec84c9061021243faaddd5bb2096043c85a55bd853607b45d555bb822a041c84155b9987630d45d0536d8b3252dc9b655af861656ba600cb970a463002adbc05d1bb556d622e84d087c30f8432e85f0ab67189c186953eab630c2431481b12a7d56be706813a9bb705d407447e98fd2376aad6c06722b156ae79f81071e9d56a65cb85251809569e0708386ab4b1b0c7fb5585986e14845d14e0dab0a03ea67fc1ad2b490a8e1448307054646fa3acc75919fe3832ad2c1b32339568e22484471591568620388609843230445f840711a52e365c68c21182a11ac6164c2188ce11946104b8d97062e042318b8cab3b54042218447149d563e05680af016246741b7885d10c655d6202886085471764151553baa0229442218a4eaa032964567844515bd53a61b69282a1f343e40fd81fd1ec9536e5d98bbb08862ec28cec0af23394d260d39348862b069418a53418c9248d410b93889e67536c9de400d801200347999340a75710849d5834f264153362d8821ca97300b446c549f896a044c54947ef88421fbca5c47ad8f5a4dc2a37c07d0135467e34384ce8c6f18dc8cf86070b254c6e3af821726354d961b6837ca693068c012531589ae0092463c2b7118d1ade32986b695270f945499396a6170ec4214868708b548661a7930aa3b726c47eb44ed8b8e13b2704c39926c9350e2fd93191a7b4c544064d3980521d9c3a9819089db13b496a868109de1652276c5970b3213bc276957499f733ec87381bb1e1933ee0de81bf1dd933de27484e3223503d61e080f498ab135c0c24a1b819211fc09f47598eb233dc28f8cfa8eb314942918e088d1b098412981c888df11bc3ac91708cf706fca5745818cf616043468a1a94174ebc9a449f78f5a4ffa4f3c3b524312576323866f1287485c91f48fb850e517226dc52f09b505062fd8141263123ae8ed931891cf239c50589e708d623aa473c8e713ee119447d491b9286246c112895c98a7314c69c8c5508d6350a629cd3d18a6118c62b4d3d88ca119c69e470f86a200f4387518180524602929c3b124a551a615c959ca8b301eca3453ef828e533285ec4b521794b2e1a892caa74b13049d2517d83be45f272cc2911cb10c460528310902304dc40853ad879654ea051c03f014549f6067927c9cff016473f4ead839e3ab2687c3c91a1d2df62ba8b7ca60301ec9804d7382ee35ca98bc3a9262d4e962149384a73311947f75341801a481a99cc04326714cf60f190c4a5ff536c1e852fb80621394a4952cf80524fba8c1c4ed259d1c7601591830e3e1c7492187a122e61efc1ad9399080a0f3a974d1f304354b8e2da91f30f214b7e1958ff6a58315749d643a18742164a953d26f25c652ea93ec479254d0036006927c82f303840bc52b9a59202ca949c3e528b14a3e39393eca4b316c418b86b8862b0c541114dcb89ca372a926c729235e493214fc439053d494e34392dea4770f2c2df85b90d5a173a8f2c43500f60d4c8f25227840e346a90cc20725d1462e26192189d770d4c1be88589d2712d49a687bd0f8e20d49134e91877e4e9a73cc3b125f539a60d684d90a3139960ef92529cc3090c08d873f0ee9396637e853d0c71390e14886090dfe213a5f1c53d233d0b5631084d305a92f5e0fa81ff21852ea6a3785ba8bc7175c2f145ef8bde177c1f542c7987e30ec3648c2685832ea416382c117aa0abc5eb42c185820ad45f14e2189462b4c56e84071591387e2b5823c8f5310a494787a90f2511ee23d8473075d38761d886870ea9159625b85649a3f182c42747638ec6076a1b4d34106d1342e183865c99bb073c101c02d040645ac1c690c4954700d45514ae9806e44bc11f41cf839e394a11fc5df0bde08e411f83eb01752ae611c823f006e02ca0e7caa51cca073c0188ae91c5607a4862933d25820e341df872d231a075c1098ab895d3073c12e825b2526086c1f1835b235e1efc1e8937107762ae67348e6323ea39622f6c1bd1a15073e28e85ed0bbe13dc12e82510a3a073c2728cdd037e06f47104aa5806a2a92553c56907624dca552c059154708e411f918a954302549ce4a9d83d2563a51ed289045d28e60dd8a388ee71f8c3b94059947a38ac02c8e4b1c8a399454e87bd0e4e4e9499a8e42953b49fc7224059947a392c11c8aa51572016470f872d136a026c553822f15462a0c54e858b03162a82553c2171cd101667258a3d0aea01641558ab91c3a1b0434485c30b3e347c722823b0472026c5588aa715462b9c32386010cde508440d8727246a1ef49c48bf915d21ab47304e1d9cf2096c1288e1c9cf3391470f87270f7a39e44cb8eba9cf31c9c92c4e4f80c6016c0124e1f9a3e50847254e1d8692016411d82390d260ba268fca3d1c552d363de8afb8ebe) (ReplayFast.packedGroup 6 0xafc7e981c101c23bd24a1c0b11312261c67f8d92917305c445c430588ce0c14a2548b98d82111c2fa832d101a1f3c5568867857e19c22aacc4b19860bf407682bf0c8e250c33843398aaa0af41448261068205c40ba80b1067229422aac289057a09841a1834102e21bf452a42bd857a1474a1d82bd0aaa147414481ca8e9322e445d80248aab0af4610855524da219c7a080670e912dfe5bf958518612dfe5bf8b9d0a3e2e7a5bfc5230a4a30ba3f4c39d28311d260b8809e857b0a2415e86130e921bcc4274749857a1fa461085552b56099411c8749175647ac04d80b116fd2eae15e87e90e921554058834702e22dfe5288411149d1fa60ba86f9068d1d262aa8c290aaa0af4058833902e20d1c37b8c3a857b50e43a485552b6602c415e8bb11886575c614433999ce293a15ed43901620a8cad995df2b560bc418585550fd2308414482bd0e922eac19c80e1237e08441a385f30e06171c0e5845917ca2ec45dc8bb516fe304c607812517312ee65c18c29173604946164bb5888642d425d913897633044615841118810ce605885552b560a24074915906723d0a5c6c46108022e325d5cbc7179610445e88bcf0dfa4b223a4c7e90aaa56ac18595df2b660a8c0ba8e69068e1b0437f8bcf051202c4178932f187a1d245f48b851866302c6188f6f024a2e74346806b17fd1d261788c3d0bfa30ec5f68b87187e04945d0868d00ca2952092c2370c3a0674140832d101648d43bc944b26fa04940938217207d0af63f48c210aaa577cad982a3176a13743a48bd3057a2ec4734859517562edc2bb8f6c976302c4ae08bd308b230145d584431eb656f482b4bab97e2074c5dd42bd8546577c2aa8c212b662ed43a481e1176a02c41518555184256ccaef87492b822f3415e8411176639a45db4ba780ca03a23a4c4dd01623f4c827904d17762ec45de8bab174e2ee432386c31fee4d0440d91650e9141367e990650b2a413483150659fa607947f9504d8b8e4132831c3471fee05c452c8a5b0d86295a827cfd309ba0a243068bcd03ca3fcc2ca86fd109d2f365db8a450dfa05c41a34bb58aaa577c1518289265e2fa45e681d3176941360f18f6a971f2eec5d88bbd17562e9c5dc8b8f0bfe1b0c9a0880b0659410e2a1943a857b2fbc62082bd17711d263a48bb297a72f045e982bd174d3dbe2fc85ff18813d4691a943c984315540588c21068e05d40b88f43949e4b249ec4ce78822295a621c6cf0d8a310a610c5551e863084057929b0aaa3d0c610807900ae57740578395250d3086058939d2872015c673886318413d0e14482392b5609948f580e8980b2f9caec8c2a980330046024f4194a6295c2928a429e63127c24d908a9cd305d4a8e4ad794a229042338a5a9557209ca1e4867ab522ffa3f4c2a32b560c2c48a4555ab560c2c15189150aa9176e3f48dd48aab02c42aa8175068e1be42ed957d07320e9c14495b32bbe1c0443380792b564cbc8d495dd02ea0d1c37f87012b6e015c3468ad68bb70a2405895b32bbe15540ba83470e021be443386ff2b56176c9978dc115563fcc1d993e127b656b40328559276242fc08390869b830ed42c945db851202c4ad995df0aaa05d41a387010df2219c9968079051246fc05785db0126022c0c28395233a015c04e4867871255f43fe85bb1b824cbc95a47fd872656322aad5ab0616577cad982a30162219c1a389150aaa0e2422c8e090ffa1a1c37b85bb1b83083c6e08e6903de3d0c7a091a51e62044481f4f419e8204448274f4383de041c0858f43234a3d42734cfd303ca4694832909d020a3dba6e3c39b0756115a6e0d0631fe51556433855506a64bb40218ce695572aac7f98115021e4132673c0792bb92bb625091e0958f2b1c22284491ba12b1e6e084471b8d2aae7f990b7020e42122aac867054656ac18595c9068e577cad98555051203a4144932f122a02c422c80791556019c02b8065158e17146734ac7a876426466f8e690a320d5c8ce4aaba3520e4c1cc8ad10b7610042e2846506fa3fbc56382bf1555155605895c908b20a8cad5830b122a219c1a395b30512410c99791370aaa2bb289bc0b108b20a249ce91bf2872019c03285db0e06145c2e38cdf21311556144932f01620a248df94390bba176c38193e30a2e172489b806700ca155289bc48f08b22b4c89b50438162572422c82a32b560c2c48a88672b660a2482183b515a22bb404e8ad3237e1774201913788ca439489b93792291410e04e91a899cf50e43814aed99ce2bb4850810720d1339e87a905d02124252576c115021e410a56bd3b10ab24262569d5a32a0129b6673844919e9298615f95d290cf0a8cad995ab061605c419c8ad72592038448a80b114da219c247886315a22b4c5308aed2b96473c2f3864d078e4a0aae5cacf2b4b10445754aed95da0afc556841115652bb62238ff720be1b3c0768ab295a74b245578add15c22b4c2488433239e2b7c15f95a495a70f1c1bf8abc95a30e4c1cb849094db24545368fef0f564e7434d84a3155e0afc56f4a6d88ca455c2ee85e70d3229b45578ac914ca2b7c0768449057e417a536ca6108ce2bb42088ad094c32984531c41114d11196569846514da118c53147ab8f563fba56bc0b10512572a232c46508ce2b5aad5c2892b5654faaefc3090435577614491bf233a))))) (q (q (q (ReplayFast.packedGroup 6 0x16c03593491c9e56ccadd8185262617ac6844a5194a2068c04f8175130e1a9c25f813b00be4b24171851d05c2295c0ba82d705120d2404d82f1061a0c24092ca8315322a1c54b8a5f153629bc2fa86c3024929460ef8a5082770c2c09d4a5183460b843538a57012e28c24c3c1a305c6027c0ba80b100be226c35387fd2afa133c3768701066e1bfc327862926aa01ac2a8464f8346091c05680af05ae0b8c144823914824ce420083e080bf02b414481a305c6027c0ba80b1113629443158863015e261ca1d875b05c21a9c52b87fd2afa025c5298401099e010c38083370c9e00942dd953f00be06b43ac8a5914b7290c54a4a599f3e3e2c7bc937b1f41294e52b8175097e173c02f8a5914a64d943ac4a59952a28c452181f71f3d294652882890346027c0ba86a705c2295c312826904ca18a41a48339097e072c3ac8e871d7a3aac751954b1c79294604f817514a20c3414486ed069129460d1824714a1295e0198d1a80bf017c68d809a94a70d242e7826103964ec2528c1a305c6027c0ba80b111361a9c3fe957d05ae0a2411c8465015e290418583372b76293e21484ce9487078c5184a4186ae08e4a9f9045030600924c3d3490395226e1cd83ab08b91a9e04f855582ea4bb2232cf2f07c1027e0d182e30162116204bc1a305c2025c0589570812f068c1708555057a027c04b42bd806624f204fc1a305c60b5c170948f2609025e4c382390512068c17182d705c2025cad98555013e523ca4482ab08ca0af45218a4115ae29645248a53148a296c528864705fa17f4362889b16a61a9a521c1a305c60b8404b95b304720b5c2aa809f0135257687681e3171d0af611c81a305c60b8404b95b305ae155404f809b03460b8c17080972b66261c11c82892912523c16b8555013e119415e4185830a4672232c30b2906122c09f42bd8472068c17182d705c2025cad98555013e0aac4c38a430b2a571c2ba82bd12ba1194a9f83370945119631584651c763ad40868e7492bb257453282fd155d290e2ca85750512171c1a482f106160af404d92c9094625765328adf15ba2abc57080ed0bea1b0c4ae49878472068c17182d705c2025cad98555013e165438084d091e7261c42dd1cb10b63cf4089904a90b7216c8e5409fa91e05d40b88167066a037c19e80ff057a027a2aac0972b66068c17182e1291e0b5c976817502e2059c19a833d01fe0af4a9f809f8c4a18ac2328e751d7e295c52740978162155414481a302e20b8c170859504c20d2404f805f2ae224f404b806704d208e482285c70dfa523c479874129120b5c67f930519be0dd4adf91cb10b641ec83a8f3d244641aa42dc109021a3d3204fc9e7013d155604b81a305c60b842ca82d705560a242aa95c710b602c4ab880ad2b86165413083390aea298c67d8a43150229e453f8a7b14e629742fc86cf05fa03b44ae4a679d8606fc7af4a6395a654ea42dc0b103460b8c17085950512098442d85c301c20d2252bca5714c603b452886cf14b1298e55a86cf155d295e53286cf14d5293e52b8ab301da29a24c4c02f2a11261e5218a530312291245cc1df1eb5216e0d182e305c216541448261012e0ce42aa95c710b64914ab8809111e61d0416b80ad2b8633fc45c8b7f149e29445da8a5891732b4c45c48f387360eb42cd48b9922a0af445c8f871f2a3dd457692fa917322e408288f3216a4b6c85048b9a106415c96d906890e742cc7c981052101216ea0185948e830e541d3859a8aab068c14482e305c2165413085c7069203840d182e1012e02c4171828904c216542e3957101220ce406a855514f62a440c48ad88aab56743a0855514ea3d6a3a0cf0f09723c1a2aac0551fb50af6a448ad1291a12420e0c48f1c41025e05780b103460b8c170859504c224f404b8289035206dc18d957103821d040e2806b2b8e03841a485c3057a216c87385551f29216e5628ac1157d1d060d182e305c216540e09571127a0c6c0e681b70b820af43a090eb1eb643741df81e929351d067918555805e4b0c0f1874c857b447c86789d71ee9025e0b880968383068c170828905c6165413083390382019415e953a867305d43808348857b068c17182e1038201942ca826105120af41a4870115a50af60d182e302ea2b4a0e0c1a305c20b8c2ca8261057a05d40b88ad303810af614483490b8e07320e0c2e302ea54ea0d3c39b072a4d220d1c289057a09841a0817502e2070405881a3034e02bc0569439067200941b788730822216a19cc01d2b1d0706144945d03810a8e208887483830ce414482bd04c20d040b3817102ea0d0c15180b108b2070437e89150aaa2b4c55882bf20be03b4533455585120af413081c106861bf414482bd04c20d040b88ae6838307042aa8289057a09841a0817105462acc14482bd04c20d040b8817505461044557455583820a2415e8261068205d419c83430d82059c0b88555089217fc15f8867104a1d0445c494385fa490245cc147023603b45318a648aab0a2415e8261068205c40ba8adf03820a2415e8261068205c4ad241c185120af4130834102e202c45678289057a09841a08175016211640b88ac906720a2415e82610682059c15180b1088e070463d8d9701da0afc48a905e83830ce42238289057a09841a186c10682059c15180b10bea155445c85231286) (ReplayFast.packedGroup 6 0x68c17082d717da2edc09381d3179d049e0d182ab0d820cdc380828905c60b5c17081c50dda2fb461d8bb7187e30f43238127101617d4ad881ab1742296460141ab986a0cb2093c2ff0c3a08dc906923503a64e04a1e86a5179e03ac230859f2bb608745c3819b034a049c5d082810ef1069e38081a305ae06ac5f681ab034e193c38086c1016207140d182e3055630ec6068c3d174217e433881d310422f3c40795b12b720cb20d5c1a703461b0415584f3130e297c2ff81ad0c8e19c4410881b101e483491a894303661bb438086c1038a068c15581ab1922290470c41abab62068c17182e10e021bb419b826b0d8207141448239065a148c6ef84071916288c6ed805d1bee46740d594828367068c155864f035a297c32386c1130e17fc338881b241a074c4a18821101e13cc38081c503660cb429184071abe358462e8d6906da11e420041b383a635ba0d6c98714be13cc0d386ed0e02068c19b86c1038a0b5c1558a690c5254fc0d981ac94d336bc2ff864326fe20844078dab1b4e0cb252fc70103460b5c1718dad0e021b0452f920d246a29940d182e30dda1c0470d4a6583460b8c155864912864e04a1e80eb08c2576c6494a5f930e13cc0d386ed0e02068c19b86c102ea0714171880b1c2e29760d182e3051217e419685231bc2384c0748a5380ba06b24c3c701034602c41718ded0e0202c40d182d71b2a13cc38080b1038a37ac32381a305c60b8438086ed066e069c13586c10162017c15585f50ce2208440d880f246a0cb46f789dd0a460bfc3528dc51bd2167c67f84da89e7069c38080b1130e33a20d3c64f03460b8414480af015a13cc0d3806514a5069e0e481a7012622e252cc06b1bb5261e32781a302ea0b8414480e909e6261cad68a53949e22e24c3c1a305560b8c16b81c509e6339466086ed0d8217fc32386711036483491a8943130e34146278a41a70250f407584612bb5261e0ba84071892336c23c84c88c9f261c279c1a30dda1c0419b81750162017c30b82e105c60a24abe84bf01d250d427985e109f113ce0d182e311361ff4abe80ad015e017c30b828904722904797864f09e5261e0d180ad015e1bb4380833702ea071402f861705c20b8c14480e9152a019c032805704d606b42ab8ddf1d6e290427b433990c60ce20e2c1c50dfe4b220e2c1a3015a02c4057805f2086185c72c862505c20b8c1448459038a4b248d583370dce09ac520875914b634a445cc1e911711d664f384f88bb711841f08c52888707a43ac43e1861a18ea19cc357072a4db427c41a9861a1b9c1a440978ad22ea202fc0b100be068c17082e3051208e41f080af015a294c0d48171130e024c2ed809714ba110c52c83390691025e2ed8097266d297603281a70391296e5638bfa8bb7068c52983e105c6176a52cc33709a129361cb839306160c3424a43398dfe0ce2221c4450312110a4c3c1a902e2026a2edcbff1b8611246ec41a9815e068c170808b14a6261c04b82e314b206a42ed817514c5176e7a784e91e8d06a604b898703460f8405782e10116296452d8a5305c60a2411c814714c6293419b86ff0e020ce4a9f80e91b964bf40d485da949b068c17182d705c2025c1f08987015e294c0458a59015a57145268f351ef63df47aa810903ee19945dd4a4d949a04242748f3e94b738fc2748e3294b3068c52980af05c2022c4c38acb07ca3c72529c05f012e409452981a307c20b840f58d2694a7017c04b8ffd09d24092528c1e51461293e019808a948705c45d34987930e05c4a3743398672293a4c3c3e103460b840f48a8a91e7191c4a1921710cd07168ac81c4907b11145d98bbb177a1b148a541c58c1a18940d18289047250ec427833d066e03a4a9f81c525f90f8602f809703460b84171828907c2183431f884f2b5a1bfc057808b14b6022c5318f9723223dd23acc1eb1f2d1a9e69c823289b32a3c54c8a87152223cc26c8a9b1036118c7a843e18d4e0f84ad6805f03460b8441e85088d4f1a9c1f095ad130e1d6402f809703460b84057808b21d207c47ad498780be20f60ba84d08eb356b40d182e314c51a9ead6805f012e068c17082e3107a05d40578986888b536c22286a71a81111622484471a61110e2228759088e110c5cc444599d633d42228ba491e71b3c3628d48907b0f84ad6805f012e068c17082e3015e022c41e8a4303ea23ca521c4d114c520f6268850887c356b402f809703460b841718289067a03a4057806b00ba0f8441e89878a12022c5218a6311e707dc7cb483d85c2022c51885088eb329b45cd46a7888a34d2284ca91152e104454644d995322a1c54b85f50ce10f860d182e1067a02bc04580ad066e017c16b86ed0e020f840d687591c1a23ca135c83d04d6246a0d6c1a3048e02b405782e105ae0b8c11c86292b6254fc0d68185075a197450b84d887c3068c12380ad015e0b8416b82e30472154c9aa95b12a7e14240d68185075a0f8443184d999fe119648d883c875b0eb4a06418587560e94012405f83460b5c17182890472027c058957d0d4e226c02f8185074a10ac216842922ae469c05780ad048e43fc4c38701066e293c03595b70aa64d5401284d908c9293e2ac915f0aa1261e04f8175149e06160d182d7260a068c171809f02ea02c422e839511361a9c3fe8987097e02bc056813b14a2)) (q (ReplayFast.packedGroup 6 0x2b4731919701d2397402c809515d103a60568e2b1cba337473140af839e3972056c5c11d5a397472593791ca5027e25c8fe4812f121c18c80cf0c76179c201405d860203043bc4025804a456402e406b89021e4202fcda101da321202ec1a305c2573c0d1805d01d2071417082e30162025a02ec0e9013d0096070802480b7423c798908c80af07940f88f54804b01ac0d1805b066e03a40e2805f0c2e0b8416b82e305560a2411c80b1279602bc09280250082017402b90452b6618ac52d80ac824b230c4e988b9126e24e42088946815f0d5c1d384f709f2171c13540ad91721362012c025016203a40d1805b279601ac0e282e105c6025e53188b90a11009602f8289015a02bc01284d700b6185c521806709ee025c2e384f8812f03a40e281a305c61c0caea855680d7017c30b81a305c201e452780330126015c1ca85890eb1018e017922906bd016e02f861700c613dc0d182d705c2017c14481ab00c606cc05680af0162016c07481c505c617842f583570bca135426b95c50276025c186812500ba015c02193e3091e01ac6008b8d12ba3e62035c45900d6069a092c1a305c603a422c81c5004a230c4e9885f22ae239c4394097847254fc82281b480c70a2402f80630692098462a40638512068c16b805f015a018c05782e1038a03a402d80b103560d24ae2830b05e2491404b848f10be2b444318093004a015c28e82e305c20b5c0d68124812f08e414481a305ae017c0568063015e0b8c17081c501d2016c058853f06920994ae2830b248a14ac22c8617012e061402b8043011610040d6844518a621ca0d6c53f05c6116452d88b8834f116422285db10e506160c283ad0cba285c01283a300f2274c1ba88b910e610042ed4097816208e4461809700ae06141d68025024f197450b409788b2022ca088b8d107a01ae53188b880c70a2402f80ad015e02c402d80e9038a185c0d182e105ae0b8c11c845906920994130830b061a0c2419c891508ca018c0d9806b00ba015c02191c71bbe216c1638a63229901ae130844280c70984132806300ba0db2031c55709aa1d6427c80971cb6026ca08405b80be185c0d182e105c60a2411c806300ca01ac02d829f0162069c0568127035a14c41a481c109f2166462a83ac83830c2c0d182e301d202c422c95b3038a17ac68481c0835b561c1a54127834e0a7c02d8063073503a602f861703460b841718289047205d4058812701d202bc05681a7035a155402d829f2b6a0e6e1cd83490887099419c836d98aa009214fc261069106b60d6805f01d202b4057861707560e949a484f90bc2135ca9f8e4f0d1906b60d182e305c205d4058828900be049c07481a7044a13420d3c541069209840e540e9824e05d4058805f03460b8c221829f01d205d409381ad034e068c17082d7015e35cc04584cb06da10d498240e9851205d409384430162017c30b81a305c20b5c1718239015e52ec6b980e90ffa05d409d84f30852117492b940f09f20d2c97e85eb28224a0c52644f382ea133a221c12702ea02c402f861703460b8417182890886376c02e84f309a2226c27c83570b13135c8ce44f3a96e56d41d884d08887068c17082e300be185c0e281750162110c09384d0888755f4a1a955706950db622181e928aa04240f58f3e853f13442678589150909ae1ca859909f10896abe94348367279c1a541ad851205d409381ab035a2f14ad68a46835b069c09381c503460b5c1718289035a074c52441ad82ea56b41a4830d035a08945cb41ad9fca302460341a783460b840d38a452b5a2eba0d5c3090691069e0d182e105c6069c54c95ad1a55069e09381c503460b840d380af1ae62a5a0d3c1a702ea068c17082d7051206ac68c8c99035a491468e41ad83460b5c170892d125e17fc02f82ab0d86190c9bf8821101e0cb46888523080e345c68a8cff06da4eca0d5c1a70bfe11240d182e105ae0aac1448647035a327c0d98ca10d8606ac9bf881b241a48d452041b382ea49120d6c647046e18742ff8449024e05d4058805f03460b8417182ab050206b417e89430f121e3441288670ce61b0c2ba81b32b661d6c0cd877b018a34ec1358d228367017c0d182e11a8e503c69641ad824e068c17082ab05120a7c0d681b2853f049c0ba8289061a0d22135c4d1099e11cc22e8589281d06ce0ba8c5706160d220d6c64702ea1b0c9bf881b246a50f423084ce834f049c0ba80b1038a068c17082d7055632746998d130502191c0d38d370d8606b421e81b312864e0462880eb027506ce3c3882b287a118426541a78162068c16b82e11a2608dc0e28d330c3a049c15595b30eb6069c0cd8d2f18a20bf44a180c5298506b605881a305ae0b846898647038a34cc2fa82ab10ce206c906894318a202b4ae141ab993223cc62241a7861a11fc31d829f2bb5049e09381a70dda1c0436080b1038a068c16b82e3055606b40d5880b241a48d40d984491c3629946d641b39bde36543249381287a250c07584612bb631e20d6ce17089237aa0d5c127034e1c040d180b105c60a240d581ad089233a452c8dc4835b1c046808a591bc106ae0d182e302ea02c438081ab024e069c37683370d820a240db80e9065a148c0d684491b8a294c6f441ad836e1bb438081a3066e1b040ba80b105c629746f641ab8bf217d46f641278e02) (ReplayFast.packedGroup 6 0x94c0a141d5885212fc3d4845480033ef47e080011f9a463c3d394c900023f342748fc080033f040008f17005e0d4c7e18fc50776075426e84ed0e82077486244ed8eb6391c722867d09d907567e080011e2e00bc1ae91af0f7e0d4c7e188331f8900063ad8fc1074e0e941ca835706aa0e747238e45000207741038fbd068e1d7401885ed1f96171c2c984dd09de0d742f887a7231a45f47e786a9103a075432e400193ce1d6c7238e45000213b63ae834680030e541aa8e471c8a1a3c3a084ed09ba00047e5475b8eb63f123d1c56303d615e23adc75b1f8200c41ae91af0f7e0d4c4198fc28f2319f410387408eb73f04018875b06a63f0c7238e4509ba13a42728fcd1f961e442e38fd11f7a3f1419283bb1f7e19f43a0820703ba431478b47919f8213a47e684dd0eb60e9c1ca8e471c8a164c33e875d1f7e3f441928fbc8eab00aca3540019f820d4c7e183951c8e39143ae87551f9e3f1400093d28ef70e044e4475b8eb63f347e083570022008427489ab09f2185430b80ba8eb71d6c4998fbd0ef607847df477b8eb624cc7de81e313ce3c5a3adcfbd0ef61d6a3c6c61107d51dee0ee8fc125ce3f2c2e089ae8ecb4aec039475d8cea1a0450b475b9f7a3f3c10f821712a11a3e7df8fd10d1e3ef41a383250eb60b3445b475b9fa23efc34786691f8e3ef419283470eb6260ca5d94568eb73efc7e88fbd064a0d1c4b4868f030b50e4747818513651a3e7e88fbf1f7a0d1c19289b68cfb19f43478a168eb300ac995452b83be14aa35fc64d24e51a7626e94928ce300bc34994350b26077496b464f8342168c3fd464985fa48fc09581610f1517e619294f28bd710a4a1f45e980860dec03945e183ee3f4a2efc49713ed0f761ee84810875176e32389428b130ea497b93068aaf12fc9854513808e144c1ba455589fe14ae10b92028897107493a82c90895142651e917c89e74dc426cc7bd0ebe45f226bd26109971cb48c6917c891f19aca7541ef8ac607bc3ae446f83d24b62232c62f088b4b4c3d34443a5263ef2220c421273d10fe256920e88030f2c2e19290875b0a4431c43a385221bfc68f439b861a1e421b6c3b1154e555423d43398c164aea19bc6e105c60d0a178c2e30de60d0a163c3db1a110b0e35b91ed0b310b06103869329610a7e1df8f2a8497073c74c406389ba018a116c45307d5079612e825b04a2097c71781091c71071608981051ce5070604c886c835b270c39240ad815a06b42ba81cf03d2079c71a89e71fd506b605681eb1d59069e27e920281d303a4a7d41858d8626ea056c0ad1cb905062c686c3136d02b6056825d04a22a940e44125842e2a7a057c4e908dd02b672e8059015a073c2ba85cb015e392c0928f53028251d499681ce8283016455180ad039e15d42e58e4b015e08ec11c8211034e0b0437b8d0c824b05040928059154638a40e78059034e068c32f94fb0fee1e8c0c294211c71069e0dd8e22834708ec11c833d05d1061624987c11d21050601b823e824b01640928141157203847144141839e3ae47208563243d04960e7857500b204940a085e90bbe0aac34e82111a19050655c80e103763892092c1cf0aba531c074c4932ad502be72580af015a39740e785750b92073c0748563024903a611d8239030a2e54074814105720afc5c84141847608e465782cd1725049628e86c1047608e40d18125197e32bc5c986eb0dfa1bdc3808ccf1996333466286430bf64c642239444824b068c28e81cf00b21b0405681ad0382071409281a704960bfc0a08cd50dd634120e2c6c10cbe1bdc36e86ef0af6242466c8cd50fda4e0498c94a71555069e0d180ad00b206b40e0851d039e15d4360823b047204940d393191016071464d82e90415071636080ad067a1bac74a81c5041632820e2d34122fa06ce944822c834f1b040568cd5123e06cc681833d0dd6206c3238e951a0a48d49a0923f289608b49868764824b1b0437e86e30df633646688125034e206a0e0c51d0d821e243c6880f104a4c6409281b399aa1bdc0d941258d821bf437d812519a212b4a3441b38d8233545d18d030e0251a42238cf2835b08e4658833d0365068e02c8147015a08ec11c831b034632bc0d682e903673a5412e825b0472085c10e8ca2835b0bcc36086f50dba1bbc6598cbd197209f41988795034f48d4250943c83470c6c28e8059028e073c360827103460bcc19887990f2a1e5c3b8880f241a48d43e79319034e197c36e86ef0af6247c68287ed2702529ca1e41a7839e1b04056825d04b6094412f823b04720ba474a83bf034e2014a34959712462e9473680f11421069e3bb8923174a340c50886fb087e33d20d1c31b0a3a01640a380ad04ba096c128825f047608e464c8b930346333417481ad1d2a20141df81a6835b0c6c11d8059028e14740d18ccd04e2073c2ba86c1098a33140d686e3199e1284a2692371bad06b6262823b04720ba42f4825b0e0e1afc7c183b30421069e11d8905088e11049a741a384e21b0436e86ef199e332c4758dd6830b08ec11c818505620b0a0c2c23b04722e441568b92827709dc0a041258dfa1bbc66b40e9847608e437b8ccd19760adc5d240af815a17a412d86b90b9615d40e78eaf1d0a3acc056825d04b6085c8be821d192e32b48cc858d0eca32ac363822c815b02b42ba80ae815b))) (q (q (ReplayFast.packedGroup 6 0x354c51ec05d0ed9274e36b8417168e2d2c2d58ce30d9e111c2e59481205124de320862d009a0b9416c82ab061a1bac491878301fe058436bc41715f1058620b8b2316662d2c29185fb0d9e111ca22863081ff194c32a861d009a0b9416c82ab061a1bac4918d79198a263c5a18da3046a067c3bb840f0eda366402e8d530b62544c2e584850b1e0eba026c30d0dd6248c0ee831b068e0d0c8f791b5028e05dc0b8816b04aa09bc74781610c82192c49b862101fe01343c186d71af22f9c6628b431b4608d40cf82cd0eee3f4c3b6805d1fd62a2411846d78c421b5c5ea8bf115f22e4c11a85fb0d9e067c291863110160174a668bc08daf105c5238b32809b18846be8b49199636846398bef1b6208d40cf80c10c02111c16687771fa61db43ba871900ba1c5c39f88250462036408f86730ece013494740ff82c2192c3298655061a1bac49191b523ba0d1c0b8816b1d1e0d0c137817723de1b5c07f95130b5e28f41d7845b0946281207fc6550c9619040a384610d6603fc2e585750b16163c22d89d314932e8c618818b17c1274e52489d3190a017c5b48a4d81821922524c2bf056e362a4e9cff71fd6296425980ed1912319c64a8603118e4cfc33946d7926e0c3437591b5124647741a1825502c21954329864b0bce0d1c0b8816b04ae05dc4e995130dae118474780ff149212141118a4d149e296c7fb8a5d162e1b3c58f4a5d81da3ea252dc2bf056e2cf252ccff71fd612cc82f4a4f95fe102c5804a4d949a105c5274a5381825002527c40f18292936526881f082e103c63e4a4d833e068420b8ca6949312341d783532505274e32986550b5e28f41d78947804200440594937861a1bac8ee834304aa05842f286550ca628441a3817102ee47bc49b85af147a29241d74937861a1bac49191ef236a0d1c0bb817102d60d0c8ee8e8f04aa05842f286550ca6284449b864b2a261184111894713a629347fb92f91fd5251e6328947196929364e98ff7149a2d9c3678b76949b105c49ccc8319de358c49c8c24949328944ff8417113d28462d58ce30a2e0d4c1e3895d875e1b5e2c785ca82c30c343758923236a0d1c0b8816b1d1e0d0c1378177028e47bc18d863b24b21ae4230938b0b5628f40b0893712ba13742c591d31f061b5c5088dff1b1230dc6468e15088e274c30080ed1cc128465088a49057e0ae45ef4a499fee3fcc33286cf20be320c0768c24942330e46478d6d12722dda4e9c2b7057230e236bccef196a33f450889d282c30c343758923236a47741a3817102d63a3c92c86b9147a18ec1a1826f02ee47bc0b086d70b16474c8ec8d911aea270c5a18af9148f29245a549c3882e363a3c1cc7318da105c58946d78dae1e0c62f818b18dd1e0e0cf86210b3e1e0c6d28d7d1692356c40482350182270a3c1c7831af2105c5994783833e18842cf82350f06030420b8d9d1aa620244e1c30125551e0e0cf86210b3e2d14598888f10120c0447087e509021e0c0628b408daf2c8c66284171995186e018939482c30c343758923236a47741a3817102d63a3c92c86b9147a167c31d938b08c20d0c137825702ee051c8f786270d4202b418d89c30dae082c2c6858b0c36285c470848102c1186e31d8e8f0d7228f42c6858b028e270c230861b0b3e05840358a4e82c3067c52082fd046e18845238a4d0182093c0b0812b01da305c2068c22949f4b948824a4d96e62c0c5b28b7114931b3c1668ff6948f2ce417e82370c4203041278161025603b4521cbd9081a2f6a520c19f0c4220243f29401018203140c58b34947b02242c7820e8daf0bf411b862103ba28f436b8a41174632a459581a1018245bc4634a418a3e290457984171735290615b80ed1fee3f4c83082330b821d9c4da8ff31fd620d43e083d707a21b3cab14a3d97222c8465c8a3d19451b5e0ee8a111fee3f4c119876914821f145d18cf30dae03b422389149483274c5cd8b25194e28f60d0881e94230adc15c8ba523a62e724e9c1dd1fee3f4c36782330ece20d42bf8ff30b1a162c67c49c39386313c62684171619270e4c389c313a632146448b890b16474c15b8c95088e28443bb49d38bf6274c5c18c81056e162c8e98ff71fe6321c121866514231dd439f811f00fa083a4e9c9d3170a474c5c58b5b2ba5274e15b8ff70d9e105c58c91d3163d270e6338c6118c62dec8e98a6118d1261e0c58b1118ce105c630495d8d7216ac31d938b08c2496449b895d191a2c6c20b8c8292bb25746778cfd082e2c9a4aec94712ba382c5b68d67127230ba4aec2fd046e25746b58c3716ea067415b80ed118e0304737916e92bb25745b38b05056e3fdc25c8fea92bb257420b8c2492bb207c0ce84171ac5251e6a78d8917be2cec49cc19d103d24de5a38da9082e367a491c28505c20d0a48fc47707c1245630082cd1cc1242629f837c920b16d40d885ba91e700b49e443e78ad217042da42d387ce0fa416948eb99ee4472473c0310ac607ac83948c38ac64882459c02f249a4fb22bec4e10af90896349822491371624abe4225a86a16241124873a7e250aa42fc3bd28c9216e7008e030da236da41ec4c5287d1fde92985c70fed20761de84a7103920860fe90c4903b22cc9f64805867a462a3fbd3c526a1018e1f180628eb706f494243718c5618a41b8468f8f7a07749f844ed84ae) (ReplayFast.packedGroup 6 0x16c42d5859f0a3a04b420b8c3717a22e2431081a114a61f9420987fb181e1854618412d8b8202243058459025a0edc470401b8b5216c42d5859f16f62bdc5df88af17be068447086210b1e48ec28e801b14a6105c3f28be10ff614f45ee401b850609fc5f091a31721004e18686eb1246013415582e500d6057400c808902ee006c1f08641041a16ac37585750b16163c2e088e1075a22bc46a88cb11a248e4009851f1a85006e18686eb124603fc035815d003202242d785ab02ee189c05686b3091a09bc1ed85f1041a162c2c78e1f00362382044c07901122382137c30d0dd6248c0d880b6825b21fc20988bc8033011c18686eb12460134035815d0362544c35c85e70bb2194c00c887f0b96163ca4083af090a2bfc1f5840515f9006618686eb0d72194c2ec9513008e248c026806b02ba0cec0d8812d0017006400580b2825b172c2c783af090a105c206884f183904a606082fb0e8604b2023c30d0dd6248c02682ab05ca036407f806b02ee051c0d8804716022e0c6158bdb23ae2f2c13a82fd018208dc1b6876d0e8617446128ce300bf11840964047809a01ac19d817701fe036411b830d0dd606c417282d90556248c31380ad016e04a458b8c61190e475c13a836d0c8e316c3b6876f05f6483491f8d1f00be103c63e826f017e09b463b80b707b64a0c02389d329d24f045ac81b484df18743888c77033a274c6264129861a1bac0d88923009a01ac0bb814701b20b9415582fd01da09bc5b58d87018211cc3a3812888e709d43b88243118e17ec6fe8be31c0d09be06c80ed061a1bac0d88923009a02dc03581770556176c3c4877108e62cdc3bb827704de2da2239c77101b2191c17e830d0dd6248c02682ab00d60cec0bb8147046e0304324846107c2338ca8985d90b620db46c18d4d03422eb44278d8486db09d43bb426f8c1639644298b6503162c920aec30d0dd606c44a3414d81da2932043d16f0eed01ae18686eb03620134491809b00f2081c04380890b9601ac0ae8473073501ae375804d0136081c186892301b203fc04380890b9e172c2d885ab0b3e01e41a48291051a09bc12b81b106da14fc03585d3073610d423085e50e2e29240a686d719111c5e20b840b149e053458a45e58bca1c5c4468a4119da2c942078cf2911b37ec5b2840f1be11c5e640898718990536076814d1f491b5e4c38c4e8bcb37fc49c8b668ba70c3437581b102bb238401080b280d716a403588e1225205721b6c6eb0b9601e41868349051a06c41b6806b11c2005c039809c86db1bac1868349052206c45a84161915622c40c588c881ff03fc0b5830d0dd60d2491782570362013449181610c76120c2f2894711c105862d785a90d661b5c09f40ff861a1bac0d889230d72251c07f40d982c203640b5830d0dd60d2412b81b1009a0b641b685d302851b5e94a85e58112163c10645d3861a1bac06c81610362013416c847f0d6603fc4c78417111d0db631d847f090e0db45a1840b16810db620784171b31058618686eb01b205ac1a482910362013416c8b4902c218ec23f84871b4210346cd4161809a0c3437580d902d60d2414882d91332095c07f86b3028503fe329865502d60c343758349245e544c244895c81b3013417282d905560c34375892301fe05841b68d7d18e62fbc6d8823504ea052406087770eda1dd438b80d90096475c6ad85d11b5216ac2e582070131174631086d686db058418686eb009a0b644918291248a05dc1b685d10be61764305860924b21ae42cf85d30bca35e42098d768bcb0a449228177009a0b6415585e5111a247c3b687df0ff606846a984131aa1247e13a8242911b1bac28e8e108bcb09d411a86211aaa090c0d08a3c8ba7182c636841318d51746375847b8522213a1b6c2910dd60c3442785d90c161ae42d58d9f0826364a0b0c6eb009a0b6418681b101fe2d2431f8b3e81ff0c3437581b1009a0b9416c82ab124603fc92c86b90b3e16ac1b681770ba22ccc57c8b4b16622d1c5a182770d9e068459f89d316460584291847a8ba30aac14185d313a6270a1b6c30d0dd606c407f86b90b56496431d804d05ca0b641558923069209bc14685d10ba6247c5ae836d081e262a2e9c61d0bca32bc62f8bd51afe352c6bd8d79018217d40ce83010a46058436785d30f074ca431845e58bf608d430e82430eda17946638c47194a1b5e0d0805c8bcb17ec121876d046a18742f28c711aae067402e45e58bf6090c3b682350c3a18b43c1819f00ba105c6a945d18b56167c599888f15f22d2c4468b31168e2c8c0ce852306da2d0c0b086cf08f7174498c88130a010db62d4847b0112026a0d8c17122ed03fe02682d9061a1bac49180ff04ee0a0c59940ff809a0b6418686eb01fe05dc5ae81b1111e1344267836d0d66172a0d8c40f09a2133c23b86b313160db42e540ff8ca6195432085e5009a0b9416c82ab061a1bac491898d03620d2412a828d142203fc0b0893717d5058620b8161168d03fe18686eb009a0b644c686530bca19540d8834904aa28441468c6d01fe367a0d8c04d05b20b944c6830d0dd6248c0d886d71b1e274e03493d08daf0aac36b8641082e2ccc5a585fb28c526364c68417111906c632986550bca187402682e505b20aac18686eb124624dc4e98d9f1af231b45a18a11046a17ec0cd81b10486)) (q (ReplayFast.packedGroup 6 0x1d9451347839292250429188fe8eeb061c4b5476f92161b444904765944a1b444d647479342272c36889cc8e8b247439dc18b12ed1cc638b85430ec91c5e5168a2b0da226ba388ca03145a1b3c51546d7945e1b2c5154697945e1b1c51645af8a862722246c48d0b5d194e4e58649881626fa31dc893082e272a2fdc35506a621d420b840b106e4f8c430427f874a09fa2f3c52310e9123624690208b03260c45b83ad056e23ec4b4448d891a3f9215ac58112660ad44b44581855e0ab4495448d891a3f442c090068bcb18a413282690c4e491a2e9c395002202322c0c58126f240ea2e8d4f1101116062e8848d072a00444f38ff7068e0c8c2c083bb07a21ef43af85d3012622dc0ee858d022a26dc15f94dd28da45342e091508ba716041dd85d1074a0e5400880930b1a11741f1861a8b0312342e889e700b20e941ca801d073a0d4c75485d30b02117422d83e3092e00c4a4a45d386a612341a38ff7064644b408a88b68ba3123400089c9091a1744438809d00ce22841ca80110042024c467814902aa23c44d782d9072256ba2e8c48d1fee0d1c19189ae891b12342d78353200e40547f29021012a27ac76e45af9e5a0d4c80a8fe5200e00bc9629020891b12347f245a98a7e2162246c395235212322c7c3ef13e11236796848d0b070d4c1bf8858891b123475d80e110b24464008801700da20dc2a7887503ea10546f9448d9d76216424688750a9221c2246cebb091a160c1aa835327c621840fa84071be5160e0088017284621c2246cebb10b2004400b8353221a0eec070806d106e153c43a802d03ea105c46c448586a60df2240c9bf10c6224a239c9d513be11c61aa8353082e102c44a93e313a10ff630784f085470a8c1b743e180220d5401080e128150eb645b8983057e26da1cdc5c106f90e4612b922a85f7010cabb407b80f610bc8f4427f804203f207ac4a501e909d605b9539016509be08a927082bb0ff48f29282825b1bcc1d6412b84c214648f9412986ae4c5208cc64b0c0e1b6c34b40ff851a4912077c6c30c864dfa06cc9630da22582065d3430721022606580c90929021e06082f70ef101ae2098df2809b4b34238404b90ce0424198404785ce23ea022c5f70c61003601a800c8037182472c4013a0b2020a005c30d0dd606c407f806b02ee002c1cd84810036004c02686eb00160e6c240830d0caa1ae42d5801b02ba06c4491925908c201ac0bb814701b208dc17282ab05fa01145858af715ea2c1457f804b034203140434045808a290c1b6876d025209bc5e540459856103460f401b861a1bac0d88923009a02dc005839b08c20b94035833b02ee051c07f80d90556006c02282fd01da030409587450e7a046403e8046808b1bac1cd8481008a321c2068c7e808b0c34375839b0caa1ae42d5925908c2248c022812d07c2347c63340458c8e0e6c240823704ea09fc1b682fb0eda01146418c7d0c4206840618778808b0db438c88250eea1cfc3008447023e19cc03e939080370c3437581b11246013405b800b0caa1ae42d5925907361184240806b02ee051c07f80d9046e0b9415581dd003601140448b1711062c3c58f8b1b088e0bec310828301de11cc3bb876d0eea00ec39f811f004e4d4c930447384ee09cc58e922d16190a0e3c29450838f1cfc3c540898dd6002c1cd8461090201ac0a380d9061a06c402682e505560bf4076804700fa046439d920d0e86176c09580c516c501160568627061a0134035833b00160e7c375839b0902195435c85ab008a10d420d80d9038e03b40238207012a3b9477080891dc5071e186804d00d6002c375839b01fe0b941cb8f8302ee06c458b8b1f088e011c04a8ed2808f0c3437581b101fe002c1cd84810caa1ae42d580ad0c4e0134035833b24b205dc49193c1013202cc82280a3003e09b40da89d3038e011a00dcb351622031400d412d98c2361c07680c1025909fe62d840d18b1012e18686eb0362248c57b8277009609dc1398b090a962bca137c40d17910576310862318310116022837881130eec1a893212855012e7088b08808f38445a8401397062e042068af080171bac026830d12460574009800b0131004e10380890b95002e18686eb12460134035815d0362004ca0185cf0b1e002c470401380d60254186804d0676004c02386eb12460b9406c80ff02ba05dc0d8827f0506123442782ab028e09bc025847301da121422387850bb512165bc8e0f04ea180c242448d8b160832242c4850e622de2242c0ed088e3982239c2ab04de325458e8647088e180413a82430e3220949c8867284df147413b85fb082e09bc58f84470d9e219ca21863084df11cc4a1864104dd11ce2fd827728a50a0e18686eb04fe0a0a1f0c41716210a0e19d82e5061a1bac491884f041a160c2c785c108b6544c35c81d1100212141d78979082e222a13fc5d904df1ae42e0820c80372c4400d8b3c825b191c324401b8c8e006607686488027011c18686eb1246013415582e501b203fc035815d02ee08dc0d880190b5616c42d485af0112004c2ee85f30bb218ec246801b04de21fc5858af5160a238417d8621034202642c7923b0a3a04b44d88b09250609dc36780bf0f0509be2f9827504de16a42d885ab046e48ec2ba858f11c2235445688a91196191c2e8881b0ce612bc337426f84ea) (q (ReplayFast.packedGroup 6 0x12341d3839506ae00741ce83251d061fcc36bc3550f1a18e600880210175180e20389e88bcf25c48294531a18606ec77942279d020c9474440478a62011c0c7c6070c4a0e9c1ca835700220d5400e839d004245ec96491f104a21fcca764047831e14c411385e7011e15d424683a7072a0d5c1aa83530c721b5c8d985b3062e165c2a9937505be011c30186d5140611dc4f88407045a2772301ca19144a26644bd84d304e20ab430187188daf12342f3818f0c721b5c44289210a9a272a442c6cb124e15344e746d7874e0e542cb823f145518e60c78531091a161c36b85310bce15d41aa86270c96092c8fe418f831e179c48589af0a9a2682116c611045914c60c785e7091a18e42984545946e1b1c5194531831e179c246876f123a152448642278bce089c480891d0b8216020a0c9b3137605044d7423f8da21b2c51d858d145d089e0c785e7091a08fc11389510a62151443f4531891a14c44b286270cfa02b44af45318d96257c2a58960844f08fc0c785e7091a0e9c1ce8531110a089c312854b0cfa16ec74082171d49089e1ab8353044e26bc4dd80ad0b82212433e89ad0b463a9a442c5750c4e208e125867c844f208c3658a2b015a163433e82271291208e51780ad0b1a19f44a68227844e3a0a298c5e70a6216023ebc48d11aa1b443639377146d1ae624689b713661b0c36789bb26ee269a11fc18f0bce123411f86398a8a1c5c2a687468a8b0e9c1ca854b0a8a164a2c0d005042e3f5211fc48d0bce063c11f839506ae0d4c2c08e8f0fae1a3493d8fe7039226bc4a889bb0b82212480285a31359160624685e7031e08fc1ca8011012623ec2c68fe714e2160215ac1df218508fe104888f0c7208fc499894911f61b2c4a68e8f125e0ad47f346738392430c195909483930c94193908883670264446418f8bce12341d383a5072a0d540c7828d039206cc1a1826504b60c34183865d23fa164c2a6854b111506ce0d98fd48a630e9c1ca839d0b8216e429885928367395c2f3818f039208fc16c81dd051a0c6c1d383a5072a0d54339834904b60c3432e91fd0b2617040d94673874e0e541ce83350ce617042c9853123f616e2339c23f03ba0c6c0d9d00522fa085c0d9423f874e0e542cc85410e8107260c7828d0bce00440e4834305ca566c11f80ad0b8219f47418ea713ae38ca11fc693002219cc11f867c8ce73a0c0ef89448c730e9c1ca854b0a8a165a0e4c25b04ca19f41468261061a0d1c18486390ce60e540e4927b041119ce33989448c730d5c1a985c10b1a212435c8941129a18e449446b9851a19ce1ca801103924a94447418f8ce624742c6858711fe245ca2f818f120519ce2f3848d124a24742e0867312421b0c367892712260c3435c86bd26ee190432b846108ee23744838911018a208c147840f1109208e18692450686051c1558019115519ce2f3891d124a023c2ba83a7072a14cc29e82911232166c48b84d30bfa13ac3ed88230ce623241a1467385220aac16c88ab120e191c33984491a3e243a470c4071345235636886d314091f762d885cc8e3313ac3ee87190485232648c8309061a240449387e90c73168c80245e7a002023e1ab83530a3a179c31c88c911aa16342c3891f11c2023c29289c723ce243248fc35706a6289450c894923ce0624490408f8c7223542c680ad0bce14741ab835311c2149448f86270cfa023c49bc5ab0a29023e1ca8011123225040e6888f00d2023a48fc0ad091a24dc365891f12ba24644bc87e90b9925e6146952692bb0d5c1a986290a3219f449cc255235924de1ab83531452479c493491f86ae0d4c4d691e7121523862c380ad091a0d5c1a98a0f0c52145428c85ab0cfa09541308a2106861b2c4d548d586a614741ab85e70c72232446a88e10a2a16ac246837d111523861a98a250a4a283c48489c691ab232431c85e70a3a123446a8a250eca289c48c86c30d9e0a3451489ff248a05dc43548d586ae0d4c28a835706a6479c2d58921124a1b0c49348c98a3a0d5c1a988c90a32095491948d1858a232e50e818b1249232628e88030c72179c4ba88c90b1a470c4a081871231232628e85e7091a289c4648a290d8e38444d648c98bce289c31c851d074e0e5446489ad0036166c005886a919312341aa83530da627fc8d089e1113e276c20489ef118f11dc1fd412b874e0d5c1ce835302551e160ba80b28c7314742f3835706a6288c28c82550c72231a31bc7851455179e2f3851d074e0e5431b85e7118f28ac317848c915f189c3258a169107252428f893e8bcf147444181cd0bce22bc40d806910d2147c43a48bd874e0e7407f828d035616fa457d1a31107179c28e8353110614841be89c4910714741a9837d1219179e28e8883109e179c441851d109e0d5c008802106a613dc30b8615115e22b41c08067017122be246862f124122b629189ca91530d4c0348380911f2f5c7b281f31ea9223643c88750da22152441c51d039a220c14a858709fa12344468ebb00d2272c4e686d10d9e26844e0817701fd223628e83a7073a482c2df488b9396273436189ce910714742e644ff86a63a5c27f8ea690ff03644a8486786a6435c27f90ca8edf1dbc49245e78bce210a427c357104b182427b481b938a147c4e548019456288c3c2c523123918e61d3839523ee18e430485928ecb) (ReplayFast.packedGroup 6 0x173c08180950ef5040e04781030036083a081c01b0b9e023c00d83950022251404980bfa1f23d5486a82052185023e05f808f2002040c11f82e3069206ac09583f18b02257a171c35706a609541468519100108fe00d85ce8207200c14891f705da0c1c1a440bf8036008417282e10022173c51680b3091a46840d88a2b061a1b0c517408f82e205dc00d808e80af015c801408f8022123401080b305c6200c2e78710808f0a14059401b811e400408185c1043e011c00d81030b8202fc246858112c6258436186cf12ca255c186951308ee25541f8823f06910fc6147840f11110f0e79c8348863f0c7c1e18a0d0d8628221e1c6c90d9e28ea18fca33146e1b1450242b5888e22e20a6c8ed118a263c0a68898847f087c2c0896312c2212c367817712ad07262c08952808f040c05f80470b1a161c11f4141a9ea1f0200dc103015a02fc0238625003605042c6867d287207220a0c1030c4a02b400880210282285c305860d017509a625189c0843b152442c4141820602fc00d83a7072a166c2e083a5043a0b6432e800b043e16044254103817e0e9c1ca81030b2613bc23d8140843b0a441d383a523de342c1a14141874e0e54081859309de02fc7ea8355028209a415a821d23f90ad62468711056a0d1c8df8175128d09a62ba824a843b0e9c1ce826504d23794753821d042e257a15ac3a7072a166416c82e1091a1c441d280110042197418687850691063e450841513b9050605f828f050a251a081c103017e517c02395891289040e05f945b017e0b9449c8047036e16441ab839d06a6154c081851726620c24491897703162852081c047036e16449aa80bf05ca0e9c1ca8357002200741ce8021061a192c491834304a20a3c3f9929d017102fe05f89af008e02fc08189b30502187424682b502820f0c04785750b1a162c2e089b713561ae436785f511c6269c0c7818524b2513c4d6865708ee067c2698983134a13ac11b831e831f16044a84103878602fc08185491341040e31281030aea208c05f83c3091a0e9c1ca818f0b250f0e08182b5017e011c047848d1d463a8433e83c312d2062c4d5858b104a1c5a1e1c0bf011e3a840818ea30cfa26dc15a80471faa06ec77f82071ef206dc24683a50022005c010835310060b744d98983116e0404367906b134e03b408288e3214a05b4a5542b59faa02fc0ef893282073f5405f81031266078415a431f85fa1f6c062877c830b0d5c1a985ad0a35040e05f89af017e011c0c2810312d106162c5818b1355040e05f858d136e162c4d585fd008e023c2468353287206144d9814113061b3c11b8647134e040c18c847f0d72025c671859f0b8226944d682d5220e0fc4890410393060e9401088e302060eb445b82af81da417211fd45f039323bc0c3818912e5063e4d083f30a861c5a05fc08f091a0c6c0c780bf21a607241f9831e839302fc24681c9031e1d040ee83a7072a164c04790d30b82435c86682af2186011c0db83a5004223441e185af287216cc5198a09047e4ddc747899d02060a6c82945b3891a1b4415985451d1e26622d7c48d12fa1b1c159897f1d1e259a1e1c6d30e3250e44be42af86a6432c1e18e831d021e447aa94b90966129c867948121a1072605f8e8306a6432c740808f21a6063c24683a7072a072484490c3055e1d042c9879103ba17047aa90d7219a00b41e184bd11b10abe24680bf011e434c0c7831b055e0fce29f853d0e8d0abe04780bf21a6063c18d831f091902fe0c7831b008e06dc246835700220d5400b8229064a0cac11582af017e425444285af07e613bc8e081bb1dce1cc42c582ea87e739ec1d383950b261e442e08f4707e6429a2d7c32b1cf60c9484a8697111a17042a290a70a7a1e447a383f38d22508205fc2af008e08ac0c7848d017e1a5c44685450a920fca298c53114761b3450445318da61b1c50643f3939a1b1c4e740bf855e063c18d848d074e0e5405f8593063f16bc38b40bf855e011c246818f0b8216cc29e80bf0da628740c592c912f902fe0c782af008e17042d98549091a0c94114831b017e21e4504816d0a6102fe1578047031e17042d9853d0a66123418f822904f2023c2ba835506a61f744ab89ff13fa4964310819f0bfa134c320865709d6263c3ec82370fbe1de438d8503017e0fcc94189e88fbb063c15780470b8216cc2a4848d064a08a418d93770a634b24298821f109514c60db83a50022005c010817301fa01cc298915d05d116ce246832b064a08a418d835706a621fc2d99259289e1d94320865708c2067c38c87dd11aa1b443eb8477133223d44f980c50032234a3eeca3310f22674504816d02e6235c47c881f11491c6636986d514650abe24680470452063c18d82af0e3221fc3ee87169157235451986d5141120961d3839506ae20942c94719a342200c4f0836b8022008405c42af891a011c115818f002200844468545100627848d080b8844f062c50e418f811e12340c78ea31d42434c33e832521ed063e023848d031e089c11c861306d61c6450b864b0ca222ac11590c3055e2664365899e915722344a4858d14552236365823f12991c6674183251d150dae11c831b036e0e74173867d0c52099413486271d060f9c115821d06d5089e38c8226910b3a0c1958e7c8e3315d41258e570cf9089e24682271fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfaa02fc48d036622ac049828905921b441a9816911ea052c12782f7016251c44bd824713e609c43bb8999018a1db435d874300bd093e0a582c90022008405d89df07e211244cc82f301da0a0a0d9c011004206cc19c81d3a59202ea0d9c01100424ae208fc7650366188424688ab01260a2418d871707c60b24368801b06ae0d5421e83e92382266411b82f3048e02c4451827b02aa0a0c07688f50fae49f42d889f310fe030c0d0824f0e7e047c0e98df2848f0b24008802112f602cc13887770eda48342ed88f502d30c640b48a1a83671884246809311560c6c38b86d106aa0fac0e886191ba649644bd89f310fe08d4138877705ea06843b68779018a23d408cc3191351015e20489be8037015c00d80110042036605d83390165023e51686d31405015e964801b811e006c24680d900ae173c38b40d9811e123402b80d9136626dc36186cf1376269c144915d0232023c06c848d00ae26dc4d986cf134e1b0c4dd828900361c5c80186650cc2199c1a989830366238c35c80970b5626944d682af048e0baa157c34d06a641748798feb01e20d8c8dd42478232023c02b80d9136e12344d986c31376006c80186670cc2199436789a7051206cc471847f00360e5400884cf02da023410641b393060e941ca80ed12864174834878b05d2117439f811b029202c444840d9891a015c08c8395002222ac0498289036602348ae80d911560abc0b6867281b3123402b8093023222ac14481b3072a00448ae808f0e2e023400d85cb0b6216ac3b2859f00fa147415582470c821acc06c816d099d036606c81a120063f5419582290a361fec3f0873d0f0e047c332899d128623e2123c08f05d2123438b8627015a091c50b41b3891a015c4558093051245742a28057011e0ba40d94545891a015c45580930512023c00d83f10366083417541b38232123402b88ab01260a2404787170022005c157867302d205b4a1181b2855f15143688999055e23d22a2c99d055e23e21f8c35706aa1f2412391c085130e940108101040a03f2049c5450da21b2c51d40578b2218e400d808f091a0e5400882890d360b9c34a809300ae1b2c49942898472184c4578021072a004414489bb0d92269c22980b524ce0b9c1f889328daf0eeca9692968a6705cc42a42898472184c457802100221b2c2998453016a0a248df86958472184c457839500220b9c0498057129918e6047848d002200841a980bb01661844a3886d708a618e436a853314061a46313864b015a285a31cc9a50816269a2d9c6110b5f0d541f545ada5a21aea157c2b1055d1646047848d002200844d985910b5e114c05d848d011e26cc2c884530036004401080b50512184c8df8395002216b22d7c3550f1a006c34d8395002218e42d6c2e7012616b22c8c011004214cc50286270c9616440568a170c2248122d6c0571291164636a8a2a8a6714cc50686cb140914ce36a86cd146d146e38b876f0a3628743688a188a3715041a54519938a13be1a9854906f90b8e50a89770316247414989c884d30d541a988c682c3185c27c41198232234c0b092c9116105860088021048202cc08c88d323424aec30488cf0a96058208cc119011e22dc00d848d0da21b5436588d7118a236c9c18611117e105444084d1118a05cc41d4119811e22dc24683a506ae0d5401081030232234c36a86cb118a236c467862722c6192c05680fd0cfe285c3e48613116a22c41568fe68233023c45b8103003612341ab83550c4a09a446286cd119e236c056867f023109a604788b7020651cc4408453117e0e941ca835506a655b412b928308122302081c48d074a0e54008802111ae117436888d3017f0ce495c408f85c6023c1348395002205dc046801b017e040a275c40913e105c65158a2f0d8628b2047c08f10e209a4171808f003612341d28011004205ac0b8920101664b8411c82a11406233c4ca88f101da41b4738905d142e199c516864b259228bc3648a2a84d30b8c047826905c20b94269c48d0022008405980bb02ea0ce438844a3872a00441f8c09300ad0b8e047801100420d1c13482e107860e9c1ce8309061a16ec1f84269811e006c1ca80110126201c4a2408f872a0044171808f0125072649d8913030e25ba047c26905c6174c1c883470392023c00d848d074a0d541ce835305ca002c18f85cb09460d24185952f099d128e172800b074e0e7412a8253043616fc29a888a87e703b40a48fa485c709a400d81c9068e12341f982e105ca026c17143f380ae026c42341c984d20a440d5808f0a6615240d487e9039109a626985d3011e0fcc2a484a30a660a4400d83a7074a0e541ce816b02ee002c24885cb0b7e548c172845b04d1134e251801b0419128e04783f30a92006c23d805712690fce00d80ad07e611ec251805709a605dc42344d3866a0cec00d848d06ae00441aa8021129224ec36486cf129a252c313864b066e19fc34a86110175128e1f9847b003602fc4a4884702e205dc4438417127511ee1ca801101250fce00d820b028e006c801848d05c20b6417283f302ee05bc43a883b10f22144426883f0cca09dc076891487e70b9418f800b0ba60832047c01b0b9e023a171c011004221d443c86c310fa08fe059828f2489081623f86ba82570d5c1a989368207083c423408f90e2006c1a9808f068e) (ReplayFast.packedGroup 6 0x30c45b405d804a017c4dd848d06ae0d5496489b30d9e269c45b805d2382021c4d2808908fe238c0498149112202c4470408980be00944dd8019259226cc24686cf134e0a24044813d11c502261aa8357004a017c4dd805d2382006496489b3091a1b3c4d388b7074a0e54090809302922244058845d0999021e1aa8357004a017c4dd805d23824b244d9848d0d9e269c45b835308ee025c8ab88e301260524448405d80be006496489b3091a1b3c4d383a5072a1864ada401980be006402e8089134e26bc0438297134215249194087935e224404384131345021e04389a08113017402f8019017e00944dd8269134a14cc4d184091121017600c805d017e008400881750169017600c8025074a0d541ce835300ba098c12d830d06160c1c0938335141a267c47e84910c1a100c4bf89f905724e6202ec01905220d0c008802100ba022449180d88113009400c82710e82022496482ec811311ec0108807129a16b4044405d80ba11ec4a283a7072a1664403405d9246134a00cc48d00ba1b3c012805f003226ec4d380c10d7611dc4d2840f0a662242060c48d00ba1b3c02f8019134e03040b688548183006402e81470127017c47189830c8e22dc1d6894301da1e243c587710e7e046c22489a301262244058896904ee1dda049c2fd046e009402f89bb091a1c5c08f8bac8033123402e86cf028e00941d280230022005c010809300320c7c388836f061a002c0b581b1127623b407e8899059e02244c782370c8e0bf42ed814d0f1211845d6951319c616c44ff81a112ad006624686cf0126051c1d2802102de05dc0ba80fd107e21f441b80190112214200cc0c1061a21c411b8647057e0bf44a180190f1211845d6951319c616c443581a11095024e462817710750176012805f136628dc186805d1246252423d887511a60e941ca8177140a116c15a405d92f6017416688d280bb017c4d9897b033a0174049836d1145024e502805f1366009451b8147074a00840b388f501fa234c2238089053a2662044c30d23bd017602f89b3004a28dc18683a500421db4906805d1146059c47a80fd11a6176c8ef899880bb03544a3402580be12343508093063e05c404486c31366009402e819d82ee21d202ec05d060e004401083c280bb1234361897b0c86187c1d2835700420d4c4cc82ff11a6040402e8921051a212445e81ab069228944b0830b0b4623d40768fb880bb0e4415c860104e608144b0819d00ba0d2418588f50187514c4a1405d846a094c14788a30eee1db402e80c30ef1081613982b9046a0c240c281ab144a0a3c0cf88a30eee1db490687791286030e06188f513e611e409f40258126017c24680890d8626cc350831f050a089c130848d0d862664469834907220c2c01288f5114603040a4820484c30a1418382d70689089e24686c3074a00840a3816f02ea23d407e88a311a603041028999060e0b5c5af42058c860d541a982bf0032118423583fb13e5022624680930d420c7c02f89b71466081411389e30112093e20a88a481130e941ce8175004a022426742278d4212340498171015a017c4db82050c32049c18f8285044e0d22093c3a7074a09941838126844f05dc43c4205812612343508171040a089c2a6888a844f123404986a1044d0816049848d0d420814113c48511150816492897d044e024c24686a102e214fc445416984c209540bb834881274b24246809302d2023c72182e282d328b43628a02812709c428c808f0c7e024a081c0bf1379024e0478e110a962434964818b12d5023e02f89af09de268202fc48d00be1a8436380930d2e13bc4e6405f80be28ec246808f11560c6c5198103143a1d1c13489f50e2e0d4c207840706fa22944f1854d01621dbc08cc18b12f9040e246831b011e1d1c047848d06361c5c1a98908811f017c04789cd0a861212047c05f011e28b205fc011004202fa047c05f011e15244e6408f80be200c4e68293119625f2043c54913c1017e24686d300be05a404381030a62023c92c85d910a60a0a081c08700be05a40818119040a13bc0c289cf04d249642ec86410cae4aec429890d137a271444989bf130a271c13c819f0bfe030c31183d9046e0bcc7a242058232093c50a4119891a182495d82710d2e2774450826909d5021e02f8169091a021c14a8103055e046434b84ef139d04661d3839d06a609a410293770232190417582d5239209c42dc42eb873a121427785390b6d0b562cf89c9121a26f44e289bf130a16ac2ff83d9046e0b544e342af8526273c08c85d910a6272214ac48d0da60aba141c2950505021e02f8169091a1b4c04382af811e468c1578283850609c44fe42af891a023c14ac54913810a0e4898803048f062c4b7408780be091c043410386aa182c08183ea84e314f4427408782d212341ab83550d2e257c478826905ea27c4311824f142a0a54304891d2576470413c819d045222844ca814f046e0acc0438732849f2724149891d25921cea123c05f02d213bc45d41b386ae0d4c4e38849121905a624686d111a5047e08f85ab0b621d940d0887e823f066c246835706a6145c3b281a1033e21fc3b783170e95017e24686d10636004401082c903661c5c45580930512017c05988a325c202d41f8815513320bcc0b488f5063211fc671811e82d30d540768283087a)) (q (ReplayFast.packedGroup 6 0x216200cc22d00310236438835306fa004400b837f2846218c04641878b0e14fc278417b8472184c2f8413f819e16cc0d5401d8536415200cc871003a123400c86ef030d023643a95a110b901c61ab858709f1007600e808d10aa01c4432408d8032181c0468864825b05a423988630822180a093c6110c0e05a205fc5f70a3e18c2046c01d10aa006436688710d2221f2038c6d510e9007605f801910ba04fc00e80b1050a04b441b8071024e0d0c43a86f9081e033c430407180320074142812d10fa04fc05f885d016201c441d8395002202341d28355073a0d4c131830b062254bc0bd883f0806114c1138860803b04fc00c80bf10ba184441d8395002202341d383570046007400b839d004221342d7845306de09cc0e8826504b60c1c3f98851041e0adc832884683a304fc00c80bf10ba1844246834304a20a4445788750d9221f209fc019017e217430883950022023417288470b5e1a4c4034071803202fc42e861110760e54008808d06ae0d5403882e5108e04fc1398277069209942f8867f03a109de12c867d100d09ce13b8018827f00841d2801905b604041ca8011011a094412d83490d1604fc73f407186ae0d541a38273050617c4128807085070964132834084ef1bdc4384273874a0084328867702020e22123c607115d08b600c819986aa08b20c4c611115d030e4bd818b143102fe0118011002e008405f80c306de21c400c864b0c4e0d5c1aa80ad0be2181c2fd40c3803202fc9c6886110e208742038874817f21f4438801906ae02fc30785870b5213c205fc1990186219410e8875017e21a400c8189082a211c41b82e51cd1087627788588187123400c86c910ea21c410e80c2833300640118011002e008437c86f3054502fe42180bf10e2006437b88590a9a173205fc84300320d5c1a98199015a21248dc8875048e02fc4574247a3fe1fa20ccc843074e0d5c1ce835323fe16e48f3853b10b1052651785a3144502fe00c86130c1e175c8dc835706a6212405680bf236a46cc2cf82ab0ba60b9433e8807128224ac494893f110609dc0d081490ee61fea038c25b068101b650c8523141d006600c81990022005c2c1806d00e221c443182830df609cc2a4943b056a55d4489824713f90ad60cc8011002e160c036807110e20a0c2a4943110b90a0e1418874855f0d4c29a837c853b0d4c2e3837c85070a0c0cc858300460084008801706de01b4431840b10c10a0e0cc8011002e160c0368863003201c443883530e020df428e828310aa006443c828110e2218441d82c90d8217d4318880d0f9e1ba443e80ef081e217441b813b0162213214bc86721a50a5627284e921e10a4e490851f122d0a3e1aa861907d50a361d3839505134cbc2c942838332210a13fc02f242509ce3048011002e01c4036854309e905861ab816084e30d5c1aa82392b21098631286270e09090e04789f0846b08d4515423f9432227420789ec846b288c28f8a14844f11ac3d54221842e3f620ccc19910e108164e5840f137d05a62398169082a104c5024169913205a445141ab840a225c0d58894840b08140d5840d13a908164f4841313a1079637e86eb03c3033c0e2c1e1038a27a420b89f283c32264451840b112d033e1d28355073a0d4c1fd9283019e12420e4c35506a6033c20141c5881e103450241ab8812101444c419983323aea0d4c81b138d06762d19388830f008c00880170042061a0ccc54d10b1061e2fd836e808b28cc0228a1c80bf017c00589b6804b002c0128a3a82eb0d5c2f985fd0bea13e450c4171875226020b7c317299905a6208847082cf0784a9a414d840e55c20a4c605048504fe0e281e4825b0c3419b412785160bc208fc4bf0bd503761e080dc82371c040b440ff805e0d7206cc6c50609031601b91548187181c09640c18792144a05fc30d0441002e32f800a8147558431a409788565212049c031033102263808d72810f0e6498b405d897e1ea2023c3c50849006643c800b808e017400c848d010e002c388831f01fe49141428089124225240c3897a81131b3c0e4404780ba1234043800b063e0c34388801900220084491823e8017022402e8019008e0a3c0d5800b06a60b2c00b802306fa14d40da837f00ce133c1aa93e3015a009443e8627061a11fc051826c808f009400c805d0126011c45380890016025c1a3812105b209fc46d83f3133d025e008801706a60dfc1be8d732845024e04b8289010e017400c8025146e229c47e830b0692024c2764097810e017400c8025008e28dc45388fd06160e4409f809388f2103c4fc404780ba022400c80110042011c922408980160d4c1bf80891142002c0338870811302240128a2f04d253ba047c40f114102260438a2a80172724043805d0032123400580ff1115002e02e80190112243442c800b248a24d414287748113021c445848c810f017400c80250522021c2779245139d021e02e8291003200940d48a2e80bb023c246805f003226cc36789a7099e017c24689b30d9e269c02e896904ee08d401289bb08ee11fc4d288e30112260c32382b9010d0226062805f136618742468717004a26ec1ab83550cae470418992590b3e16ac43f8765060206843be87e3270e101c4d586151345021e02f8025137612344d986cf134e11fc02f88e3136601744b482770c02) (ReplayFast.packedGroup 6 0x19dc50b4011811e28aa005c24f001604fc008805f00ae1c240c78227023618cc1ca83a70232164c130835506a63ab450b86ab07f606ac09f800b00be089c08d863306aa015c1ca83a5038b116c1f54057831e089c09f800b00be046c319862d072a0e9c08c80110b260d541ce8353092e1b940e283e307d612fc02b85390b6a1e7480e83cf0f7e1ed420c901107de40b20e2c24f0022228400889dd081207120e9c6ab2506097c50b41c5827e002c02f818f072a0e9c08c80110b260d541a983e5038a0fec25f9024838b00444f8418f80220464a73411b802204fc005805f02361c12008c2270022152402b401186a6015c1be813f074a0e54008818f038a074c22e84c883a704fc005805f098a015c1a983e106fd0716008812c831f00440968461002204fc005805f0b8e171428e84970dd212fc0c783e5038a0f5c3de87a1231e40920e2d13d2a6e44ea0c7c119027e002c02f86c113c6268c4ec89df13ca17f40b4c27d0c62209ca26401180ae09940088355004205a497083ea82d3015c1a98265027e002c02f811906aa05a438384bf07f608fc09f800b00be171c1f185c506a61e7430d817789d240720b4c13f0016017c1d283950dd2116a08cc227023214fc02b4119844e04640f0811b827e002c02f80570e1a28ac132826904850466113813f0016017c0f0870481734eec90c87ba81430e9c1ab82e104d5002e09f800b00ae02840088021038a0e941ca802588b60a3a005c0a1027e0d541a983a300ae099405c828f001628cc452840f13ea09a41fd84bf0049002e05083a300ae04fc1a9801906fa0dfc03481191456028402b835506a602e4147800b097e0fec09f801906fa0dfc034811904ca090a05cc13f00ae0d4c00c837d06fe01a408c8977027e02841d1805706a600641be837f00d2046408d80b91456002c360835306fa147409d40b9827e02841d1805706a6006408d826502ee0aac16680b9220a234c460840f1101046e1a9801906fa0dfc0348a2d023300640bb8701023614fc1c8800b004a2874ad98119124902860e980a1027e093c0c781690015093e132805683a7028400880210dce074a0c7c24f146505a637681688143028409f80250dfe015c1328701031e28aa127c24f13c5028602b801904c602840b440b984ae44ca050c13f0022008405c8625074e0e9411c860d142e197416b801100420282096c35506a604b42398169140a10149f189f285470d5c1fe4291935a0ac44c941e18a86015a036c06d0a4a148451241878c1e061a0c4c0d5268904fe02b8011004204fc13281890c4a02cc093867725910626148805704ca06240f0413f80ae00641a982470522062409f429180ae00440108265033202d213dc0190a9a22a20c3c357030d09e600c835306fa0dfc034855284ef0b941a3427386ae5512116c0110042071613280b28313015c1a9822d0312097c128910504ca50cc2f784530389099600c826386a6091a116c05700320d4c116824780ce0dfa116c6270c96049c1b54227890a015a10ece5f1fd5074638081e4839328844bf818b124d06c60d888ed08c623a20d8c46708d627a20cec41d1cc905ee1d2839d019e122a093c35706aa05ea081c5f504fa34f431840efa64e46c4a604071815a040a02bc9c9015a01c402b801701de040e371824700bd03be02b80d981b2270200bc9a11382273c00b80d9939618ec4e08353082226f4a388648804718ec4e040178d9a12340118011002e008437789cd043a1b3424686ef139a036441791cd10561f3c32180230022005c0109165137a03bc6ee81570e9103be13c827b121a224c2a5943081b3513406c846108c623940e489be80e3015c00c807101de0c3437081b1139202b409388ae81df01c402b89c1139e272437b848d0d92516c4e54071939a002c03886eb139101c64e6800b00ae270406786530dfa272202bc9c900ae24340d981d1139601c436087010dea1ba44d089cd139e190c0778541011302340ce808912a501c602b890d03a2272c056848d0016273403889a10d96273c45786110205074637d91a2811b002c36085f506ae0d5441587cf011a26f430a83eb236e10f42ba866c81130be4321800b0d820d541a9944d01121a92077c2f90c8609f400586c10c5a0d541a989c5103602fc40587df246a193ca2686a512a60226230859f07f60c544df846b11c901c637a835706a6212400c8177068e134445e86930b95015e00c801100ae272c077807103a2273437a848d044e26840bb834705ca0222113c6cb0452273c8d9895283a3015c4e589c506aa0d4c00586c10e021ba43cd89a1139e202c11487df246a254ca26818508c2271c1fd951b0a0501c603889cd001617d436087010dd226844e782290456190c17c8953126a06142c589c702c2148c4b5832d058a350c4058723246a157435240ef80ae272c14080230022005c01081d100e2273400587010dd226844e7874905f2190c00586c10bea0d5c164832f0f321e5c40787cf0c6203bc337851d137a15d48db40718c1e01c20e8c057139627140e8822703322732113c2810046004400b802100161b0438086e90f3626844e7881505f24734197821d85921d220e8c0571396040e4de808d880e1054240405786aa0d4c37d810300162734a39917b1126095c9418056803321c410e8019011a))) (q (q (ReplayFast.packedGroup 6 0xb7c4ad4021867a1c32008c00106a60dfc000801900ce251c0d4816100020d4c13c837f0c52002c1a98ff90776000400c8067002e008424b83cf0f7645cc0088364804308e41d28395025a008c012401780da023c02b8001074e0e541ab801700e2166429f861709ed005e00b800b003600842e185c7224a0a5c27991128043005c04780570016006c1d3839506ae0d542c98617014209c432080bf051a0a1438291c1145a26bc4ca82b3004102fe02b8395074e023c2c980a104e2190400b82ab05c2008604780210016006c3608a2b145a040c4d740a1872a0e9c2c986170016006c12c826101420a32047c0570472002c00d806d0d121d7412c945c80db00840059002802f01b400b84fd0002023c13d858b0f05023e28e8001003218dc03481cc80af08b4000404586a60df4000402180020d4c0108909004215d4005801b0d8228ac0b08977008a18dc139813b145a25dc16688ce808b00042a3834a80430114000835306fe05ec000801900ce023c005801b0b8a015c0108575002e0d4c09c80bf0aba030c0b28101024e169c3508707023226dc0748323213e046c04a921f1ee5049e00587d50f824dc47fd41198cd60d4c2ba81390016046419182c90236004c7e0800b0036006404a84c51ee9046e005801b221e131484f411980160d4c5be8ffa8203002c0108fe68187002c0e8801a817f023c005801b0b8a002c802408f80da002c8004057804201b427e800b00360e9c1ce8057011e3a2487b90fb0b8a16d435686df115e3fbc50186831fd6126c87a408f80ae197c010806d0aea005c27e80010016006c36083530186011413d86dd0dee023c0b4813916fa0f44190831d0f7a1f0441a89b50af615fc117856110121f7c3f1880b105a02fc3528a368187002c00d83a7073a444c74d91170b8a16d435486e11d1e049c53889ae80af197c0108575002e0004005801b00321574022827b0dee03a40c28feb041624fc47f8933031a06ec19192211df2427c04a8f72808b13f408d40238016006c1aa861100ae0faa010c06d0042008c022404b8bde04b2022c00b00360aac00b86c114562514173812a8047002c00d868b074a0d5c1a68355073a02b437a92491d463a6c8638e9d0b8a3a7c753849b0045008603684fd0002002c00d86c1023609ec09f8149011e05a401081a100da000413d8575002e002c00d86c104fa011440587df246a012c48b892512021fec0cd824d02de4df4493404b833e2024280855f24a9008627e806d02360524047813f000209ec15580170016006c36083a50042286449089b31466252427388090372030c3f087e505ba1f3c8e688d30202266408c82f3009505a6036817502d224820bac00b00361b040ba81a19356174448541758342002c00d86c1045209f448b80bf10261fea0a4c1490b3e0592022c00b00361b0402281750c6105260a481a980163fea0a4c59f002e05220c2c00b219904fe00084fd00da046c13d80170016006c375813f0b8a06140d4808f219a168c0a4cb4d029106a618d800b0352445c0a487c1136a059411841a98636168c1188afb0ecd06164a682e10391059600585808293002c1a9937107a20eec885413f8016006c375831b0aea0e9c1ce8353220e172488990d30b7e0eec109942907a104ae09d8976823709e4000401783ba005c038808c81b308042f0408d83ba002c251406d89fa000411a806d04f60a4a038c00b00360e9c1ca85750b36165c12585c30b8e1d7427f8ea2802f0774000800b00360e9c1ca801700e2005c0f3808880e30a742cc4017811a005c0b09588802f005c038808da81e0002038c001003224742a388a8802f005c0ee80010016006c1d3839500e2166448e85471d423a8c3ae40898016006c3448e891d161d72038c00100160a7400d401783ba0004005801b002e0a7428e947e802f14741a540019392002c00d816500021bf400b400193920d5c1a980711092000428e81a90112161c151408980e227240db80010a3a0d5c1a988490352272c0b289cf0366002c00d86c1139a190c06c870101122682038c071000214744e4800b00361b041a9890d139622b429289c7138a0614095935912a6273c2cf85c306060a8c4e68643011a4df2038c9c90016006c37e8071002f1bec00b4023883a282a000c11b03c20814000800b06aa0d4c1fd8023027e0d541a983fb137e2724005801b0b8a1e741e887bb02920fbc865402380022724005801b0976270437a86fb0dd2008a0a4c00b1392006c2e390030d820d340a486f50df61ba438089cd1396273c4d085f508d20be419193af16ad081608d800b06aa0d4c88895192201078608d8001028e002c21e82052222127c0f04205887a051c25a81e1899227020bdc00b1fa905a611489b280471c04005801b0d82008a0b2c9c90016059400d411b9392002c00d811b02cb1b8c37480d8823711844e4800b00361b040bd86f50df61c04011c9cf139a272c4d085f502d10006000811b0016006c26189c900320e941aa839d06a605ec371802327c605920c7c5810b4904fea8d9106823700044e4800b0036006408d83ed027e1bec0b98205112504fe09f811a829312844e0413f87da2724005801b1382194c37e8071002d046e1a983552a2d0466005801b20d61714837408f8016006c86985c521ad017e0a4895e80af) (ReplayFast.packedGroup 6 0x7dc2b19171252e535c990939b2676137c2738663042a107c2ea4155814a0c440aa419f8796379c863419987760d4499084230ebe20d40fb83bb06a24fe494b856326424da426f84e70c8a49420c6d02526f23f6a062c0c528f5058e1e58161035103163de87a100620d72001c18d033e06dc78e80e9000640047ea83bb269a1f0c3a887bd0f8e12d402c80f91fce0454191940502c6048406a819903663ffc93a83e3018906ce7d580f51ffd06662e083b500f215a41e5816f275a05442198431033247f495740f98066566a001c0e9096a0dfc0d9841b00060ee4774400387764d343e187510f7e490c3dd91730f7a1cdc3e384b52302279c7798115064611340b183e301aa102406283671dbe000c07c41b7831a3ff20cfc0e9031a067c0748fd507764d343de875f22fa40120dac4d924fd067e0cf927e831b0eeca70818c83670ed403c856902a202741e59412831b06cc791902313ce03a49ea8fdb0ad217043de87a100620d7426e8dc10cbe0ed495181dd06b60f8c3c781871fda06347d841b3877653840748fdb27aa1ef43af917d204d06c655e84d10b8e2b0a0d5c32325bd06a61e58de5230e05420d0c4d907a5067e3de875f223e45f4867419b8b8215a495182770b2506660cc844f083610840a883cb16c23eca0ccc1152b99063619187f4830f0314ae48bf281d303a47e14185805a4cf20bdc56322cd05d623a84830e15000600086be82df0004979416d80022a9a0b4c0012305059600093fc82c30004326415780024dca0aac0012601054e000918482a300041d740e9953a03a20a7c4cb2841052e0f493cc829342f485c414383d2075a09fc87303ba554a09dd371025b1ef4095c75f261103a678b80e9225e04aa074cfbd0256027401980e9244e04b2074cfc3025604ec7e080e91f9a20cc3de87bb106a3efc1a883b30ac64a5c32f86671fa207547e494a700963e92074c0010ad201e455383bb25fe00c47e585c11f7e51ac26e92b5068e3f440748325099e36da09dcfcf02030eec080412d9f824de47e6412b9f863f1c7e081278776538208ec3bb006251aa08dc65b054d0466018875a82070f94256939e820313641e840fd8b8e4ad2076c1671f4903a67e484a71fa1033e21493628193027489740c3864a08ca028c02900a102fe2ee843a814349e4192925c811f19d495b408d87a21ef441a81ee8113085c0dd81df0a1101d64ac87b100ea4b3a038c7c50ed101b6173945c80bf1a1cabf81dd08bd015e0a88153029e052c580404ba8ea10bc01140458d82133a012c327020e2fd2011c0a5006e4c1407e8311028613b406492e1049202ca00dc2e7016d0066000842f014a4bbc188926f225e0ecc01b930108b611f40b69322802f03b408e81c71285004602081b4801706ec0df90ec80030044000800b00360e9c1ca835506a6005c00c86fb06fa150c2c9802508c20fec011858f2211008e012800b0036004400c86fb074e1b941ce800106a60df429c85b5092e0d3401183ef22164404517846914150096005801b0022006437d800106a60df431986ff04ca0d54450802507d612fc26290a3135e055446740258046002c00d801100321bec0008265114210244ee40238016006c00880190df60e9c372839d00020d4c1be85390b6a18cc00b8625074a0d54011928304be099c50b865d061e017c802402380220064005801b0df627c200cc01900220004005801b008a15243198025004627c4501840d080a228405889dc804b0044312800b00360d541a983fb03a6033a00cc011000200641a980690a9e0e0a011c00b0036004431980010a86012c0118024809725b44f6818b122100963a289fd080a2762011c017074a0e541aa81c4802f0044000800b00360e9c1ce86db0dde005c29c85b50046096c12e8ea50446017a011c0110002002c00d86f10db6033c312801906a6008c12381aa802f002c00d80110de21b6c06786070c4a005c31e81ab04a2008a00bc0010032019c1c3401180020e9c1ca83530022012c00b80250b2614bc1be4025802e0044005801b06ae0d4c2e185c70a29005e025802500220004005801b002e0a74386401780220004005801b053a005c0008265113e2894012804b0016006c3828269081e27ba025c0250022005c044804b135a015c11c823b12ea0ab44c94057802e012c02b89ff0022002c00d8681074a0e743ae88af0c56431c51489ef08c63a7a02bc01700962894008800b003615d40cc824b13b61d74315840713dd012e008800b003615d4314824b0eb90096008800b0036009437c868700ae18a402540578016006c01286e1002e28a400886890d0e1be402b804b80961d7202bc00b00320e941ce862b218e0a0c74f816b0361009600082650022002c00d8947004a171c0224025850a0e9c1ca859905c20a32008c00100220abc0058fd5002e009451380110002002c00c801b074a0e541a980570e0227fc466845b088e440c88783691df6019c0f24057802e0094008800104f624644d6822912b6475c00b89ad144e2894000827b12320a04005801b0d820d4c51482f904ca227c466815505920cc43cc8909101e1e6c50740258022005c0468941144a000413d89190502002c00d86c1030e1b7437b86f5141e28a44ff879b102a473446689ad05f2002c00d86c102ae375c19982910452)) (q (ReplayFast.packedGroup 6 0x7860dd81bf21c1076e0dd8a66814f038405341d783c6526a0eac3b1289103c61d885c301e1074627083e5276d066e2b6819a811b2ca40348b548007000ca6e808c8313138c3de88350f4504fe26e80fe824f3fc4a40902a8007000c09381890006023401783bb027e06ce9cb8fda83170f947ed413f877604fc34986871fa63f940ff84b911bd0626046909700063f8208ed3971f25040671d87f71f39029e0678793014e04d49414051a72e3da2001c051011a55041dd8031000605ea028c08d020255040018f27023a137400193791e520ec479585690b824a8c028859282f74e5c791412780063c62069c5bd2a6502367ea954100063c72028c6930411006e2b48400802707f4009400787ee3f8a001c0031faa034c00180071fc1000e4fd812700a2006c046836100fa000c1dd83d10f7a20d4028947503ba05ea093c01b000e400a046c0771d99006e1dd871d00a20d8403e83bb25fe006c03b93791db2001e0038fd5011a014401b836100fa000c0748007244e0064a3a81dd00f20eec2aa900502da06cc7f3408d800e0234028947507660d8403b81cd070a3b340dd8ce10b1a3e0c093400786c201f40ea808d00a200dc03b800703a23b5a046c08d1faa01441b0807d0a3a006c03b808d1d9a06240449004831301e40b68127a30249947ff408daa0e01441b0807d0a3a006c03b818900a20d8403e851d003601dc7648051006e489c00c836100fa147400d80771d8e01441b0807d0a3a006c03b8edb006e01441b0807d0a3a006c03b92271d96014403c816d0b8215a4018836100fa147400d807728ea07741dd829b011a0c94419946b0f7a1f0426e878f136a3704119865f03160b42046c5c10aea073c04683cd0942389c3fb8f10811b1ef43d0835d09ba4d4476e405180a2049c7fe4051824e02340288fd510661ef441a9003266e45c2028c1db024e279c1da83bb06c2014493d80e91faa3f9c9a681bd03ad01467ea80511d99076e093808d2001075e3e081a9936a506a093c08d024e06a4812902310661ef441a930f1fb506a603e836103520ed493d81d5a9ba000a0e8d17f0bda3b220dac5ed1dd9023603e83610a3a000c0da927b076a0234801807d06c2147400181b524f60ed40468127204906d60da81a9877607449d3808d006e40947698fdb035224f4015871f03ba1d4c3d081bb27e61c3c0c883e30ed507460da87bf2486049c0d441b583a20eec9d381b483a31efc9218fd523023b320b1c3cb01ea058c34c8505263d06a676991811fb50236069808c831b0e5c1c981d0811b06341dd8fd507a21ef404681a8831b15d40c68ffc83a31ad409b849481eb0f2c07a41b59fb627ec769419b886605420ccc199200a4de47f1419983324dec7ea4199a6e24c6c3de418982023b22003c8330f7e001c9218188800f00ac01e83bb06a220cc9ca87bf07c6001c05a40f5886615c40a8400381d2000c00d80f51e3a4f543de87a1231e3c9c9ea87bd0f421eec3d9878f00b200c40e8835b09ba0f8c794819901ee3c9406e8f1483333ca471683b10ad2170495e8e792546164c78a8f2d03ba197c3498f1b064e1fd207bc3b101ed03d600d80f482b72af456185c7099d03de978919f26cd03d679581011e3103167e9869308b9006e00180c501ee03d400d80e90b3e0eec25d83cf0f7a1eec8b98fff07de0d943108e5103323f5207bc0f5003603a47ff930320063b3401992271fce012c0d940f581ea0164074801b076601e40ab85710ab60f2c21483bb09760f3c3de88351cae07ac2bd865f05a655f207ac01b00f205b480140f38e6e1d7c07b401b81d24ee400d4067879610a486383b300f2055c2b882d31c1100963de883505a639da00dc0e90062006c01293d50f7a1e841ad83e3140e40cc7da902b13ce03d47f84025809600c4897809d027a00942548bf929521eec26e87b301e615a42e089e7256a019a079c0dd1f6d03c62b492b280cf133c0d5834718ea36cc0338056804b0ecc8168fb3097607442b485c113ce13747f792b50336133c0129030803703a402c83b300f2055c2ad816d00363f849ea81df0f7a1d7ca90401b876601e40ab85710ab60f2c0b6842907760d447338fb71fc212ec9ea81df0f7a1f0c3af87810ea251d416981db01e6082c22e80f102b6006a062c1b5018907260ee8d1a836b03a49dc81c901d206d47ea41c981d24ee480240c5818a000a0dcc347035636ca062c0c5207204047f040c581d203140dc80e9006207449ea84dd0f7a1d7c3d0835b07c61a1cabe80fd0391074e254873483a300c4a3393d4818b03a4a3a80c5037106ae0d58fe5064e3f4a0dccfd5036a4012062c207076603a401880c9018a133c0dc93d50f7a1e841ad83e308ae106c96541b9868e06e41e687bd0f423f8c1ad83e3129e06ac6d98ab700ce015c09e8c74818b10a40ee820703a200c400c93d50f7a1d7c3c787a106b60f8ca7c865f22fa03147f241d187763fd47f1832327aa1ef430d878f07c60064a7c8fb90cbe1fd20e4cfdf22fa40d20e3c585113507169ee92ce837312f42549152818b3f4c7d3832703ce1fd2001c003038a03a40dc81c7018a3f520e3c4b507763a4c1e987bd03534de40fb875f07760d449cd82371caa06a20e2c1b90776538480141b981d240949dc8ffc818b13a406241b78ae605420d4c75f106a) (q (ReplayFast.packedGroup 6 0x40047e08ffd1faa06f409389e71fcd049ea0d89b50f82265a084c0c713620124084807b0262052c093809b02a63ed408293e50e4e1ef45fc902b107205b20a9d3bf020a4bd20a5c131018e050e4d88f270bda3c62098cf1d00923f549088fc08213031c4d881090262050c017899b08de408a0a1c1091e4604fe01895088263031c08489b100923c5c093d5831f9503de01880f682133ff40938f1d021200b49ae88770e5a1c9c1c6918d0f7a49dc803801b0426050a093c0491f8104260248f1d1f823ff47ff802d077a21da07bd47d253d031e01190090092008c06380f701d23fe401883b500f215a40b6815320163eb425a8109152503de01180c700660124acd80e9201a3f5c7f481d31f5a00648958ff900624e5c80540c7804601240638f1f1ff2552480694990492402a063c1e903be3d5a028c1e703be3f4a025c1e91ecd01265508049027e26c40218051018e012c7fd89b1203613941258fd9037a1114a3c40c7827e014403d804913623fac07b80c7024e3fac80d84e503fe1c4a093cf8b1eb23e4401884e503e606f431785290fce1d4c3d0819306be09041f180e1016d031e7f58f732226419c88c90cd111e00b40858325037a1d340424051809204fc4d880c71cba3c8480d90171ff613947ec81f504fe04340288fae818f012409f89b11fd63c8480d9017046a3fea049c1f3295d012609f89b10086012404982ab2902012c06381311fbe4004aa58126826304c401792db1fba534494f41319faa3ffc097c3bd0309031e7938f1d1e4a3cb401884e528ce217a049c13f009201ec4d8809301ee07a406390012aca40da063c12f25b607a47e980c71f4d04be7f38fab200e1c849f44093809204fc4d88f271e3a1394a3c87a70e2a03dc78c8f2d00e306f48ad404b8d26520403d80f10b86131419e8dc90e121c3427b84f50d5e43240e1817c809304fc02489b100e2012c4c480719ffa10fc7ea4051806a038434f9579269602949708131025e09142f194b52a1a09b2025cfdb25b6408a024c13f1362012478e8f271e323cb42729479037a1192024c04b00923c740188f2529223c8a025c13f13620f24028804b00e23c9c78c8f1b1e463c540de84ad03e6108404940719eaa3de47ba888f1eca3df40de8070809715a42e18f1d0296012c35685b509fa00c47938f1909ca06f43f5414b877a492c97f8f9480a325c40a580511f32471497d4051877a00d40709579269609041f18031032e01441ad81f3235e521c7ad41978062065c1ad84e5235e521c7ca414b9eaa3de47ba888f1eca3ddc9de81bd09361ef43e087c7136a08cc9ab844a80971eac025409380620f9408187a52ba20b34049413f8296039c0118f1f1ff217041d885690ce207a41d893cd0e5246bc104813f254507961ae84dd2449052e0118f1f1ff2008c0a5802f021f1ca48d7929f201d039e0118f1f1ff2008c805802325263f5a06ec0231e3d01d60df8074818f042c11840bb92e23eba03ac1e7295d012e7bb91c51f263cec1f28031088101262e18689100900f60878f368047000c7ec804b00ea008c1028361007a0ed42b480790796054421885c11bca03d44f38037009247f46e081630c261844303837f016e02ec2a885590d1a031a01ec03d0047012c11b80dd000615a40118f59219a01e41da89e7006249ec7f5908b022a12c41f280e7273e437c20d83cb02a1008e02582050b8215a403a83b513ce49ec0f2816f266a0af40118439086e379c8fe8dc10f1a061a0f2c04b00ea0ed493d89e700f208dc0018569043a07941e5815108363f1491e8ffa83cb000c0258075076a49ec4f3821d046e52940f290ad247a44420f2c0031fd607940f58fae83cb000c7e2407581ba0792025c0dd00060ec403a816f1fb200f41d88f2102de08e4025407580063f642b483b101ba08b40f2807902ae00f60018ed1203200f403a422d87620374001856903ca01e403b803302ae489c7f58fc51f5e40642528734844f01dc025416b840e50d206ec16b01ba08b411f82270006091c1278ffa848f000c7fd85690006170412383b1005e4f34392872922e646bc80c83c107de37cc338835d06ca0f8c26e80e109fa02dc07885930c264b248df82870aa5093e00192db2035091e0ee81f9048d018e1d8859300c611520b5c0dd045a089c03e800306c252047f581f9041205aa126c4dd01e105ae40885690762054ca408b5f1fd6055c2608e1d108a24b44188325126205ac1a190411b8e095c882424ba03618bc81040dd81ba000c7fd40f78412387206ec24b08c208b4a108729235e51e439287b303ea089c0018df307c6093485780dd01ee41ea126c227045a508439491af005e0d7426e83b100fa15a42e092a30ce20822125c22d03ea089c0018361203209261d8807d0ad2055c04d8857108a08241cd8670848f50d47f5423f800608fc7ec4243821a1fba11fd4210e52490c51c80031da1089e00182271fb108ee4b8905482bf0cac25b815e84732a8479042378006405a11ac11725e908c6a9e8082845b000c7ec42278006405c9498ffa8447556477c4215a5b63fea061d0171ff64bac7e24071864a19a4257862f018601c436c4161a5d216e205fc161017e1a62102c0031ff6406c2f68fd883d7127c39a41e183c207ac78442018bda3e2a0f5c1e1037a3baa0f2c0031e41) (ReplayFast.packedGroup 6 0x170c7ff80dd200d01d67e980751fa904c6005801b1fbe01240e6856928b201e41da92e502363fc41c381df03762e5c66082b705621a9a07cc1bf005213943ac946b077a079c7f740f783e6037205fc0f90205006e00589e7003502860de852680f70f242b485c10a164b8a00dc01b0092008c767801b0046402c0058575039e01ec1da856900f20f2c0a8843101ea006c01180bf0b82379402891fd1b82058c3408fe91fae40540dd80a0817f008c00d8fe91ff23f5c80784e5037602f60f9875880f7006c0118fe92016008c0148ff91fae40340dd81f327761ef43df87530f42490c05e93f28037012400583b5017e05bc081807b1d9615d40e7813f1d9203dc2e1801a81ef07cc76b81bd014217b478040bf8092002c07b8103039a01ec03c83b525ca0f2408d8ecb1d9207cc76b81bd00da170c78580bf098e331467a82bf173501b664f8cc917420adc15882bf196e334c680828500d9040e03c83b525ca0f242b491f50b8204c207bc00b0aea073c07b80f980f20ed4972843708720f242b485c10a16379497191fd0206370207bc07b00923b2c02480f903e6002c1c3813f02a63c2c26380f71a4a19a46e8858d1b99054e1e48371018201e41da92e50aea073c2b485c302c2143c95f8681276a0e3c30b8bf281f303e477640f79e023c4c07b8f1082071a0408192be827f3bec0da8f0c81f33ba477880f71ddd01ee024800b00f20ed4972807b02a6170c2e0813f2b3e077407c875909ca3ed47f881cd02360e1c0aec29b1981054e03d800b00f20ed497283c9009215a40a981cd070e04fc670401b879215a46f28079076a4b9421880f500361ab42da89050a1e086c2f883090d021c143048dc082a747d4098c50b026206bc0b0413f837606fc7ef41318792142c1f383790caa0f7203dc07b0b82170c005813f02620774acf4131826213948118fdf037640dc0508ff082970c9492f413f8296567c07cc1dd1ffa401c7ea80a11fcd01ee1e485691bca002c03c83b525ca10dc2ba81cf01f204fc287807a829706ec0df90d282631d640df8130827f0f240b0826702ba5432098c75903763f7a07cc00b079215a46f28079076a4b942ba81cf1b82040c07c92be82070f24287823d0306058207cc611030d01ee95f86170c2a2fca005c00b004601ec80440e78046402203dc00b1e4201ec2e083c90ad2142c8f983e70092039c04c816104ba21b409340e780f6002c02481e923ea084c016822301021cb439489b5235e48c486e9333219901ee0058ffb0016012403d8f8b1eb2077c33d8ec480f7012403d8a1f0016406a03dc00b2b063c22005c0490016008c03d8ece81bb0c94253925e80f7002c0248ec1079201ec2ba81cf009215a406e85c10a160f9c8f981c1024d03760058049039a02640738ed6801703e400580dc81f3002c03d8575039e01242b483c901f247d42e0850b07ce47cc0938569013205840d2884103763c6207cc0f900163c7207cc0f9077a002c03d804903b64bfc01485691ebe040c0ee81f31c3a3dac7d19573094e1a72081c3bd00521d6426e80f11f46217c9ca87bd0f7e0f8c3a9924300a503e6005807b0092073404c81db108205b4792400b804601ec098800b02063fe2005c0f9001504c607c807b009202641e48575039e15a400591f50b82142c1f391f30206049c10d81a5108206ec7ea41278ad217046f283b102a205949e280f08207170401483b10ad219c40f492610e5246bc0f2400b80f6012404c81cd0206002c0df884102da07a40df926122d21c9c26e87bd01e249a4818400b824e21040dd800b02b207a4848884529020822093c16d2241040e024812702064b6c7ee412782da0e1c42b41038016040a084c1e92a91040e01490ed284207d402a872d1be603543ab83e3258d03e61de8029020501ee024807b01f23b4a081c4a126b503e603d8ffd01f201ec0818fdb03ea01ac02a4103a41e3f6a073cec9284206f43938a7d0f7a170c9348edc80f701ec07c80491d9207d4a4c8ecc80f7012403d8099009214740e681bf14ee14741c3407b895a03e4073807b241e3f7a03dd1f5042600b40f4926100f6236207ccf2301f200a4a848f1c81f3012476040c7871a4e5a061d2db2271024e25d93ea80f71cb41c687608093040c06389b12036031c081804900f60424049807902da049c7d780310066489c7f584e520323f640f981bd032a1ce4a8540938212031c0248103024e024c03d89b11e42041482a92db20f5024e09380c7020626c4790901b25523f62024c103018e26c40938049018644e486e81bd13ce024c7f540c38212040c02480f91fd604541da80c70ad201e4894841b247a049a024c1270206031c4d880491f0e560c89c4049824e042408180c71362012451a8f8a8093049c081804909ca030c790412782063fea084c103018e26c402490af213e17b48454103818e26c4024810900f200cc093810300f6489c0b68131027e3f7c7da8ff103a640aa09fc13f0062139494f81bd29521e9c0d48fee82633f2c7998fc88207049c063810913620124098814b204626c40188569076a01e4894841b01f23fc408a8102829701240939417026104fea4b8fdc826304fc7e34127818e042403c803313620124093807b244e05b47d58fe71ffe40047e08fd503e612a409181bd27f654547c041279362))))) (q (q (q (ReplayFast.packedGroup 6 0x423c02b804d1fde0d1c19280191fde412410b80639b1a50dc6ae405780c2007484786c10036133402b8fef068e01d202bc9e7008b0074030800b008a45048568f8921be0cac10b81e302564a2a022c01d008a002c81780571fde018c93b87c1136a0244a7b8f5c81230444931405780160074022902f00ae1a4c04892770f7a1f0439387a1136a05ac7ae8e3b042e054ca304091803a002c031405780c2015c02240639eee058486840578d82133425e811a808b018400e800b1e9642ec84790a303c6550a00ec0610d8202440698057008a01341a380190d8206ac7f583b10956002ca3a81dd012e1a8c1e2806320aa007408381232a1e03cc3e84097a1c61cd483e404d8d820302022c0d500ae0ec406984ab01220184360800b012e1a8c02680a51fd60d1c0d580fb00c601147ac40638d8236f435e92ad0d6e03c2022c1dd0d8206ac1a3842f008a002c03140fb87621b0400582c31b790296022916c809b024403080d300ae035404b8567078a1a8c1a784ab009a050482a40978016025c7c740639b721adc8f68062812f002c87180fb20fa0cac7588eaf09561b0404b81dd279a1cac3a7816d014a3faa04bc32b0d82025c7f5834703f2348204bc3b10d260754a1a8595012e185496a40fba98a47449f240d581a60244030800b0d82133c0d440a5a94652f2026c4270246013202bc0d30122015c03086c1099a1b040058feb064e12ac0d2816280af279c04880d300c21b04266800b0352015c35184ab02d20cac86e81a11eb1015e255800b227a438c20e89e71f1e044c0c293a30cbe1cac3a794c502be159483e812101aa0294900805701f60b64a5b41a989561b04866911706560696351816883434864ac94185805e4a82069c0611f8a024604880d3094e018436081a10307133c0c281828343024406984a700c21b040cbc4cd0327279c0c1409183261a8c03080d30122129c360800b099e0ed436081691c0a0c9416182071f7d064e030818780163f3a0b5c3b1005e4f340ee8595296e5102069c061094e1b04267811a812301840b580d301223c62060c4cf030902467de83b10d82002c7f180910d463f4c1a381ab1b7a1af495686b723da094c2c9932f064e0302048c091040e0af404e418587620b02069c16b00c21b0400584cd01a5060e1a381ab1b6d034e25386c103061a8c06941839f9e060c1de84a7079e1ef43e3902704de3fd20c1c9e71e5505ae0b5806102de3f5435183b1077a129c360800b07a61ef439393cd03ba0b0c3e9416f80163f8a0a9c1dd02a505b6267916c82d7018436084cd00fa129c08d41618276448a078d1ed04a60a240784141878a1a8c10b814c81a705a4702831b23da4e3c42d406180c2406403080d30d460f140b0814082cb23cc8cd85f882c308840a6c56702c245f20a0c0611fb1034e0b1806180160184069814100ee279c7f7902f1fba0c9476a81f3037608cc92d93708283050400580d309e640ba0a0c00b01a640bc1df90d101ef538487240d380c2129c1de80f701a601dc4f3814d02ca0c940a083d282cb0224765414d80c2034c4f3807701ee3f4c7ea8ec910be1ef43af87a127e60f8ca888a071f4d034e07b80d3077a129c0d040d381ee034c7ea40f7877a129c030800b02ca01dc7f190051db600c40dd949528d60f8c26e814d01ee3fd20b2c00b204e492c8024061801601848178fdd03be2aa4a5940618016129c1de8165034201820b4ce052a2636da030cf19077a129c0308fd482cb0ef4253816481a70d3c7ed856701a505967f194271e55058e005901e82c31ffc2d3411d80620472013c027005e3be20aec393074102f632c80bc82a752841124149877644aa09fc57514a104c6005923a824f12b4549411b81362b6a078c3250181039e9e68083021641c200dc01b01ce03c484d90ac82073ffc7e081231f5503e66db8d3f045633c200dc01b228642c2078c4ab093a42aa073c4bd217a129c859405b80b612a4a7140dd89422af2060cd8d1b020ae46dd40bf97ee2e841148bce817b3a3ca238b5e80f718aca564075864a36da036d4830386121c4824051920a086c2dd403d9fd641dc01e8f868093569c06080da80471ab4261870a803752740a4400b8016006c073400b801601e42b483c9004601242e0850b07ce47cc02881268093002c4f3801b0092002c011856928b201e41da92e502363fac0f081cd070e05747d740238016008c08185c1079215a428591f300f20ed49728435017e014612e8d0e8047006c0248ed10016279c024801b1fd607847fd901b1fb2139405e401b80da01240118ecf0ad2006c00580750b8205ac036802300a215a42e0816b00f205b48068fd703763fe403d824d0eb101ee7f480f7202901d600589e700da002c03c801b02da012401180751e063c1497f8ef680eb0124011800b003601b40e6807902da44ac80781bf1fae4bfc806802321e60e040f980dd19c2170c886406d801601e400d816d0aea073c1da856907924b94215806d0b8201ec6f2816901e101b600589e701f2002c03c83b525ca15a400d9459009201d408d81cd02da3b2c0f98ed7037a01b42e181bd03e617b477e80dd1e0103e600580790036012403a816d1dde3bc47998ee880eb002c4f38049039a04c40df800b00f20ed497285690036516408d816d00ea03e40ef8fe700da) (ReplayFast.packedGroup 6 0x1ac400580e121fa05f424384890146010c1b9837900d250bc05f40a39ff6405c90a9008811f0fe41fa85070a1a47ac04780a2810b017c7f5801d1ff607e405d802f010a1cb48c6800b02ce526489e40a7821a08ea00ecfd9003a3c8201ec9710079023619e90fc803b00748104083821601d64b8907e803b407400e805f00ea405c80f855d010651dc1f180ef1ff5020e7f580a703fa130c0464075a03e02e403a8feb067a07f426180830e5a124c960865f0e1203840be8b07184e121c0a940b983fa045c33580830e5a1cac249919329fa25c483e842108a20f9488b40a7821602ea046c0830e5a124c960865f1ff637cc1f1845880eb043405d401d80be007403a913b011a26c48a292db222901d600e805f03fa02e44d880a7067a462c32f868b227201d488740a780be007405c89b103fa205c7f58faf2036042c0538ffa8173023480b40a789c209fa046c035014d007600e805e80eb00bc2be401da03a01d419e918b0cbe07f440b8faf021a007404140759fd619ac40b81fd07963ebc10780bd0ac60a6c3b187cd01c2090c5964051a152014202fc0171542017c78c807500be005c2ba80b9039e02340658f7d1c661fda065c575039e04049de87bd0f420304796408d80be3c7402f8017001602e47cd811d00be005c04680b980ea017c00b8e351f2238dc3fb8f73069e002c7c78f891f0e10747c483c51cc901d602f8017001601d47ac8f551ebe3d8c7ae84a110f501d602f8f1d00be01d400b800b1f363cb405c8f2509420f3c3de87a101831a1c262845906b24d4205cc05f1e4a005c02f8075011b002c79580b91e4501d602f80171f223e2c0058f8900ea13140058f8f1c6e3e2471a803524a64d446e4839f07563cbc26e84d5037a034c7bf804306f20f7c09440759f1e03847c384991ee60f947c584e500ea2b8c1c78acc80eb10741e2834f09ca06f4a3c803101961fac04687a70f3e168438a87b30a52103c236405f802e01d406c80c11fca13147ea800b01e60ef402f40f3aaf6017a06cc075002e002c06080d902123f5206cd0ef21a2522c87240c180ea005c00580c1027640ba060c12f00e902c609683d680eb005c8108fd900ea02c4262868717fa39743fb40b182c640641e28ffb069e067480b4075842a406a00bc075002e3f82048c4a1077a4fda03ac075002e3f548ea8fd880fb3f6ca928fd4801b0254070800c808b000c7eb40278c520dda00bc0912006009c07980450192009c02280910182036480382ab028e0ecc03e843d1ea6131441e94770d160cf4010842d08562ff4384860b0be202c42c0821f26de4ab46b88bcf1ab231743238016816351dc30583b3107a10b419e868b098a1abc15482e901620a2c0be863d028a4f0c133920881b305a40488075004e036410584a10205030601380450766024421780c1107a401a060c091200e009c0608044820734fc262900681e70114013807702d2024403a8a5703ba089c09e810301e6160410f8c5c81e7057c20d8003077a3fe44d880f282bf0ecc03c83bd0942000c1e98ff90f7a26c489488350ab64cdc2bc404582d20244013807503ee01140fb9007098a08340af416981223fea0a9c40d18350246013807502a605a40b58091013a3f340b68183a25e3ca20b6d42517f102460a9816902d640ec03a802701223b641de84a1079e1ef4a3a87a1041655749f94091877a3ca42509549012241420b5c16902a601d4013903b02d63f342548f3320660f5c3de875f000640444d8917d207105ae1de807702d63ca2048c1f9012105aea4d802f03f202449ca4169a6f2054a0b0d037136240f20afc4a11a7d054ea65901c828313a4a6793268237157407740c18766131421792a6814b0d2c1088d44804f009c8018027204a01d4925901d004f03047fe8075083a029424d83bd004e4eec08d87bc81e70d2c99b8a132639009e03a80a50182009c9dd87bd0f8220d43a9875f136a03cc76681df005206ec0f7929704664e6c0c88fe70cbe0c6c091c29904820ba2079d3bb0f7a10741de809501e504864d8900481834de4052cffb014a547c76840a59ff6405c060807522f2406c4d8901f078a0292060d01700ea030494c80a4818301d41e080a5883a025e1a79528804f025c0138075014a03040018f7081830ef400181232205029604b8075004e0d3c09040979e42405c459802700ea443c7b9910101825082013c0971e460294013952500e9029678e8097804e01d41de81fd2435009e01380751ff6025c4d88f21069e07dc9e6872d09260294988913c812f009c7fd834b09d205047c5809701aa01a46ea41418efe3fea013cffb004e547c76240279ff6009cab793ec8257000c80841238936509a090c0030ac64ea4805411ba642132450040fb80063c7a079c86f26410086262868b004103c664f8d070452348206ac4e3278d034e3d792dc8183158c0d640a5883a407ca1083c50f71025e274952a80eb3f7403a902c81230f8ca3b8ff280eb40649bc8ffe80c703842f4405783ee27da026c1132561011604d820d152900763968493252d006e3608061003a011402b90ad21be0cac00d804d068e0064005914120f23fbc10b829b00c5006e856801b032d015e02b86c100c2011403a84bd030501d602b804500c21b0426684bd0d82064a02bc045003a0184360800b2176)) (q (ReplayFast.packedGroup 6 0x25401980e1001a508c2a68549002a00fc7a49207016644141428db5169e103c6df401da04201bc030801d002101c61c9927a803b171404a8033015a0384a1180150086010401f80b507c6178c8f581810986007489d811b227900763ce8033012a022c8d4839701c20d3c038801d294a01fc732914680ff52943ce809680e300cc04a808b03ba3fac247901c80df0184004c0110b9201c404a8033235203841c983970732022c105801d067a01a40bc90fd11ee1ba4004837d00860ffca9393250395002603780090082072a030cffb00c23c82039c3c7281101860f1806100164f34396918d00e5018e01a806280e745f480f4061a02e018480e866503ea00bc46140718b9e002c2e640619ff601840388f9100223e1c1f285c71f1a171408d8f8e80e307d4a4c901680c308040f194990109004e9e68729235e004c07f402da03e402408c901a802713a4aa7401180e2004c005801100c200b403b83b1085252042608fd31fb2023478c807300fd023610f808e80ff435c0f6956480e745d4ab4402d80262a84039801300e2002c0168f551eb60a7ca70402d80e20044360801300c201cc04f800b011a435c86783bf005a01fc08685e6811b01c403989891fb501ce0388f5900260044030807121ba029c8f190cc80e3004c005801100c201c403980770982087c046808f8b0212e46b2408d8982023425c82171ac90236aa68f2a80e7004c550801100e2004c005808d077e01cc0118f1c80e75534039408da00a3cac4c4902680e3004c5508071029e3c82042c0c3221d01c60b1801380e2004c7f04021a9c243a2009c0711faa004c0088071004201dc7ed8031096619940c5939707161e92041c6c1013e4f3a038c0832006020c0098011004201dc812803107ca4e5c1ad83bb077e1e9c80890390e2a26c4819933700e1020e009801100424de40418077012a3ff433293db07260e6494b87ed0fe246643db94d722fa084c2c081210b724cdc80084fd0141020e9bc80771ffa3fe425986650dad00860108fe100423f540108f190026004409f956480eb0eec9e740218042004c0088f292a9a400a035c00303ea5594884402180d6008478e406b8042004c008806b00be26c4039d005097202c2035c01300420196101900080bf000c7fc4021a6f2004e009901c803b55e416e930480273fec008801300ee0254019808b03ba53ac33290168027407479090971ff50046009801100be00747f2900700ee40a404a91a912e20ed47dd903b29ca4eaa00ec0131542017c03280138022004c005801d1fca3cb409d903c803b008400880130aea073c005805f008a00740358f631eaa0fdc7af406b8aae3f8c1df8fd5005e06ca010c0110026002c0108f1d053e3cac9b887bd0f420304011c03102f5007602183c700f6130c00e402180be0044009800b0276401401785572a12409a009c0131fc2004c78c90971fa9007e19d833504d9004e009801100be007c03480210046453c260806a8043017c009801f00d240ec01080698986023200fc011003e40ec011cf2d000640540fe9007005e20a4a0e816080433cb40fe9499200d007e008801300be007c0118f2909860cf4ab0812b01c205f409b8aa3026a0f1c99c902528ee00841f1943b05de07746f990028047008c9bc8f1c80470384261833d02fa04dc09a9561154600d40118043078e4ce4034868b28ee00848c5870907d213ec31e848700e609541bc84db266e37e46fa840d16dd01a67fe88292045008e0fe800320163fe46e79476803f017c0098011004610f407084c3067a05f409b9561154600d40958043078e007c386870b0d0a121c13a837305ce01a425680f8804710f41db805f01c2130c009833d02fa04dc09a9561154600d4008807501f6010c1e3801f0e1a1c2c01181750cf21a14243827506e60de412282e700d250bc136891b0a2206da03ac43d00be03842618013067a05f409b9561154600d40fe807500860f1c00f870d0e16008c342848704ea0dcc1bc82e700d250bc07840758022017c261800312e23eb408684ad184d004e009903b0022004c0018ff703f601d40418f8480eb004c7fb81fb0022017c4b880e101ce1ca48d790071f7600bc397810b06b6104c58340138026017c261806b81c228fc56d8417081a104c5618ae515aa2b342ce80d107fd004e02f84c301c2004c78d8fe71fe607f4035401380be004c794900303f2130c070806b841e34fc0358b2e8027017c00881fb002601d4041c2111a520dec8c480a480eb01d40fd810b041e2eda03ac97100ea4de479a407583f6130c4b880e1042234fc59784131a5237cc034837b20d60d2c06a40138022000c78f805f002225c40018fad0272042c0094065898602540708181067a00f2008c0111542408402f84c3002202540468011007b0254019929a802300447ec401d86f60bec047940880233c8400e805f010a0044a4084291fd6494c0414011810a007402f8011227e043403a4011807a1a24261833d0e121ac438681a317fa004400fc3c7006a03840be8135267250ec05b860b04e9004634484c3067a1c24358870d03462ff400580a325a210d4099817f0152007c0559547043e4a0c06f806500224e840ae852d26b1028e7d7810d202d021600e805f010a40842149252810b408402f8085003a1a24261833d0e12) (q (ReplayFast.packedGroup 6 0xac00d8083002e3c649ca83d10eaa526c1f187bd0f7e1c9c9219393003a0aac34584590df61ba43808fe10aee2aec5778aeb05f209f430f8415065e013c3ca8e490075006e7ea801500a201cc00d80150006018478c8fe103e2378a030c5c5085212fc1e590c70d5a033c72584590d06022c7eb401d9fa607c4088909280370054518801a801f1b047ea801500e600ac72584c5003a01840418017272a1d541f184dd28ee4e1470484590d063934797800f00220a52007c07f0b92141c105823d001e346a030c3b30056392c9d2811f07c601740259394803b01cc2628fd5002a026400e806500220e1c06e8fdc803b3f5400a801d00a30f8c78c8a311be5012606783db085213141e590c70d5a1e4c40880490d060142024c3db102e1ab41e5918b0e060cfc30590a900d9007603984291faa005404c84c50006018403283cb1022431c03585c51c9600740248fd680d701cc262845880cb00ac035806480c301cc04c8e4b010a0182045c3cb07ea142c74640858f2604d4262819f0d5a20441e591f90732241406d953080c33f5403980152aa2026401580650cee51dc7e9842923f225c41c9942d054a295403082bb156101fe00190d926f6436a032cf6326f63d8200dcf19283e3f8a00ac07301163f540328085011a002c7f2801b0b9a00ac005807f272a0f8c01b912f28ea163422c87fd02e602d400a83df008a0de429a8372810b01cc0458fd50016019403f80850191023603980c901150216343802b098a0212045cfd51e3200ac005806a810b556c22c406580ca3f5403980850191021e0e39474810b10a400593a524a60f8c0258fe527e646bc1ea4065810a01cc7ea804508520ec401583c71f7a05640a884290762392c72680650b120312042c073010a3f52032c00b00ca3c62042d4811fa610a41d8800b23f225c41f1925327e63f948d787bf29663d8c82d810b243901ce0398fda81070ef47ee40818b962b6a03fc3bf077a43ba038c3cb078e404a02ec3b31f064e94260842900f20f2c863800100e2017203ec4e90ea901de473902a80e754147ea4071876601e40ab856f07924e942608f83010e00041fa80ce80df0fd4043406b80964d1a034c3bf280d010625d803c804f18ac013403d83120f5a01acfb900163eda016c1871f99008621a8154803f002c80240118d82171400b400d842613f40984007800e00347ea4007805a2a8401680950066001c00893db0726007c1bd94110a6e502200fc02d012a00d400f8077001a00f4010808300fa3f9403480f6807b0eec7eb4035807a00b60068f19006a00b40208693001a001c00f80110b8e3f94005802f00c212e434783d680830034003801f002201040224035803e00340038011000600d47eb402d801a00260168f18800f00347ea80091542002400f8007001a3d7c00583f71ec50026003800d00123c62003c00d000e3f52032c1ed00c34314025c3bf1fc5001e006801f0096001c7ef404b801a002c016d0971fc1007e0068fd880270ef4abd400d801a007c00980771e39004e00f8013005a053c802402d801626c4801856322d6400200fc013001a007c00880771e42050c016837b053e3cac2b3821724d645f42958f290ebe13f42e387f928123cb489383c71e4900b62f68f26803f004402580610b8e00b400f81f528421cb48c6917d2aca40f2030c02d003e003403b880700c9012e016802f25861ca48d7872d231a45f494f9034805b004c00680770016201c4d8800b2abd007e00f814f203d007e005804a802700b4009800d00ee03ec009800d00ee3c82009c013001a004400f806f00d601842e394810292000ca109427202a1cb4253918d22fa44c2030c06b00220034009801f00c201ba035c011001a004c00f806f0006002c2e2937900d644d2037c04b0016171ca40901f20421e74110814d0d464062025c77f2039007e009800d00ee004400f8003009601bc038806180c2172a037c02f01021cb4249800300164044031c5632981007e009800d00223fac031901f0442007c2e381652041018e00585c52042078c01780810e5a124c8de901c802700b40068077002603ec790401380de004a016c05f1ff5004e0f1802d0016004a01ac37b00c600d429b807280e300442e3800303d2559480a406f83d2000c017810f010101960179379283a40e2030c02f03ea020439491af251a00bc0fa81392189007e03b801f00c100d61bd8043006a038440c8063240e14dc1ef956680c34f3439491af02ee03fa00fc1f703ea3e32006c01f15420032011c031018e1c8a006c01f001a0254019801100460deca08853700e25022011c009003d0036006805f003e2a8400680032996404200fc01f1e3a003400f802302764012011c00d003e000c00590031ff226c4032401f803e3c8c0068003003e0044011900b0083038401a80430081008e00f800d0046002c81383f72045008e3bf9024803f003400f806100160a7c011404180c60dec29b804080c3007c01f800c80835024ab383c7019a0f7c16380b4807f4de4794401f931200360308aa1001a3fea00ec6f52829003680b806f0022007436085cb00c2025400693db07260e642f2809527b600cc05680e128460054020803f01ca4b8405a801f04da52d40c0818d098d003600e8feb0cd20c94360869b00de00442e589b100c2) (ReplayFast.packedGroup 6 0xcc91380450f8100562148005076215d40e78f191c9a056400a8fd6801f00140008007001e3c5c01992271f7e07cc00d8fc9277a1ef400c875f00c9006e000801f01d20dec02183bf000a15d41e383750036069a015c3bf00023c747ea80071f8200ac7fe934d0f8226d401e80388057000400280071f8200cc9138fe727ae00647d5401f8056007c002800b2069007e00f802b000200140038575282e00b200fc02b003e0012022c9b5008353dc7f4403d93ce0012015c4f3005500ee000800729c23f1a01cd4f71fcd00ae7ea802b2b163f7a015c001000e4244000800707ee3f0200ac3c7002900960d880048047051c00284bb28d6137407e84cf037100761bd815b00090046002800b2a92155c85d400980f20052002c01d0002002400280110006404425d92fb206626c42799038803b001400080071f9900460028fe0801b00c40934009a00600160029097000a00249409046801300040038fc0800b00140008007001200340088023004a00ec00280090002001c0068011004600949f78003003a5602012c001000e008c012803880473f047e395251f91004600680050002001c004805b1fba3f541a780751fb63f5c20e89b114163f8a006c0050002003400480110046000c01580392b0200ee5fc87bd106a018a01cc003000204847fc402b800a00240068011004649ac012cfff09b22fe2011c0050012003400880011fba12a40118fd500ea476c7f140238002003401981c9000a3f742ae8fd509d24fd2008c001000e00cc07489b11f7a3f047e48fcf069e072408d84e90aba4c441f187ed294e3e942ef894e801b002400280011e3a001c0018f171e323c9478f8bf913621ef4a5f8f2a8013001400491d500ed0026002800901224002004c001000e428c0209120800b0044002800926f2003200ec4e900ad00360068011000a00247ed8045000226c4025801c801b0044002800926f2003a004cffd000212b4006805f00860f1c1bd837509fa0024090400d800212b400190cb00860f1c4d8837b06ea435c27e93ff0f821f540c74005800a0044006802326f23f7a011c023096a00aa011c023001f00040038fbc801b00349bc90e6801b4de400792fa800b004400284ad007a4002002c001000e446c85090cf11d607dc0de924f24fe27dc3de87c1223e20d44da8715001a001200ed4d3269900460088199003a000c012937900023f5c4d888e71fbd009603c83b302ae156c21483cb01ea000402c805f008601ec7e083b300f2009493f401d9e3a4de478c4011800e0002007c001000e12ec8464009877e53549ff400180120004766400d8a4e08bc2ad800c8003002400090011322003a002c1f722cd0006000800f0aea0014008801d077a00247ea81bb0052003c0fb8e551ca2401c25093bd038a052c92f94df0f7a0bd41948753032a064401d84e727cd0016009801d00123f540dd8029001e07dc72a8e51200a12849de87ad24be537c0e287bd0f76137c27382f50432001401c95950ea60644023842326c100760048ffe8003007403c8053085201241e383b302a2156c007857500a2142c02780011f0620f432f80091faa003c0fb857b09265664803405380123f540dd8029001e07dc7fe8563095a53fc92f87bd063620d43a9875f298e4a5c0c8939b1fce197c091404f80123f540dd8009009d01460048fd501120024802404fa7be3f02024c00900bd00760048fd5003a3c7402a80d71f81007600e80091faa003c78e80290aea40140248fff0022207480340499ca6038c39387bd29fe49a44dc8ffd200e47e42e28048801f003c0048ecc8037085c016400f8012400c004801d003d00061d98f83274a0f2c03c805d1496000412e80ad24124582004c00f003600249bc8ed8805707441eb400980124de4015403f80065424805402b807e006c004802b005a027402780930305013ea829024806b536401a402b80124de400d80092a0a4094028902d077a014c79483bd07a21efc92187bd0ea600ac9ca83e3009d014e015933c80a3006c01f9505204a40e475684c100ce006c0048f29005650840fa872d0e5237cc3ab924307c6014201fd37b00363b6401f80090036014c04e937900c101960768fbe80c34dc43de9503225e4092029c02b077e4e549b887bd0f764de41f19503204a4e948168053140e3eda029c34f1c61013e0309474807f00fc027800e807f0efc00d800903ae00fa027cec1005e006c1df88211db1006e005804f00363b6a027c4f3001d006e00e801b0006002c809401b8016013c009801b001200acacf81dd07a2014c9ca404f8036013c2ba81cf001603241d88079078e10a40a8856b033613049298171218e01ba00dc01d0036002c795406183ba0142029c3e30f7a1efc3a9924300a306ec029404f80160074a829026803b13cc004401b8012006c0f1813b001615d493087270f7a00740168bf9205e155c93b903c803b37cc1f1813b0762002caa491f9205d006e004813b0016078ca4c9026802f10a400ac08702a1003e76480099faa0054004808300fa3f82004c00900e602748978009001e3f947ea80151fc23c647de84bd03e21cba004c0731c96130400b80671faa0054004401780e613040078fe51faa0054015804b272a0f8c9d2809909720202007c073001e02748978fd5002a003c04e86c100e6)))) (q (q (ReplayFast.packedGroup 4 0x3fea00bc0011f5d0056000901e802700047e2401180024062007c001202d00360008ed08013000480e400580023f62001cf21000300340048005001640140178003204e0004003949f088500360018009001e001400590051e56409c4f38ff5022a0032007c009000a002c2ba80011e562a840164003801e000ca1087270f7a49fc00780030002001c00480050016078c85380112aca4302001c009000a002c7958009000a002c0008033244e3fd400780070aea00b425d8003002640bc1e787c30ea2006401a4003800a15d4004800b000601e473583b1039e01c400b400f801205bc002400980d200ac004800f003600540a384c90976007c0028001003a0dec6e685c713ce06e200dc009001e00ac00084bb077e007c1e787c10faa006c00e804306f60f1c8ca8374803b00c401f401ba9c23f6a00ac009001e12ec0a3801f0002026c001802506f63c7a007c00900560efc01d40098056003c0048015000a00040199227077e007c2ba81cf09760f3c3e089b50036010c1bd8027010e00c4011401b800a00040199227000601047eb4015801e00240018147003e000404d84bb003a3c7a004c00f028e00141d8801f0aea073c00084290006005400d804306f6009c1e38009000a002c10f809b0249006e0078003002a00140008f1f24fe) (ReplayFast.packedGroup 3 0x4400580050012008c00d4011801e006c1f28027000a00540088013003e005c010811b00110086000821f0041007e007801b002a009c008801309620f949b587cb09260014015800f002612c41f2936b0f964634002801f0029004600d8005001e001c00693330f3e00440168016802325c490c8010805b006c00793330f4e4634249801f00574c44004401f806e566c00f4027802a003c0028003004e0134009402780060014003800d03c6135a012c1fd02260834522402387ca0502010c4b10032279c1da801d022a2f2c264935f08fa279c010401993ce006200fc167003900060008220803b00047f5401b8002)) (q (ReplayFast.packedGroup 2 0x4ac400a40198002000c00294bb00360a640f193cd0e5a46340ec939b0041000600f800f0002005c00c80228003007c00780330002007491380238012158c00287230035000600f800f000e00040094021802a002c0044001820e001419182ab01d60a6ca3a820b0016005410f800117860a845e0401f887a) (q (ReplayFast.packedGroup 1 0x4044800c80070034000c0070002005c009800f0022002c04d8003000a00940044017800e000404d80030026006400b8105000a078c522820d0016) (ReplayFast.packedGroup 0 0x1400180010029000e00280030376006c0018029000a002c05780088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31778 : (runProg 6 (evenMask 217) (s31778,get4 s31778 0) p31778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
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
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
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
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h71 h74 h78 h82 h85 h88 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R (R (R Z7133 u7 7) u71 71) u98 98),(R u1 Z3 1)⟩,⟨(R u18 Z1113 18),(R Z4659 u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R Z2221 u108 108),(R (R Z5152 u36 36) u78 78),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),(R Z5847 u56 56),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4052 u78 78),Z7383,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1403 27),(R Z4797 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,Z5292,Z2420,Z2420⟩,⟨Z3195,(R (R Z6454 u88 88) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z669 u78 78),Z4260,(R (R Z7733 u98 98) u104 104),(R Z669 u78 78)⟩,⟨(R u27 Z1570 27),(R Z4914 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2616,(R Z5413 u56 56),Z2616,Z2616⟩,⟨Z3310,(R Z6847 u98 98),Z3310,Z3310⟩⟩,⟨⟨(R Z829 u78 78),Z4470,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5065 u78 78),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2781,(R Z5604 u56 56),Z2781,Z2781⟩,⟨Z3578,Z7004,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R (R (R Z7151 u7 7) u71 71) u104 104),(R u65 Z32 65)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4692,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2285 37),(R Z5171 u78 78),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z5982 u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z406,(R Z4108 u56 56),(R Z7447 u98 98),Z406⟩,⟨(R Z1494 u85 85),(R Z4820 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2440 44),Z5326,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3211,(R Z6554 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4304,(R Z7759 u98 98),Z724⟩,⟨Z1617,Z4939,Z1617,Z1617⟩,⟨Z2651,(R Z5460 u56 56),Z2651,Z2651⟩,⟨Z3353,(R (R (R Z6893 u7 7) u71 71) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z954 27),(R Z4516 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1896 101),(R (R Z5084 u56 56) u78 78),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2817,Z5690,Z2817,Z2817⟩,⟨Z3633,Z7032,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3986 u8 8),Z7296,(R u65 Z117 65)⟩,⟨Z1307,(R (R Z4751 u8 8) u78 78),Z1307,Z1307⟩,⟨Z2339,(R Z5190 u78 78),Z2339,Z2339⟩,⟨Z3105,Z6094,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z518 27),(R Z4160 u78 78),Z7488,(R u27 Z518 27)⟩,⟨Z1511,(R (R Z4863 u8 8) u36 36),Z1511,Z1511⟩,⟨Z2465,(R Z5353 u36 36),Z2465,Z2465⟩,⟨Z3264,(R (R Z6713 u7 7) u71 71),Z3264,Z3264⟩⟩,⟨⟨(R Z774 u71 71),Z4352,(R Z7810 u104 104),(R Z774 u71 71)⟩,⟨(R Z1653 u88 88),Z4994,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2686,Z5492,Z2686,Z2686⟩,⟨Z3458,Z6930,Z3458,Z3458⟩⟩,⟨⟨Z1008,(R Z4564 u36 36),Z1008,Z1008⟩,⟨(R u37 Z1969 37),(R Z5103 u78 78),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2886,(R Z5754 u36 36),Z2886,Z2886⟩,⟨Z3694,(R (R (R Z7072 u7 7) u71 71) u98 98),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z180,(R Z4020 u8 8),Z7349,Z180⟩,⟨(R u91 Z1387 91),(R Z4775 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z5240,Z2382,Z2382⟩,⟨Z3160,(R (R Z6150 u7 7) u71 71),Z3160,Z3160⟩⟩,⟨⟨(R u74 Z602 74),Z4210,(R (R Z7663 u88 88) u104 104),(R u74 Z602 74)⟩,⟨Z1537,(R Z4888 u8 8),Z1537,Z1537⟩,⟨Z2553,(R (R Z5378 u36 36) u56 56),Z2553,Z2553⟩,⟨Z3294,Z6770,Z3294,Z3294⟩⟩,⟨⟨(R Z802 u8 8),Z4412,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1765,Z5033,Z1765,Z1765⟩,⟨(R u37 Z2708 37),(R Z5562 u56 56),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3524,(R Z6979 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u21 Z1097 21),Z4614,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2112,(R Z5124 u78 78),Z2112,Z2112⟩,⟨(R u121 Z2936 121),(R (R Z5784 u36 36) u56 56),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3786,(R (R (R Z7115 u7 7) u71 71) u88 88),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R (R Z7137 u7 7) u71 71) u104 104),(R u65 Z19 65)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z4668,(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨(R u44 Z2227 44),(R (R Z5156 u36 36) u78 78),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),(R Z5853 u56 56),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z289,Z4068,(R (R Z7424 u88 88) u98 98),Z289⟩,⟨(R u91 Z1423 91),(R Z4802 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2428,Z5300,Z2428,Z2428⟩,⟨Z3199,(R Z6494 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z675,Z4271,(R Z7738 u98 98),Z675⟩,⟨(R u91 Z1584 91),(R Z4918 u78 78),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2624,Z5431,Z2624,Z2624⟩,⟨Z3314,(R Z6859 u104 104),Z3314,Z3314⟩⟩,⟨⟨(R u18 Z896 18),Z4480,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u37 Z1878 37),(R Z5070 u78 78),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2791,Z5644,Z2791,Z2791⟩,⟨Z3593,(R Z7011 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3881,(R (R Z7162 u7 7) u71 71),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1206,Z4708,Z1206,Z1206⟩,⟨(R u101 Z2304 101),(R Z5175 u78 78),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6022,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4122 u78 78),(R Z7453 u104 104),(R u65 Z443 65)⟩,⟨(R Z1499 u85 85),(R Z4838 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2444,Z5337,Z2444,Z2444⟩,⟨Z3239,Z6600,Z3239,Z3239⟩⟩,⟨⟨(R Z745 u7 7),Z4316,(R Z7773 u104 104),(R Z745 u7 7)⟩,⟨Z1624,(R Z4948 u56 56),Z1624,Z1624⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z5469 u36 36) u56 56),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3375,(R (R Z6898 u7 7) u71 71),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z971 91),Z4530,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R Z5089 u78 78),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2834,Z5699,Z2834,Z2834⟩,⟨Z3641,(R (R Z7057 u7 7) u71 71),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3994 u8 8),Z7302,(R Z139 u71 71)⟩,⟨(R Z1355 u82 82),(R (R Z4756 u8 8) u78 78),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2348,(R Z5198 u36 36),Z2348,Z2348⟩,⟨(R u57 Z3118 57),(R (R (R Z6121 u7 7) u71 71) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4168 u78 78),(R Z7640 u88 88),(R u91 Z544 91)⟩,⟨Z1516,(R Z4869 u8 8),Z1516,Z1516⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5359 u56 56),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3270,(R (R (R Z6736 u7 7) u71 71) u88 88),Z3270,Z3270⟩⟩,⟨⟨Z778,Z4360,Z7834,Z778⟩,⟨(R Z1657 u88 88),Z4999,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2690,Z5507,Z2690,Z2690⟩,⟨Z3465,Z6940,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R (R Z4576 u36 36) u56 56),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u101 Z1996 101),(R Z5107 u78 78),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z5761 u36 36),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3746,(R (R Z7077 u7 7) u71 71),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z186,(R Z4028 u8 8),(R Z7356 u98 98),Z186⟩,⟨(R u91 Z1391 91),(R Z4781 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2394,Z5245,Z2394,Z2394⟩,⟨Z3174,(R (R Z6162 u7 7) u71 71),Z3174,Z3174⟩⟩,⟨⟨(R Z616 u108 108),Z4224,(R Z7675 u88 88),(R Z616 u108 108)⟩,⟨(R Z1549 u78 78),(R (R Z4900 u8 8) u56 56),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u18 Z2560 18),(R Z5386 u56 56),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3298,(R (R Z6819 u88 88) u98 98),Z3298,Z3298⟩⟩,⟨⟨Z810,Z4428,Z810,Z810⟩,⟨(R Z1788 u36 36),Z5039,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2729 101),(R Z5577 u56 56),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3548,Z6986,Z3548,Z3548⟩⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),Z4624,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u74 Z2162 74),(R Z5132 u78 78),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2941 121),(R Z5807 u56 56),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3795,(R (R Z7119 u7 7) u71 71),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7142 u7 7) u71 71),(R u65 Z23 65)⟩,⟨(R (R Z1147 u82 82) u88 88),(R Z4678 u56 56),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u44 Z2235 44),(R Z5163 u78 78),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2978 121),(R Z5863 u56 56),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4080,(R Z7430 u88 88),(R Z297 u78 78)⟩,⟨(R u91 Z1427 91),(R Z4806 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,(R Z5307 u56 56),Z2432,Z2432⟩,⟨Z3203,Z6518,Z3203,Z3203⟩⟩,⟨⟨Z685,Z4284,(R (R Z7743 u98 98) u104 104),Z685⟩,⟨(R u91 Z1591 91),Z4924,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2636,(R Z5444 u36 36),Z2636,Z2636⟩,⟨Z3321,Z6877,Z3321,Z3321⟩⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z4490,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5075 u78 78),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2797,(R Z5669 u36 36),Z2797,Z2797⟩,⟨Z3602,(R Z7015 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3888,(R (R Z7166 u7 7) u71 71),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4722,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2313 101),(R Z5180 u78 78),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,Z6040,Z3074,Z3074⟩⟩,⟨⟨(R u74 Z501 74),(R Z4140 u78 78),(R Z7467 u104 104),(R u74 Z501 74)⟩,⟨Z1503,(R (R Z4845 u8 8) u56 56),Z1503,Z1503⟩,⟨(R u44 Z2448 44),Z5341,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3247,(R Z6624 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z753,Z4326,Z7789,Z753⟩,⟨Z1629,Z4967,Z1629,Z1629⟩,⟨Z2677,Z5474,Z2677,Z2677⟩,⟨Z3433,(R Z6920 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u91 Z980 91),Z4542,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1939 101),(R Z5093 u78 78),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2841,Z5705,Z2841,Z2841⟩,⟨Z3651,(R (R Z7062 u7 7) u71 71),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4004 u8 8),(R Z7332 u88 88),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1378 91),(R (R Z4761 u8 8) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z5213,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3138 121),(R (R (R Z6129 u7 7) u71 71) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4178 u78 78),(R (R Z7647 u88 88) u98 98),(R u91 Z558 91)⟩,⟨Z1522,(R Z4875 u8 8),Z1522,Z1522⟩,⟨(R (R Z2487 u104 104) u108 108),Z5366,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3277,(R (R (R Z6740 u7 7) u71 71) u104 104),Z3277,Z3277⟩⟩,⟨⟨Z784,Z4380,Z7842,Z784⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5013 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2694,Z5523,Z2694,Z2694⟩,⟨Z3475,Z6944,Z3475,Z3475⟩⟩,⟨⟨(R (R Z1041 u82 82) u88 88),Z4592,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5112 u78 78),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2923 57),(R Z5772 u36 36),(R u57 Z2923 57),(R u57 Z2923 57)⟩,⟨Z3752,(R (R Z7081 u7 7) u71 71),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z190,(R (R Z4036 u8 8) u56 56),(R Z7361 u98 98),Z190⟩,⟨(R u27 Z1395 27),(R Z4786 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2406,Z5253,Z2406,Z2406⟩,⟨Z3181,(R Z6256 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z628,(R Z4240 u56 56),(R Z7682 u88 88),Z628⟩,⟨Z1553,(R Z4904 u78 78),Z1553,Z1553⟩,⟨(R Z2588 u98 98),(R Z5399 u56 56),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3302,(R Z6825 u88 88),Z3302,Z3302⟩⟩,⟨⟨Z820,Z4446,Z820,Z820⟩,⟨Z1812,Z5044,Z1812,Z1812⟩,⟨(R u101 Z2740 101),(R Z5582 u56 56),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3566,(R Z6992 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1105 21),(R Z4636 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2181,(R Z5136 u78 78),Z2181,Z2181⟩,⟨(R u121 Z2945 121),Z5817,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3813,(R (R Z7124 u7 7) u71 71),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R (R (R Z7147 u7 7) u71 71) u104 104),(R u65 Z28 65)⟩,⟨Z1155,Z4684,Z1155,Z1155⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5167 u78 78),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2982 121),(R Z5870 u56 56),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z4096,Z7440,(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨Z1447,(R Z4811 u8 8),Z1447,Z1447⟩,⟨(R u44 Z2436 44),Z5315,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3207,(R (R Z6538 u98 98) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z692 u10 10),Z4296,(R (R Z7747 u98 98) u104 104),(R Z692 u10 10)⟩,⟨(R u91 Z1598 91),Z4931,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,(R Z5450 u56 56),Z2644,Z2644⟩,⟨Z3339,(R (R (R Z6889 u7 7) u71 71) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u18 Z909 18),Z4504,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 Z1892 101),(R Z5079 u78 78),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,Z5680,Z2803,Z2803⟩,⟨Z3616,Z7027,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3978 u8 8) u78 78),(R (R Z7170 u7 7) u71 71),(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4730,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R Z5185 u78 78),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,Z6078,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4150 u36 36) u78 78),Z7478,(R u74 Z509 74)⟩,⟨Z1507,(R Z4853 u8 8),Z1507,Z1507⟩,⟨(R u44 Z2452 44),Z5349,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3259,Z6666,Z3259,Z3259⟩⟩,⟨⟨Z763,Z4342,(R Z7804 u104 104),Z763⟩,⟨Z1642,Z4985,Z1642,Z1642⟩,⟨Z2681,Z5481,Z2681,Z2681⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨(R u18 Z1000 18),Z4550,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1958,(R Z5099 u78 78),Z1958,Z1958⟩,⟨Z2855,Z5737,Z2855,Z2855⟩,⟨Z3670,(R (R Z7066 u7 7) u71 71),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4012 u8 8) u36 36),(R Z7338 u88 88),Z174⟩,⟨(R u91 Z1382 91),(R (R Z4766 u8 8) u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2378 u78 78),Z5227,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3149 121),(R (R Z6134 u7 7) u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4186 u78 78),(R Z7657 u88 88),(R Z586 u10 10)⟩,⟨Z1528,(R Z4883 u8 8),Z1528,Z1528⟩,⟨(R u121 Z2529 121),Z5372,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3290 u56 56),(R (R Z6745 u7 7) u71 71),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z796,Z4398,Z796,Z796⟩,⟨(R (R Z1733 u36 36) u38 38),Z5021,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2699,(R Z5528 u56 56),Z2699,Z2699⟩,⟨Z3496,(R (R Z6974 u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4600,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u57 Z2067 57),(R Z5119 u78 78),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R Z5777 u36 36),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3775,(R (R (R (R Z7110 u7 7) u71 71) u88 88) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4044 u8 8),(R Z7372 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1399 27),(R Z4790 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R Z5281 u56 56),Z2415,Z2415⟩,⟨Z3188,Z6306,Z3188,Z3188⟩⟩,⟨⟨(R Z643 u5 5),Z4248,(R Z7694 u98 98),(R Z643 u5 5)⟩,⟨(R u27 Z1560 27),(R Z4909 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2592 u82 82) u98 98),Z5406,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3306,(R (R Z6840 u98 98) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R Z824 u78 78),Z4458,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1817,Z5054,Z1817,Z1817⟩,⟨(R (R Z2776 u38 38) u56 56),Z5591,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3572,(R Z6997 u98 98),Z3572,Z3572⟩⟩,⟨⟨Z1109,Z4648,Z1109,Z1109⟩,⟨Z2214,(R Z5146 u78 78),Z2214,Z2214⟩,⟨(R u57 Z2949 57),(R Z5839 u56 56),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3820,(R (R (R Z7128 u7 7) u71 71) u98 98),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R (R (R Z7134 u7 7) u71 71) u98 98),(R u1 Z9 1)⟩,⟨(R u18 Z1114 18),(R Z4660 u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2222,(R (R (R Z5153 u36 36) u56 56) u78 78),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R Z5848 u56 56),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4055,Z7384,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1404 27),(R Z4799 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,Z5293,Z2424,Z2424⟩,⟨Z3196,(R (R Z6456 u88 88) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z670,Z4264,(R Z7735 u98 98),Z670⟩,⟨(R u27 Z1571 27),(R Z4915 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2618,Z5415,Z2618,Z2618⟩,⟨Z3311,Z6851,Z3311,Z3311⟩⟩,⟨⟨(R u65 Z872 65),Z4472,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5066 u78 78),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2783,Z5633,Z2783,Z2783⟩,⟨Z3579,Z7006,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R (R Z7159 u7 7) u71 71),(R u65 Z33 65)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4696 u56 56),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u37 Z2287 37),(R Z5172 u78 78),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z5986,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4112,(R Z7448 u98 98),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1495 u85 85),(R (R Z4822 u8 8) u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2441 44),Z5327,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3219,(R Z6556 u98 98),Z3219,Z3219⟩⟩,⟨⟨Z728,Z4307,(R Z7761 u98 98),Z728⟩,⟨Z1620,Z4940,Z1620,Z1620⟩,⟨Z2656,(R Z5465 u36 36),Z2656,Z2656⟩,⟨Z3359,(R (R Z6895 u7 7) u71 71),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z964 91),Z4520,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1897 101),(R Z5085 u78 78),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,Z5691,Z2824,Z2824⟩,⟨Z3635,Z7033,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3988 u8 8),(R Z7297 u98 98),(R u65 Z118 65)⟩,⟨(R Z1330 u10 10),(R (R Z4752 u8 8) u78 78),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2341,(R Z5191 u78 78),Z2341,Z2341⟩,⟨(R u57 Z3106 57),(R (R Z6106 u7 7) u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4162 u78 78),(R (R Z7633 u88 88) u98 98),(R u27 Z522 27)⟩,⟨Z1512,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1512,Z1512⟩,⟨Z2471,Z5354,Z2471,Z2471⟩,⟨Z3265,(R Z6719 u88 88),Z3265,Z3265⟩⟩,⟨⟨(R Z775 u71 71),(R Z4354 u56 56),(R Z7811 u104 104),(R Z775 u71 71)⟩,⟨(R Z1654 u88 88),Z4995,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2687,Z5493,Z2687,Z2687⟩,⟨Z3460,(R Z6934 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z1014,(R Z4566 u36 36),Z1014,Z1014⟩,⟨(R u37 Z1970 37),(R Z5104 u78 78),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2887,(R Z5755 u36 36),Z2887,Z2887⟩,⟨Z3696,(R (R Z7073 u7 7) u71 71),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z181,(R Z4022 u8 8),Z7350,Z181⟩,⟨(R u91 Z1388 91),(R Z4776 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z5241,Z2388,Z2388⟩,⟨Z3166,(R (R Z6154 u7 7) u71 71),Z3166,Z3166⟩⟩,⟨⟨(R u74 Z603 74),Z4212,(R (R Z7665 u88 88) u104 104),(R u74 Z603 74)⟩,⟨Z1539,(R (R Z4890 u8 8) u56 56),Z1539,Z1539⟩,⟨(R u18 Z2554 18),(R Z5379 u36 36),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3295,(R Z6771 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R Z803 u8 8),Z4416,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1782,Z5034,Z1782,Z1782⟩,⟨(R u37 (R u21 Z2710 21) 37),Z5567,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3525,(R Z6980 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u21 Z1098 21),Z4616,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2117,(R Z5127 u78 78),Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z5789,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3789,(R (R (R Z7116 u7 7) u71 71) u88 88),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R (R Z7139 u7 7) u71 71),(R u65 Z20 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z4670,(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨(R u44 Z2229 44),(R Z5159 u78 78),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),Z5854,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4070,(R (R Z7426 u88 88) u104 104),(R Z294 u78 78)⟩,⟨(R u91 Z1424 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R Z5303 u56 56),Z2429,Z2429⟩,⟨Z3200,(R Z6496 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z679,Z4272,(R Z7739 u98 98),Z679⟩,⟨(R u91 Z1585 91),(R Z4919 u78 78),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,Z5432,Z2626,Z2626⟩,⟨Z3315,Z6869,Z3315,Z3315⟩⟩,⟨⟨(R u18 Z898 18),Z4484,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1879 37),(R Z5071 u78 78),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2792,Z5650,Z2792,Z2792⟩,⟨Z3595,(R Z7012 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R (R Z7163 u7 7) u71 71),(R u1 Z39 1)⟩,⟨Z1212,(R Z4712 u56 56),Z1212,Z1212⟩,⟨(R u101 Z2307 101),(R Z5176 u78 78),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6030 u7 7) u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4128 u78 78),(R Z7462 u104 104),(R u65 Z450 65)⟩,⟨Z1500,(R (R Z4839 u8 8) u36 36),Z1500,Z1500⟩,⟨Z2445,Z5338,Z2445,Z2445⟩,⟨Z3240,(R Z6616 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z747,Z4320,(R Z7774 u104 104),Z747⟩,⟨Z1626,Z4949,Z1626,Z1626⟩,⟨Z2674,(R Z5471 u36 36),Z2674,Z2674⟩,⟨Z3376,(R (R Z6899 u7 7) u71 71),Z3376,Z3376⟩⟩,⟨⟨(R u91 Z973 91),Z4532,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1902 101),(R Z5090 u78 78),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2837,(R Z5702 u56 56),Z2837,Z2837⟩,⟨Z3642,(R (R (R Z7058 u7 7) u71 71) u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R Z3996 u8 8),Z7303,Z141⟩,⟨(R u27 Z1363 27),(R (R Z4757 u8 8) u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2350 u38 38),Z5199,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3132 121),(R (R (R Z6122 u7 7) u71 71) u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4170 u78 78),(R (R Z7643 u88 88) u98 98),(R u91 Z548 91)⟩,⟨Z1517,(R Z4870 u8 8),Z1517,Z1517⟩,⟨(R Z2484 u108 108),Z5360,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3271,(R (R Z6737 u7 7) u71 71),Z3271,Z3271⟩⟩,⟨⟨Z780,Z4364,Z7836,Z780⟩,⟨(R Z1658 u88 88),Z5000,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2691,Z5509,Z2691,Z2691⟩,⟨Z3469,Z6941,Z3469,Z3469⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),(R Z4580 u36 36),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u101 Z1998 101),(R Z5108 u78 78),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z5765 u36 36),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3747,(R (R Z7078 u7 7) u71 71),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z187,(R Z4032 u8 8),(R Z7358 u98 98),Z187⟩,⟨(R u91 Z1392 91),(R Z4782 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,Z5249,Z2401,Z2401⟩,⟨Z3178,(R (R Z6164 u7 7) u71 71),Z3178,Z3178⟩⟩,⟨⟨Z618,Z4226,(R Z7676 u88 88),Z618⟩,⟨(R Z1550 u78 78),(R Z4901 u8 8),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2562,Z5388,Z2562,Z2562⟩,⟨Z3299,(R (R Z6821 u88 88) u104 104),Z3299,Z3299⟩⟩,⟨⟨Z811,(R Z4432 u36 36),Z811,Z811⟩,⟨(R Z1789 u36 36),Z5040,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u101 Z2732 101),Z5578,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3550,Z6988,Z3550,Z3550⟩⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),Z4626,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5133 u78 78),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2942 121),(R Z5811 u56 56),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3799,(R (R (R Z7120 u7 7) u71 71) u104 104),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R (R Z7143 u7 7) u71 71),(R u65 Z24 65)⟩,⟨Z1148,(R Z4679 u56 56),Z1148,Z1148⟩,⟨(R u44 Z2236 44),(R Z5164 u78 78),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2979 121),(R Z5864 u56 56),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4084 u36 36),(R Z7431 u88 88),(R Z298 u78 78)⟩,⟨(R u91 Z1428 91),(R Z4807 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,(R Z5308 u56 56),Z2433,Z2433⟩,⟨Z3204,Z6522,Z3204,Z3204⟩⟩,⟨⟨Z686,Z4288,(R (R Z7744 u98 98) u104 104),Z686⟩,⟨(R u91 Z1592 91),Z4925,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z5445,Z2639,Z2639⟩,⟨Z3322,Z6880,Z3322,Z3322⟩⟩,⟨⟨(R u18 (R Z905 u17 17) 18),Z4496,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨(R u101 Z1889 101),(R Z5076 u78 78),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,Z5675,Z2800,Z2800⟩,⟨Z3613,Z7022,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3890,(R (R Z7167 u7 7) u71 71),(R u65 Z62 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4724,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),(R Z5182 u78 78),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3089,(R Z6064 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R Z4142 u78 78),Z7474,(R (R u74 Z506 74) u78 78)⟩,⟨Z1504,(R Z4846 u8 8),Z1504,Z1504⟩,⟨Z2449,Z5345,Z2449,Z2449⟩,⟨Z3251,(R Z6626 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z754,Z4328,Z7790,Z754⟩,⟨Z1631,Z4979,Z1631,Z1631⟩,⟨Z2678,Z5478,Z2678,Z2678⟩,⟨Z3437,Z6921,Z3437,Z3437⟩⟩,⟨⟨(R u91 Z982 91),Z4544,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1940 101),(R Z5095 u78 78),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2850,(R Z5710 u36 36),Z2850,Z2850⟩,⟨Z3661,(R (R Z7063 u7 7) u71 71),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4006 u8 8),(R (R Z7333 u88 88) u98 98),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1379 91),(R (R Z4762 u8 8) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2367,Z5214,Z2367,Z2367⟩,⟨(R u121 Z3142 121),(R (R (R Z6130 u7 7) u71 71) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z560,(R Z4180 u78 78),(R (R Z7648 u88 88) u98 98),Z560⟩,⟨Z1524,(R Z4876 u8 8),Z1524,Z1524⟩,⟨(R u57 Z2490 57),(R Z5369 u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3280,(R (R Z6742 u7 7) u71 71),Z3280,Z3280⟩⟩,⟨⟨Z787,(R Z4384 u36 36),Z7848,Z787⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5014 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2695,Z5525,Z2695,Z2695⟩,⟨Z3489,(R Z6971 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u21 Z1044 21),Z4594,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5113 u78 78),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2925 57),(R Z5774 u36 36),(R u57 Z2925 57),(R u57 Z2925 57)⟩,⟨Z3753,(R (R (R Z7107 u7 7) u71 71) u88 88),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z191,(R Z4038 u8 8),Z7365,Z191⟩,⟨(R u27 Z1396 27),(R Z4787 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z5255,Z2411,Z2411⟩,⟨Z3183,Z6270,Z3183,Z3183⟩⟩,⟨⟨Z634,Z4242,(R Z7688 u98 98),Z634⟩,⟨(R u27 Z1554 27),(R Z4905 u78 78),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2589 u82 82),Z5400,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3303,(R Z6829 u98 98),Z3303,Z3303⟩⟩,⟨⟨Z821,Z4448,Z821,Z821⟩,⟨Z1813,Z5045,Z1813,Z1813⟩,⟨(R Z2748 u85 85),Z5587,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3568,(R (R Z6993 u98 98) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u18 Z1106 18),Z4640,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z2185,(R Z5140 u78 78),Z2185,Z2185⟩,⟨Z2946,Z5820,Z2946,Z2946⟩,⟨Z3814,(R (R Z7125 u7 7) u71 71),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R (R (R Z7148 u7 7) u71 71) u104 104),(R u65 Z29 65)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4686,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2276,(R (R Z5168 u56 56) u78 78),Z2276,Z2276⟩,⟨Z2998,(R Z5871 u56 56),Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),Z4098,Z7441,(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨(R u21 Z1455 21),(R Z4812 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2437,Z5316,Z2437,Z2437⟩,⟨Z3208,(R (R Z6540 u98 98) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z694 u10 10),(R Z4298 u56 56),(R Z7755 u98 98),(R Z694 u10 10)⟩,⟨Z1606,Z4932,Z1606,Z1606⟩,⟨Z2646,Z5452,Z2646,Z2646⟩,⟨Z3341,(R (R Z6890 u7 7) u71 71),Z3341,Z3341⟩⟩,⟨⟨Z936,Z4506,Z936,Z936⟩,⟨(R u101 Z1893 101),(R Z5081 u78 78),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2804,Z5684,Z2804,Z2804⟩,⟨Z3619,Z7029,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3980 u8 8) u78 78),(R (R Z7171 u7 7) u71 71),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4732,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,(R (R Z5187 u56 56) u78 78),Z2325,Z2325⟩,⟨(R Z3101 u108 108),Z6084,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R Z4152 u36 36) u78 78),Z7481,(R (R u74 Z510 74) u78 78)⟩,⟨Z1508,(R Z4857 u8 8),Z1508,Z1508⟩,⟨(R u44 Z2453 44),Z5350,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3260,Z6670,Z3260,Z3260⟩⟩,⟨⟨(R Z771 u71 71),Z4344,(R Z7805 u104 104),(R Z771 u71 71)⟩,⟨Z1644,Z4986,Z1644,Z1644⟩,⟨Z2683,(R Z5484 u56 56),Z2683,Z2683⟩,⟨Z3451,Z6927,Z3451,Z3451⟩⟩,⟨⟨(R u18 Z1001 18),Z4552,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1959 37),(R Z5100 u78 78),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2856,(R Z5748 u56 56),Z2856,Z2856⟩,⟨Z3689,(R (R Z7067 u7 7) u71 71),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z175,(R Z4014 u8 8),(R Z7341 u88 88),Z175⟩,⟨(R u91 Z1383 91),(R (R Z4767 u8 8) u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2379 u78 78),Z5228,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3150 121),(R (R Z6136 u7 7) u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4188 u78 78),(R Z7658 u88 88),(R u74 Z592 74)⟩,⟨Z1530,(R (R Z4885 u8 8) u56 56),Z1530,Z1530⟩,⟨Z2537,(R Z5374 u36 36),Z2537,Z2537⟩,⟨Z3291,(R (R Z6746 u7 7) u71 71),Z3291,Z3291⟩⟩,⟨⟨(R Z799 u8 8),Z4404,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5022,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2700,Z5529,Z2700,Z2700⟩,⟨Z3510,(R Z6976 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4604,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u121 Z2093 121),(R Z5120 u78 78),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z5779 u36 36) u56 56),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3780,(R (R (R Z7112 u7 7) u71 71) u88 88),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4046 u8 8),(R Z7373 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1400 27),(R Z4792 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2416,Z5282,Z2416,Z2416⟩,⟨Z3192,(R Z6310 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z665 u78 78),Z4250,(R Z7695 u98 98),(R Z665 u78 78)⟩,⟨(R u27 Z1564 27),(R Z4910 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z5408 u56 56),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3307,(R Z6842 u98 98),Z3307,Z3307⟩⟩,⟨⟨(R Z825 u78 78),Z4460,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1854,(R Z5060 u78 78),Z1854,Z1854⟩,⟨(R (R Z2777 u38 38) u56 56),Z5593,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3574,(R Z6998 u98 98),Z3574,Z3574⟩⟩,⟨⟨Z1110,Z4650,Z1110,Z1110⟩,⟨(R Z2217 u108 108),(R (R Z5148 u36 36) u78 78),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),Z5840,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3823,(R (R (R (R Z7129 u7 7) u71 71) u98 98) u104 104),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R (R (R Z7135 u7 7) u71 71) u98 98),(R u1 Z11 1)⟩,⟨Z1115,Z4664,Z1115,Z1115⟩,⟨(R u44 Z2224 44),(R (R Z5154 u36 36) u78 78),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2956 57),(R Z5849 u56 56),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4060,Z7385,(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1421 91),(R Z4800 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2425,Z5295,Z2425,Z2425⟩,⟨Z3197,(R (R Z6462 u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z673,Z4267,(R Z7736 u98 98),Z673⟩,⟨(R u27 Z1572 27),(R Z4916 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2621,Z5416,Z2621,Z2621⟩,⟨Z3312,Z6852,Z3312,Z3312⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4476 u36 36),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5067 u78 78),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2788,Z5635,Z2788,Z2788⟩,⟨Z3589,Z7008,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R (R Z7160 u7 7) u71 71),(R u65 Z34 65)⟩,⟨Z1202,Z4700,Z1202,Z1202⟩,⟨(R u37 Z2290 37),(R Z5173 u78 78),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6006,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4116,(R Z7449 u98 98),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1496,(R Z4827 u8 8),Z1496,Z1496⟩,⟨(R u44 Z2442 44),Z5328,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3233,(R Z6562 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z731,Z4308,(R Z7764 u98 98),Z731⟩,⟨Z1621,Z4945,Z1621,Z1621⟩,⟨Z2662,(R Z5466 u36 36),Z2662,Z2662⟩,⟨Z3372,(R (R Z6896 u7 7) u71 71),Z3372,Z3372⟩⟩,⟨⟨(R u91 Z967 91),Z4524,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R Z5086 u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2829 u56 56),Z5695,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3637,(R (R Z7053 u7 7) u71 71),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3990 u8 8),(R Z7299 u104 104),(R u65 Z129 65)⟩,⟨(R u74 Z1345 74),(R (R Z4753 u8 8) u78 78),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2342,Z5193,Z2342,Z2342⟩,⟨(R u57 Z3111 57),(R (R Z6110 u7 7) u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4164 u78 78),(R Z7637 u88 88),(R u27 Z531 27)⟩,⟨Z1513,(R (R Z4865 u8 8) u36 36),Z1513,Z1513⟩,⟨Z2477,Z5356,Z2477,Z2477⟩,⟨Z3267,(R Z6723 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R Z776 u71 71),(R Z4356 u56 56),(R Z7812 u104 104),(R Z776 u71 71)⟩,⟨Z1655,Z4996,Z1655,Z1655⟩,⟨Z2688,(R Z5495 u56 56),Z2688,Z2688⟩,⟨Z3462,Z6935,Z3462,Z3462⟩⟩,⟨⟨Z1025,(R Z4568 u36 36),Z1025,Z1025⟩,⟨(R u37 Z1972 37),(R (R Z5105 u36 36) u78 78),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2890,(R (R Z5757 u36 36) u56 56),Z2890,Z2890⟩,⟨Z3727,(R (R (R Z7074 u7 7) u71 71) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z184,(R Z4024 u8 8),Z7351,Z184⟩,⟨(R u91 Z1389 91),(R Z4777 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z5242,Z2389,Z2389⟩,⟨Z3172,(R (R Z6158 u7 7) u71 71),Z3172,Z3172⟩⟩,⟨⟨(R u74 Z605 74),(R Z4216 u36 36),(R Z7673 u88 88),(R u74 Z605 74)⟩,⟨Z1541,(R (R Z4898 u8 8) u56 56),Z1541,Z1541⟩,⟨(R u18 Z2557 18),(R Z5380 u36 36),(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3296,Z6776,Z3296,Z3296⟩⟩,⟨⟨Z808,Z4420,Z808,Z808⟩,⟨(R Z1786 u36 36),Z5036,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2714 37),(R Z5568 u56 56),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3545,(R Z6982 u98 98),Z3545,Z3545⟩⟩,⟨⟨(R u21 Z1099 21),Z4620,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2128 44),(R Z5129 u78 78),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2939 121),Z5793,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3792,(R (R (R Z7117 u7 7) u71 71) u88 88),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R (R Z7140 u7 7) u71 71),(R u65 Z21 65)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z4672,(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨(R u44 Z2230 44),(R (R Z5161 u56 56) u78 78),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),(R Z5857 u56 56),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4074,(R Z7428 u88 88),(R Z295 u78 78)⟩,⟨(R u91 Z1425 91),(R Z4804 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z5304,Z2430,Z2430⟩,⟨Z3201,Z6510,Z3201,Z3201⟩⟩,⟨⟨Z680,(R Z4276 u36 36),(R Z7740 u98 98),Z680⟩,⟨(R u91 Z1586 91),Z4921,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2630,Z5441,Z2630,Z2630⟩,⟨Z3316,Z6870,Z3316,Z3316⟩⟩,⟨⟨(R u18 Z899 18),Z4486,(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R u37 Z1880 37),(R Z5072 u78 78),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2794,(R Z5659 u56 56),Z2794,Z2794⟩,⟨Z3596,(R Z7013 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3884,(R (R Z7164 u7 7) u71 71),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1223 u56 56),(R Z4716 u56 56),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2310 101),(R Z5177 u78 78),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,(R (R Z6032 u7 7) u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z488 74),(R Z4134 u78 78),(R Z7463 u104 104),(R u74 Z488 74)⟩,⟨Z1501,(R Z4840 u8 8),Z1501,Z1501⟩,⟨(R u44 Z2446 44),Z5339,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3245,(R Z6618 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R Z749 u7 7),Z4322,Z7786,(R Z749 u7 7)⟩,⟨Z1627,Z4954,Z1627,Z1627⟩,⟨Z2675,(R Z5472 u36 36),Z2675,Z2675⟩,⟨Z3378,(R (R Z6900 u7 7) u71 71),Z3378,Z3378⟩⟩,⟨⟨(R u91 Z977 91),Z4536,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1903 101),(R Z5091 u78 78),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2839,(R Z5703 u56 56),Z2839,Z2839⟩,⟨Z3645,(R (R Z7059 u7 7) u71 71),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z155,(R Z4000 u8 8),Z7304,Z155⟩,⟨(R u27 Z1371 27),(R (R (R Z4758 u8 8) u36 36) u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2351 u38 38),Z5201,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3136 121),(R (R (R Z6124 u7 7) u71 71) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4172 u78 78),(R (R (R Z7644 u88 88) u98 98) u104 104),(R u91 Z554 91)⟩,⟨Z1519,(R (R Z4872 u8 8) u56 56),Z1519,Z1519⟩,⟨(R Z2485 u104 104),Z5361,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3274,(R (R (R Z6738 u7 7) u71 71) u98 98),Z3274,Z3274⟩⟩,⟨⟨Z781,Z4368,Z7839,Z781⟩,⟨Z1659,Z5005,Z1659,Z1659⟩,⟨Z2692,Z5514,Z2692,Z2692⟩,⟨Z3470,Z6942,Z3470,Z3470⟩⟩,⟨⟨(R (R Z1038 u82 82) u88 88),(R Z4584 u36 36),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5109 u78 78),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z5770 u36 36) u56 56),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3749,(R (R Z7079 u7 7) u71 71),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z188,(R (R Z4034 u8 8) u56 56),(R Z7359 u98 98),Z188⟩,⟨(R u91 Z1393 91),(R Z4783 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,Z5251,Z2403,Z2403⟩,⟨Z3179,Z6250,Z3179,Z3179⟩⟩,⟨⟨Z621,Z4228,(R Z7678 u88 88),Z621⟩,⟨(R Z1551 u78 78),(R Z4902 u8 8),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2568,Z5390,Z2568,Z2568⟩,⟨Z3300,(R Z6823 u88 88),Z3300,Z3300⟩⟩,⟨⟨Z812,Z4440,Z812,Z812⟩,⟨Z1799,Z5042,Z1799,Z1799⟩,⟨(R u101 Z2734 101),Z5579,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3563,Z6989,Z3563,Z3563⟩⟩,⟨⟨(R u21 Z1103 21),Z4628,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2170,(R (R Z5134 u56 56) u78 78),Z2170,Z2170⟩,⟨(R u121 Z2943 121),(R Z5812 u56 56),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3810,(R (R Z7122 u7 7) u71 71),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R (R Z7144 u7 7) u71 71),(R u65 Z25 65)⟩,⟨(R u21 Z1150 21),(R Z4680 u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2239 44),(R Z5165 u78 78),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2980 121),Z5866,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z390,Z4088,(R Z7434 u98 98),Z390⟩,⟨(R u91 Z1429 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,Z5310,Z2434,Z2434⟩,⟨Z3205,Z6526,Z3205,Z3205⟩⟩,⟨⟨Z687,Z4290,(R (R Z7745 u98 98) u104 104),Z687⟩,⟨(R u91 Z1596 91),Z4929,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,Z5446,Z2641,Z2641⟩,⟨Z3326,(R (R Z6885 u7 7) u71 71),Z3326,Z3326⟩⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R Z4500 u56 56),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u101 Z1890 101),(R Z5077 u78 78),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,(R Z5676 u56 56),Z2801,Z2801⟩,⟨Z3614,Z7023,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3974 u8 8),(R (R Z7168 u7 7) u71 71),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4726,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z5183 u56 56) u78 78),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,(R Z6070 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R Z4144 u78 78),Z7475,(R (R u74 Z507 74) u78 78)⟩,⟨Z1505,(R Z4847 u8 8),Z1505,Z1505⟩,⟨Z2450,Z5347,Z2450,Z2450⟩,⟨Z3257,Z6656,Z3257,Z3257⟩⟩,⟨⟨Z757,(R Z4332 u36 36),Z7795,Z757⟩,⟨Z1635,Z4983,Z1635,Z1635⟩,⟨Z2679,Z5479,Z2679,Z2679⟩,⟨Z3441,(R Z6922 u98 98),Z3441,Z3441⟩⟩,⟨⟨Z985,Z4546,Z985,Z985⟩,⟨(R u101 Z1941 101),(R Z5096 u78 78),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2853,Z5730,Z2853,Z2853⟩,⟨Z3663,(R (R Z7064 u7 7) u71 71),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4008 u8 8),(R (R Z7335 u88 88) u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),(R (R (R Z4764 u8 8) u56 56) u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2376,Z5215,Z2376,Z2376⟩,⟨(R u121 Z3143 121),(R (R (R Z6131 u7 7) u71 71) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z565,(R Z4182 u78 78),(R (R Z7649 u88 88) u98 98),Z565⟩,⟨Z1526,(R (R Z4879 u8 8) u56 56),Z1526,Z1526⟩,⟨(R u121 Z2516 121),Z5370,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3283,(R (R Z6743 u7 7) u71 71),Z3283,Z3283⟩⟩,⟨⟨Z789,Z4392,Z789,Z789⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5017 u36 36) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2697,Z5526,Z2697,Z2697⟩,⟨Z3491,(R (R Z6972 u88 88) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4596,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5115 u78 78),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2929 57),(R (R Z5775 u36 36) u56 56),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3756,(R (R (R (R Z7108 u7 7) u71 71) u88 88) u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z192,(R Z4040 u8 8),Z7366,Z192⟩,⟨(R u27 Z1397 27),(R Z4788 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,Z5261,Z2412,Z2412⟩,⟨Z3186,Z6276,Z3186,Z3186⟩⟩,⟨⟨(R Z640 u5 5),Z4244,(R Z7691 u98 98),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),(R Z4907 u78 78),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2590 u82 82) u98 98),Z5401,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3304,Z6833,Z3304,Z3304⟩⟩,⟨⟨Z822,Z4452,Z822,Z822⟩,⟨Z1814,Z5048,Z1814,Z1814⟩,⟨Z2753,(R Z5588 u36 36),Z2753,Z2753⟩,⟨Z3569,(R Z6995 u98 98),Z3569,Z3569⟩⟩,⟨⟨(R u18 Z1107 18),Z4644,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2207,(R Z5141 u78 78),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z5824 u56 56),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3816,(R (R Z7126 u7 7) u71 71),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R (R (R Z7149 u7 7) u71 71) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4688,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),(R Z5169 u78 78),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z5958 u7 7) u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),Z4100,Z7442,(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨Z1470,(R Z4813 u8 8),Z1470,Z1470⟩,⟨Z2438,Z5318,Z2438,Z2438⟩,⟨Z3209,(R Z6548 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4300 u56 56),(R Z7756 u98 98),Z695⟩,⟨Z1608,Z4934,Z1608,Z1608⟩,⟨Z2647,Z5453,Z2647,Z2647⟩,⟨Z3351,(R (R (R Z6891 u7 7) u71 71) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u27 Z941 27),Z4508,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1894 101),(R Z5082 u78 78),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2805,Z5687,Z2805,Z2805⟩,⟨Z3620,Z7030,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3982 u8 8),(R (R Z7172 u7 7) u71 71),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4735 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R (R Z5188 u56 56) u78 78),Z2329,Z2329⟩,⟨(R Z3102 u108 108),Z6088,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R Z4154 u78 78),Z7482,(R (R u74 Z511 74) u78 78)⟩,⟨Z1509,(R (R Z4861 u8 8) u36 36),Z1509,Z1509⟩,⟨Z2455,Z5351,Z2455,Z2455⟩,⟨Z3262,Z6676,Z3262,Z3262⟩⟩,⟨⟨(R Z772 u71 71),Z4346,(R Z7806 u104 104),(R Z772 u71 71)⟩,⟨Z1648,Z4989,Z1648,Z1648⟩,⟨Z2684,Z5487,Z2684,Z2684⟩,⟨Z3452,Z6928,Z3452,Z3452⟩⟩,⟨⟨(R u18 Z1002 18),(R Z4556 u36 36),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u37 Z1960 37),(R Z5101 u78 78),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2857,(R Z5749 u56 56),Z2857,Z2857⟩,⟨Z3690,(R (R (R Z7070 u7 7) u71 71) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z176,(R Z4016 u8 8),(R Z7343 u98 98),Z176⟩,⟨(R u91 Z1384 91),(R Z4768 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2380 u78 78),(R Z5231 u56 56),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3155,(R (R (R Z6138 u7 7) u71 71) u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z593 74),Z4192,(R (R Z7661 u88 88) u104 104),(R u74 Z593 74)⟩,⟨Z1531,(R Z4886 u8 8),Z1531,Z1531⟩,⟨Z2541,(R Z5376 u36 36),Z2541,Z2541⟩,⟨Z3292,(R (R Z6747 u7 7) u71 71),Z3292,Z3292⟩⟩,⟨⟨Z800,(R Z4406 u56 56),Z800,Z800⟩,⟨(R (R Z1735 u36 36) u38 38),Z5026,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2703 37),(R Z5538 u56 56),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3517,(R Z6977 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1095,(R Z4608 u56 56),Z1095,Z1095⟩,⟨(R u121 Z2102 121),(R Z5121 u78 78),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),(R Z5780 u36 36),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3783,(R (R (R Z7113 u7 7) u71 71) u88 88),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z247,(R Z4048 u8 8),(R Z7375 u104 104),Z247⟩,⟨(R u27 Z1401 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2417,Z5285,Z2417,Z2417⟩,⟨Z3193,(R Z6312 u98 98),Z3193,Z3193⟩⟩,⟨⟨(R Z666 u78 78),Z4252,Z7702,(R Z666 u78 78)⟩,⟨(R u27 Z1565 27),(R Z4912 u78 78),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z5409,Z2594,Z2594⟩,⟨Z3308,(R Z6843 u98 98),Z3308,Z3308⟩⟩,⟨⟨(R Z826 u78 78),Z4464,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5061 u78 78),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2778 u38 38),Z5595,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3575,(R Z7000 u98 98),Z3575,Z3575⟩⟩,⟨⟨Z1111,Z4652,Z1111,Z1111⟩,⟨(R Z2219 u108 108),(R (R Z5150 u36 36) u78 78),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),Z5841,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3824,(R (R (R Z7131 u7 7) u71 71) u98 98),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3841,(R (R (R Z7136 u7 7) u71 71) u98 98),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1141,Z4666,Z1141,Z1141⟩,⟨(R u44 Z2226 44),(R (R Z5155 u36 36) u78 78),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),Z5850,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z285,Z4064,Z7392,Z285⟩,⟨(R u91 Z1422 91),(R Z4801 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,Z5296,Z2427,Z2427⟩,⟨Z3198,(R Z6480 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z674,Z4268,(R Z7737 u98 98),Z674⟩,⟨(R u91 Z1580 91),(R (R Z4917 u56 56) u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2623,(R Z5427 u56 56),Z2623,Z2623⟩,⟨Z3313,(R Z6857 u104 104),Z3313,Z3313⟩⟩,⟨⟨(R u18 Z894 18),Z4478,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z5069 u56 56) u78 78),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2790,Z5636,Z2790,Z2790⟩,⟨Z3591,(R Z7010 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R (R Z7161 u7 7) u71 71),(R u1 Z36 1)⟩,⟨Z1203,Z4704,Z1203,Z1203⟩,⟨(R u37 Z2291 37),(R (R Z5174 u56 56) u78 78),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6012,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4120,(R Z7451 u98 98),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1498 u85 85),(R (R Z4834 u8 8) u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2443,Z5333,Z2443,Z2443⟩,⟨Z3234,(R Z6564 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z737,Z4312,(R Z7771 u104 104),Z737⟩,⟨Z1622,Z4947,Z1622,Z1622⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z5467 u36 36),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3373,(R (R Z6897 u7 7) u71 71),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z970 91),Z4528,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),(R Z5088 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2830 u56 56),(R Z5698 u56 56),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3639,(R (R (R Z7056 u7 7) u71 71) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3992 u8 8),Z7301,(R u65 Z130 65)⟩,⟨(R u74 Z1352 74),(R (R Z4754 u8 8) u78 78),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2345,Z5196,Z2345,Z2345⟩,⟨(R u57 Z3112 57),(R (R Z6112 u7 7) u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4166 u78 78),(R Z7638 u88 88),(R u91 Z541 91)⟩,⟨Z1514,(R (R Z4866 u8 8) u36 36),Z1514,Z1514⟩,⟨(R (R Z2482 u104 104) u108 108),Z5358,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3268,(R (R Z6732 u7 7) u71 71),Z3268,Z3268⟩⟩,⟨⟨Z777,Z4358,(R Z7815 u104 104),Z777⟩,⟨(R Z1656 u88 88),Z4997,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2689,(R Z5505 u56 56),Z2689,Z2689⟩,⟨Z3463,(R Z6936 u98 98),Z3463,Z3463⟩⟩,⟨⟨Z1035,(R Z4572 u36 36),Z1035,Z1035⟩,⟨(R u101 Z1995 101),(R Z5106 u78 78),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2896,(R Z5759 u36 36),Z2896,Z2896⟩,⟨Z3743,(R (R Z7076 u7 7) u71 71),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z185,(R Z4026 u8 8),(R (R Z7354 u98 98) u104 104),Z185⟩,⟨(R u91 Z1390 91),(R (R Z4780 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z5244,Z2392,Z2392⟩,⟨Z3173,(R (R Z6160 u7 7) u71 71),Z3173,Z3173⟩⟩,⟨⟨Z608,Z4222,(R Z7674 u88 88),Z608⟩,⟨Z1544,(R (R Z4899 u8 8) u56 56),Z1544,Z1544⟩,⟨(R u18 Z2559 18),Z5383,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3297,(R Z6783 u98 98),Z3297,Z3297⟩⟩,⟨⟨Z809,Z4424,Z809,Z809⟩,⟨(R Z1787 u36 36),Z5037,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5572,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3546,Z6983,Z3546,Z3546⟩⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),Z4622,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u74 Z2150 74),(R Z5131 u78 78),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2940 121),Z5799,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3794,(R (R (R Z7118 u7 7) u71 71) u98 98),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7141 u7 7) u71 71),(R u65 Z22 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4676,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2233 44),(R Z5162 u78 78),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),Z5860,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z296,Z4076,(R Z7429 u88 88),Z296⟩,⟨(R u91 Z1426 91),(R Z4805 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z5305,Z2431,Z2431⟩,⟨Z3202,Z6512,Z3202,Z3202⟩⟩,⟨⟨Z681,Z4280,(R (R Z7742 u98 98) u104 104),Z681⟩,⟨(R u91 Z1590 91),Z4923,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,Z5443,Z2632,Z2632⟩,⟨Z3317,Z6873,Z3317,Z3317⟩⟩,⟨⟨(R u18 Z901 18),Z4488,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u37 Z1885 37),(R Z5073 u78 78),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2795,(R Z5665 u36 36),Z2795,Z2795⟩,⟨Z3599,(R Z7014 u104 104),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R (R Z7165 u7 7) u71 71),(R u1 Z42 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4720 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2311 101),(R Z5178 u78 78),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u44 Z3069 44),Z6038,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4138 u78 78),(R Z7464 u104 104),(R u74 Z499 74)⟩,⟨Z1502,(R Z4842 u8 8),Z1502,Z1502⟩,⟨(R u44 Z2447 44),Z5340,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3246,(R Z6622 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z751,Z4324,Z7788,Z751⟩,⟨Z1628,(R Z4962 u56 56),Z1628,Z1628⟩,⟨Z2676,Z5473,Z2676,Z2676⟩,⟨Z3380,Z6917,Z3380,Z3380⟩⟩,⟨⟨(R u91 Z979 91),(R Z4540 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1904 101),(R (R Z5092 u36 36) u78 78),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2840,(R Z5704 u56 56),Z2840,Z2840⟩,⟨Z3649,(R (R (R Z7060 u7 7) u71 71) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4002 u8 8),Z7305,(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),(R (R Z4759 u8 8) u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z5205,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z6126 u7 7) u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4176 u56 56) u78 78),(R (R Z7646 u88 88) u98 98),(R u91 Z557 91)⟩,⟨Z1520,(R Z4874 u8 8),Z1520,Z1520⟩,⟨(R (R Z2486 u104 104) u108 108),Z5362,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3276,(R (R Z6739 u7 7) u71 71),Z3276,Z3276⟩⟩,⟨⟨Z783,Z4374,Z7841,Z783⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5010,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2693,Z5516,Z2693,Z2693⟩,⟨Z3472,Z6943,Z3472,Z3472⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4588 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5111 u56 56) u78 78),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z5771 u36 36),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3750,(R (R Z7080 u7 7) u71 71),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4035 u8 8) u56 56),(R Z7360 u98 98),Z189⟩,⟨Z1394,(R Z4784 u8 8),Z1394,Z1394⟩,⟨Z2404,Z5252,Z2404,Z2404⟩,⟨Z3180,Z6251,Z3180,Z3180⟩⟩,⟨⟨Z624,Z4230,(R Z7680 u88 88),Z624⟩,⟨(R Z1552 u78 78),(R Z4903 u8 8),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2578,Z5398,Z2578,Z2578⟩,⟨Z3301,(R Z6824 u88 88),Z3301,Z3301⟩⟩,⟨⟨Z813,Z4444,Z813,Z813⟩,⟨Z1800,(R Z5043 u56 56),Z1800,Z1800⟩,⟨(R u101 Z2738 101),(R Z5581 u56 56),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3564,Z6990,Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1104 21),Z4632,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2175 44),(R Z5135 u78 78),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2944 121),(R Z5813 u56 56),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3811,(R (R Z7123 u7 7) u71 71),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R (R (R Z7146 u7 7) u71 71) u104 104),(R u65 Z27 65)⟩,⟨(R u21 Z1152 21),Z4682,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2242 44),(R Z5166 u78 78),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),(R Z5869 u56 56),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z400 u71 71) u88 88),Z4092,Z7438,(R (R Z400 u71 71) u88 88)⟩,⟨(R u91 Z1430 91),(R Z4810 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z5313,Z2435,Z2435⟩,⟨Z3206,(R Z6536 u98 98),Z3206,Z3206⟩⟩,⟨⟨Z691,Z4292,(R (R Z7746 u98 98) u104 104),Z691⟩,⟨(R u91 Z1597 91),Z4930,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,Z5449,Z2642,Z2642⟩,⟨Z3337,(R (R Z6886 u7 7) u71 71),Z3337,Z3337⟩⟩,⟨⟨(R u18 (R Z908 u17 17) 18),Z4502,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u101 Z1891 101),(R (R Z5078 u36 36) u78 78),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,Z5677,Z2802,Z2802⟩,⟨Z3615,Z7024,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3976 u8 8),(R (R Z7169 u7 7) u71 71),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4728,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),(R Z5184 u78 78),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),(R Z6072 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R Z4148 u78 78),Z7476,(R (R u74 Z508 74) u78 78)⟩,⟨Z1506,(R Z4852 u8 8),Z1506,Z1506⟩,⟨Z2451,(R Z5348 u56 56),Z2451,Z2451⟩,⟨Z3258,Z6660,Z3258,Z3258⟩⟩,⟨⟨Z760,Z4334,(R Z7803 u104 104),Z760⟩,⟨Z1636,Z4984,Z1636,Z1636⟩,⟨Z2680,Z5480,Z2680,Z2680⟩,⟨Z3443,(R Z6924 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z989,Z4548,Z989,Z989⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z5098 u56 56) u78 78),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2854,(R Z5734 u56 56),Z2854,Z2854⟩,⟨Z3665,(R (R Z7065 u7 7) u71 71),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4010 u8 8) u36 36),(R Z7337 u88 88),Z172⟩,⟨(R u91 Z1381 91),(R (R Z4765 u8 8) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u78 78),Z5221,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3144 121),(R (R (R Z6132 u7 7) u71 71) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4184 u78 78),(R (R Z7650 u88 88) u98 98),(R u44 Z583 44)⟩,⟨Z1527,(R Z4882 u8 8),Z1527,Z1527⟩,⟨(R u121 Z2523 121),Z5371,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3286 u56 56),(R (R Z6744 u7 7) u71 71),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z793,Z4396,Z793,Z793⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5018 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2698,Z5527,Z2698,Z2698⟩,⟨Z3495,(R Z6973 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4598,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5116 u78 78),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),(R Z5776 u36 36),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3763,(R (R (R Z7109 u7 7) u71 71) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z193,(R Z4042 u8 8),(R Z7371 u104 104),Z193⟩,⟨(R u27 Z1398 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R Z5270 u36 36),Z2414,Z2414⟩,⟨Z3187,(R Z6304 u88 88),Z3187,Z3187⟩⟩,⟨⟨(R Z642 u5 5),Z4246,(R Z7693 u98 98),(R Z642 u5 5)⟩,⟨(R u27 Z1559 27),(R Z4908 u78 78),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2591 u82 82) u98 98),(R Z5404 u56 56),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3305,(R Z6839 u98 98),Z3305,Z3305⟩⟩,⟨⟨Z823,(R Z4456 u56 56),Z823,Z823⟩,⟨Z1815,Z5049,Z1815,Z1815⟩,⟨Z2771,Z5589,Z2771,Z2771⟩,⟨Z3570,(R Z6996 u98 98),Z3570,Z3570⟩⟩,⟨⟨(R u18 Z1108 18),Z4646,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z2211,(R (R Z5144 u56 56) u78 78),Z2211,Z2211⟩,⟨(R u57 Z2948 57),(R Z5828 u56 56),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3817,(R (R Z7127 u7 7) u71 71),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R (R (R Z7150 u7 7) u71 71) u104 104),(R u65 Z31 65)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z4690,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2281 37),(R Z5170 u78 78),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z5970,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4104,(R (R Z7445 u98 98) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1483,(R (R Z4816 u8 8) u36 36),Z1483,Z1483⟩,⟨Z2439,(R Z5323 u56 56),Z2439,Z2439⟩,⟨Z3210,(R Z6552 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R Z697 u10 10),Z4303,(R Z7757 u98 98),(R Z697 u10 10)⟩,⟨Z1615,Z4935,Z1615,Z1615⟩,⟨Z2649,(R Z5454 u36 36),Z2649,Z2649⟩,⟨Z3352,(R (R Z6892 u7 7) u71 71),Z3352,Z3352⟩⟩,⟨⟨(R u27 Z945 27),Z4512,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1895 101),(R Z5083 u78 78),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,Z5688,Z2806,Z2806⟩,⟨Z3632,Z7031,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3984 u8 8),(R Z7295 u88 88),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4747 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2333,(R (R Z5189 u56 56) u78 78),Z2333,Z2333⟩,⟨(R Z3103 u108 108),Z6092,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z512,(R Z4156 u78 78),Z7483,Z512⟩,⟨Z1510,(R (R Z4862 u8 8) u36 36),Z1510,Z1510⟩,⟨Z2464,Z5352,Z2464,Z2464⟩,⟨Z3263,Z6688,Z3263,Z3263⟩⟩,⟨⟨Z773,Z4348,(R Z7807 u104 104),Z773⟩,⟨Z1651,(R Z4992 u36 36),Z1651,Z1651⟩,⟨Z2685,(R Z5490 u56 56),Z2685,Z2685⟩,⟨Z3456,Z6929,Z3456,Z3456⟩⟩,⟨⟨(R u18 Z1005 18),(R Z4560 u36 36),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1961 37),(R Z5102 u78 78),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,Z5750,Z2858,Z2858⟩,⟨Z3691,(R (R Z7071 u7 7) u71 71),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z178,(R Z4018 u8 8),Z7347,Z178⟩,⟨(R u91 Z1385 91),(R Z4769 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2381 u78 78),Z5235,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3158,(R (R (R Z6140 u7 7) u71 71) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z596,Z4194,(R (R Z7662 u88 88) u104 104),Z596⟩,⟨Z1535,(R Z4887 u8 8),Z1535,Z1535⟩,⟨(R u18 Z2548 18),(R Z5377 u36 36),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3293,(R Z6769 u98 98),Z3293,Z3293⟩⟩,⟨⟨(R Z801 u8 8),(R Z4408 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1737 u38 38),Z5029,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2706 37),(R (R Z5547 u36 36) u56 56),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3519,(R Z6978 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z4612,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u121 Z2106 121),(R Z5122 u78 78),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),(R (R Z5783 u36 36) u56 56),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3784,(R (R (R Z7114 u7 7) u71 71) u88 88),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4050 u78 78),(R Z7376 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1402 27),(R Z4796 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,Z5290,Z2418,Z2418⟩,⟨Z3194,(R Z6318 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z668 u78 78),Z4256,Z7719,(R Z668 u78 78)⟩,⟨(R u27 Z1566 27),(R Z4913 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,(R Z5412 u56 56),Z2600,Z2600⟩,⟨Z3309,(R Z6844 u98 98),Z3309,Z3309⟩⟩,⟨⟨(R Z827 u78 78),Z4468,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5064 u78 78),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z5596,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3577,(R Z7001 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u18 Z1112 18),Z4656,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R Z2220 u108 108),(R (R Z5151 u36 36) u78 78),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2952 57),Z5844,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3825,(R (R (R Z7132 u7 7) u71 71) u98 98),Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31778 ok31778)
