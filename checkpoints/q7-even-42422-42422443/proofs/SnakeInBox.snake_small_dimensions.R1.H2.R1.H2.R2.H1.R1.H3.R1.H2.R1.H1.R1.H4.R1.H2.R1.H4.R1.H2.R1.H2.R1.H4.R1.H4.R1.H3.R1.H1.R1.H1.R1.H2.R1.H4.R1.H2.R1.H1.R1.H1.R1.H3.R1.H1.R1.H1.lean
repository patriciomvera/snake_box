import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954846693215076376) (lf 57349) (lf 57349)) (node (lf 12953444497) (lf 1144037459983581280) (lf 12953444497) (lf 12953444497)) (node (lf 1117015867253129368) (lf 1062957276212330564) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224768237) (lf 7231970438291049119770) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1171595) (lf 1008893187278503966) (lf 1171595) (lf 1171595)) (node (lf 16711622837) (lf 711654505984540700) (lf 16711622837) (lf 16711622837)) (node (lf 9371950412022486253726) (lf 7231862342004387381256) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224686273) (lf 120952453726278) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8043618172539944263818) (lf 878307492130979886) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 1135039059975962682) (lf 12953575583) (lf 12953575583)) (node (lf 893035) (lf 846753700457709580) (lf 893035) (lf 893035)) (lf 3408183)) (node (node (lf 55528894341157) (lf 1116998270033264704) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989263) (lf 12013649934) (lf 6375989263) (lf 6375989263)) (node (lf 8121131061) (lf 990869989521752078) (lf 8121131061) (lf 8121131061)) (lf 3391859))) (node (node (node (lf 1204359) (lf 1143997877564981272) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 1144040762276560998) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 135804584968272) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345131228) (lf 8707709969688055742500) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87420906365063) (lf 810740301231980584) (lf 87420906365063) (lf 87420906365063)) (node (lf 1126003273486450842) (lf 7084387479601361141788) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589668572) (lf 990866690986868744) (lf 140752589668572) (lf 140752589668572)) (node (lf 3449251) (lf 1071977664975962192) (lf 3449251) (lf 3449251))) (node (node (lf 121508719730843) (lf 109964250480692) (lf 121508719730843) (lf 121508719730843)) (node (lf 17248559289) (lf 1144040762612105318) (lf 17248559289) (lf 17248559289)) (node (lf 139104127639781) (lf 990868890010124300) (lf 139104127639781) (lf 139104127639781)) (lf 3211591)) (node (node (lf 11745435815) (lf 16107765899) (lf 11745435815) (lf 11745435815)) (node (lf 8043744303020015894674) (lf 1466448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 103365099356196) (lf 16443416757) (lf 16443416757)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 109964250284060) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675319574692) (lf 1134992877669023772) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218715) (lf 8707493781512778776584) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445881521099734106334) (lf 1071946878650286116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237015) (lf 1035920282600914984) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 8264979101420431556638) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930162274341) (lf 8190993956846249820172) (lf 59930162274341) (lf 59930162274341)) (lf 3244303)) (node (node (lf 105014032031887) (lf 1144021519816441908) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 882803942382665736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203907735727) (lf 107761669537806) (lf 140203907735727) (lf 140203907735727)) (lf 3391829)) (node (node (lf 12416524425) (lf 1035944475614822484) (lf 12416524425) (lf 12416524425)) (node (lf 1761367) (lf 882803943590625306) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 140750105870396) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13087408172))) (node (node (node (lf 11208351879) (lf 1144021518205829148) (lf 11208351879) (lf 11208351879)) (node (lf 2023575) (lf 109963646206010) (lf 2023575) (lf 2023575)) (node (lf 69825498701855) (lf 107761266884616) (lf 69825498701855) (lf 69825498701855)) (node (lf 14167680482238421467232) (lf 107757508804676) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 10268893321) (lf 117660831105068) (lf 10268893321) (lf 10268893321)) (node (lf 1135012671898730676) (lf 1035930175722176556) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6913024071) (lf 6936669403027247153164) (lf 6913024071) (lf 6913024071)) (lf 3326241)) (node (node (lf 4362313753) (lf 1144016569262653498) (lf 4362313753) (lf 4362313753)) (node (lf 1695883) (lf 98415686500364) (lf 1695883) (lf 1695883)) (node (lf 2023669) (lf 7231970431693979353102) (lf 2023669) (lf 2023669)) (lf 3514795)) (node (node (lf 59927477723149) (lf 1117010364661170262) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430052505) (lf 1062947929356861476) (lf 14430052505) (lf 14430052505)) (node (lf 9372081034554964132026) (lf 15838576720) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 136352529252472)))) (node (node (node (node (lf 155655) (lf 1008889888743620632) (lf 155655) (lf 155655)) (node (lf 16174817449) (lf 131956697751652) (lf 16174817449) (lf 16174817449)) (node (lf 6241869907) (lf 1153057307447263300) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180221) (lf 882790194058133530) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 147337511018500) (lf 131951999672350) (lf 147337511018500) (lf 147337511018500)) (node (lf 12416524441) (lf 8412471988117571960860) (lf 12416524441) (lf 12416524441)) (node (lf 6510338141) (lf 8781496930589865377800) (lf 6510338141) (lf 6510338141)) (node (lf 141303956119745) (lf 140746078945350) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1946378253) (lf 1026927929101942830) (lf 1946378253) (lf 1946378253)) (node (lf 17114325179) (lf 9298167925027583557696) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 882782497476739084) (lf 15906726115) (lf 15906726115)) (lf 3359035)) (node (node (lf 125906229469349) (lf 1144019867797536832) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040714383) (lf 12013830180) (lf 16040714383) (lf 16040714383)) (node (lf 7852564565) (lf 8781650056275731136526) (lf 7852564565) (lf 7852564565)) (lf 3375481))) (node (node (node (lf 1335435) (lf 756690508633669660) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 138554572824700) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 999920075568562268) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8117450188125295378468) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7600842263877932630150) (lf 864783496760524840) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35738222026797) (lf 1144024266984898588) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772459235) (lf 8781641045777941495816) (lf 15772459235) (lf 15772459235)) (node (lf 3178761) (lf 1153043558988234832) (lf 3178761) (lf 3178761))) (node (node (lf 120958896808090) (lf 1008913530995081268) (lf 120958896808090) (lf 120958896808090)) (node (lf 581699) (lf 1080990369439334496) (lf 581699) (lf 581699)) (node (lf 138554573168874) (lf 1152998479011381260) (lf 138554573168874) (lf 138554573168874)) (lf 3195211)) (node (node (lf 15503581351) (lf 138551888011388) (lf 15503581351) (lf 15503581351)) (node (lf 12544308438262509879364) (lf 14764925020) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974951) (lf 120957285662756) (lf 974951) (lf 974951)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 1008892087766876188) (lf 11074117765) (lf 11074117765)) (node (lf 1564857) (lf 109962438246440) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 6051171642093026263048) (lf 123709890928797) (lf 123709890928797)) (node (lf 9408965512754617893054) (lf 8781641061171104284708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268893331) (lf 1116985075893731368) (lf 10268893331) (lf 10268893331)) (node (lf 95509714830349899919622172) (lf 1026930677478359080) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134706081079493) (lf 84671790792716) (lf 134706081079493) (lf 134706081079493)) (lf 3391763)) (node (node (lf 855771350710796430) (lf 109964250529850) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736546106338197510) (lf 1062947927477813256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8855513644349823500462) (lf 122055320911886) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408215)) (node (node (lf 7181131821) (lf 1135023663659057236) (lf 7181131821) (lf 7181131821)) (node (lf 12618104419007622332438) (lf 135800021450778) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615707) (lf 122058944790596) (lf 8389615707) (lf 8389615707)) (lf 107214867136570))) (node (node (node (lf 1188972292462395396) (lf 783713205909569566) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3825639465) (lf 16107765904) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664186958) (lf 122054918258696) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304359002353) (lf 1071964470836248644) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 32437673631771) (lf 125357412614188) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 126457259802668) (lf 4362592315) (lf 4362592315)) (node (lf 135255904018658) (lf 8117261023746805940236) (lf 135255904018658) (lf 135255904018658)) (lf 3326245)) (node (node (lf 10625756967207314882584) (lf 954868683447631936) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 1794187) (lf 990868890009886732) (lf 1794187) (lf 1794187)) (node (lf 2056439) (lf 882783596988366862) (lf 2056439) (lf 2056439)) (lf 3195245)) (node (node (lf 11142328850567594819598) (lf 1144031962425442390) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101239449) (lf 1112496872717058108) (lf 15101239449) (lf 15101239449)) (node (lf 70926889558125) (lf 129757136912476) (lf 70926889558125) (lf 70926889558125)) (lf 139651064135806)))) (node (node (node (node (lf 548883) (lf 1035911486507892760) (lf 548883) (lf 548883)) (node (lf 131954281660584) (lf 1135032463510175844) (lf 131954281660584) (lf 131954281660584)) (node (lf 6107586587) (lf 135804450734150) (lf 6107586587) (lf 6107586587)) (node (lf 141304224719037) (lf 990876586591518746) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 79174300680324) (lf 1134993976845107230) (lf 79174300680324) (lf 79174300680324)) (node (lf 1531963) (lf 810733698323677212) (lf 1531963) (lf 1531963)) (node (lf 70925010313297) (lf 8191237149027105013768) (lf 70925010313297) (lf 70925010313297)) (node (lf 9482770506747171569856) (lf 1153042459476590662) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 51129237069837) (lf 1116988374428614702) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 131956429357152) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613)) (lf 3522881)) (node (node (lf 1026913085091496068) (lf 117661167083606) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 184724396580942) (lf 12617932860) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114405) (lf 107762474844186) (lf 16712114405) (lf 16712114405)) (lf 3506553))) (node (node (node (lf 1597603) (lf 878297595318222876) (lf 1597603) (lf 1597603)) (node (lf 11363716799950966136882) (lf 1135043458626453624) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057749) (lf 1062971569863491678) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711704186634747966) (lf 90165322760228) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 9731956877) (lf 954855489308098600) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504349) (lf 1080990364875931676) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 9445795890026731372552) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 9445732885811436437596) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 1035935128759353396) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 806221308240166920) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 8707863078881247084556) (lf 69826438291503) (lf 69826438291503)) (lf 3342667)) (node (node (lf 31338833158153) (lf 139651400097918) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832804051) (lf 15839158380) (lf 14832804051) (lf 14832804051)) (node (lf 2023655) (lf 140748495257636) (lf 2023655) (lf 2023655)) (lf 85771571781660))) (node (node (node (lf 1006706695) (lf 1035935127148740636) (lf 1006706695) (lf 1006706695)) (node (lf 1564851) (lf 105562780467244) (lf 1564851) (lf 1564851)) (node (lf 1008927827197329564) (lf 639585919246123016) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70927023841345) (lf 8117450201319434911804) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14429642899) (lf 1144006673658003496) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665309) (lf 1144024267790204968) (lf 103916399665309) (lf 103916399665309)) (node (lf 1099008066820260036) (lf 9395814412) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162395)) (node (node (lf 999903581552427150) (lf 1035930178205564986) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13490487432) (lf 1112467182681440268) (lf 13490487432) (lf 13490487432)) (node (lf 141303419363565) (lf 7231817309306648477710) (lf 141303419363565) (lf 141303419363565)) (lf 3490139)) (node (node (lf 4094009381) (lf 1008923973604081750) (lf 4094009381) (lf 4094009381)) (node (lf 122609976631447) (lf 882803944261713956) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980599019) (lf 655430) (lf 16980599019) (lf 16980599019)) (lf 13423370384))) (node (node (node (lf 110512261177481) (lf 878304192522305566) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543129) (lf 1035951069262037088) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862863) (lf 6051225685288554807304) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358969537) (lf 1062957271447371844) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10404368998033204142098) (lf 16107724844) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341807) (lf 1135030259721961516) (lf 4228341807) (lf 4228341807)) (node (lf 1108016365720846502) (lf 738667309400621068) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326251)) (node (node (lf 303139) (lf 1008911878976176192) (lf 303139) (lf 303139)) (node (lf 5436465223) (lf 999876089398845452) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 8781532962685419290638) (lf 2056419) (lf 2056419)) (lf 3342701)) (node (node (lf 16040583343) (lf 1035951068926492768) (lf 16040583343) (lf 16040583343)) (node (lf 16711950537) (lf 107756837699635) (lf 16711950537) (lf 16711950537)) (node (lf 68727329366109) (lf 130856782774366) (lf 68727329366109) (lf 68727329366109)) (lf 83572212203544)))) (node (node (node (node (lf 1204357) (lf 1116976279800709144) (lf 1204357) (lf 1204357)) (node (lf 131954281611408) (lf 1117019164512288870) (lf 131954281611408) (lf 131954281611408)) (node (lf 14832853203) (lf 135805658841158) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 7231970443788607258660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1215997190170861574) (lf 92368305225768) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 138001394393243) (lf 1026906483658686492) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101321437) (lf 74772159971336) (lf 15101321437) (lf 15101321437)) (node (lf 3162371) (lf 1153051255569743942) (lf 3162371) (lf 3162371))) (node (node (lf 6241624093) (lf 878304193998700596) (lf 6241624093) (lf 6241624093)) (node (lf 12953575613) (lf 1117018065336205412) (lf 12953575613) (lf 12953575613)) (node (lf 1639370194860933164) (lf 999876089399001100) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3227973)) (node (node (lf 1368103) (lf 125357748478052) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 16577495108) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 122056126218266) (lf 16980549845) (lf 16980549845)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 878304192388087836) (lf 2483101701) (lf 2483101701)) (node (lf 846777897163571364) (lf 1144052856904466556) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839366271999406669852) (lf 76974940848136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358887647) (lf 1153011673150832676) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10109185075051814371347) (lf 1008898684836642856) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35738221977629) (lf 1008893184392396830) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693637) (lf 7231763265011608305676) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 4228112399) (lf 1116999922052169780) (lf 4228112399) (lf 4228112399)) (node (lf 125907571875973) (lf 806229004821676040) (lf 125907571875973) (lf 125907571875973)) (node (lf 140203907735787) (lf 9445804899425009385484) (lf 140203907735787) (lf 140203907735787)) (lf 3260753)) (node (node (lf 11342766217) (lf 1008922877850550356) (lf 11342766217) (lf 11342766217)) (node (lf 16443482325) (lf 16577839214) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259515448) (lf 120958896275516) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212988088350))) (node (node (node (lf 9597689991) (lf 1116999920441557020) (lf 9597689991) (lf 9597689991)) (node (lf 1564823) (lf 837768496401563700) (lf 1564823) (lf 1564823)) (node (lf 53332690034775) (lf 9445372551661757775880) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889590881) (lf 990895278289109052) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1253401) (lf 107214866432044) (lf 1253401) (lf 1253401)) (node (lf 139101174472885) (lf 109963242799148) (lf 139101174472885) (lf 139101174472885)) (node (lf 9003074083391570215076) (lf 129751768203276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326235)) (node (node (lf 6509813789) (lf 1116994971498381370) (lf 6509813789) (lf 6509813789)) (node (lf 1486246157188972610) (lf 1112479277309526028) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140753663541484) (lf 738668408912248846) (lf 140753663541484) (lf 140753663541484)) (lf 3342685)) (node (node (lf 7315365933) (lf 1035945571368353878) (lf 7315365933) (lf 7315365933)) (node (lf 14430150809) (lf 98417297195044) (lf 14430150809) (lf 14430150809)) (node (lf 17114816731) (lf 15972810822) (lf 17114816731) (lf 17114816731)) (lf 126456924602470))) (node (node (node (lf 7379454317793297612932) (lf 109964250300446) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639513) (lf 131956831551590) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 8191047997842755108872) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224751857) (lf 8707854102468317904964) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 102815008792731) (lf 138551552344108) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 7084387492795500675124) (lf 8523341871) (lf 8523341871)) (node (lf 8120999977) (lf 8707601870102859120652) (lf 8120999977) (lf 8120999977)) (lf 3424565)) (node (node (lf 1351717) (lf 1035933476740448320) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1071955127001006092) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 999877188910628878) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3285391)) (node (node (lf 1071961176664227982) (lf 1117015862219309152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1117015867253227720) (lf 990899676335603763) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 114852675792889672658288700) (lf 6936714446720102334490) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 864774700667502616))))) (node (node (node (node (node (lf 155653) (lf 954870333587488792) (lf 155653) (lf 155653)) (node (lf 16174817455) (lf 1144037463741677664) (lf 16174817455) (lf 16174817455)) (node (lf 1117015867118911640) (lf 1071964470836232243) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224768221) (lf 846761397039104026) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1269899) (lf 1008913529518686238) (lf 1269899) (lf 1269899)) (node (lf 12953526441) (lf 6862900449926877265948) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 8117306057544056471560) (lf 1843297) (lf 1843297)) (node (lf 141304224555201) (lf 122052099571782) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8043618171440365453450) (lf 109964250431534) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114341567) (lf 131954818678848) (lf 17114341567) (lf 17114341567)) (node (lf 909419) (lf 8117414146134136815628) (lf 909419) (lf 909419)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 1116999922857476160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731087) (lf 1112479277443743758) (lf 7449731087) (lf 7449731087)) (node (lf 8389566565) (lf 8191345238716696985614) (lf 8389566565) (lf 8389566565)) (lf 3506547))) (node (node (node (lf 1335431) (lf 1144021517937393688) (lf 1335431) (lf 1335431)) (node (lf 417811) (lf 136355549110392) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 129754385449040) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131196) (lf 8781496945983028166692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 96217938927759) (lf 878300894658461736) (lf 96217938927759) (lf 96217938927759)) (node (lf 1126004372998078618) (lf 900822190524940316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 1062924286098538504) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 1153042459476590672) (lf 3514795) (lf 3514795))) (node (node (lf 121508719730829) (lf 954870335466537012) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 136355549610104) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104396091621) (lf 999876089399083020) (lf 139104396091621) (lf 139104396091621)) (lf 3227975)) (node (node (lf 15503532199) (lf 16107765955) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 2023504) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 107763145932836) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 954848892238331932) (lf 9463472261) (lf 9463472261)) (node (lf 516119) (lf 86871082631198) (lf 516119) (lf 516119)) (node (lf 139103053766869) (lf 8781280757807751200776) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445881521099734106302) (lf 1153011673150914596) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2080579607) (lf 1035935127954047016) (lf 2080579607) (lf 2080579607)) (node (lf 33538661785629) (lf 1144024267119116318) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307497681093) (lf 8707502790911056789516) (lf 130307497681093) (lf 130307497681093)) (lf 3260687)) (node (node (lf 122606218076303) (lf 864793392365174842) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026937276495052932) (lf 98415418064904) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773452495) (lf 9530032142) (lf 140203773452495) (lf 140203773452495)) (lf 3490133)) (node (node (lf 3154485283) (lf 131955623551060) (lf 3154485283) (lf 3154485283)) (node (lf 52232641470535) (lf 1112496870435356698) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056315) (lf 13153910852) (lf 2056315) (lf 2056315)) (lf 95667176431662))) (node (node (node (lf 747680011046158471) (lf 756691608145297438) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 9076653869361316282518) (lf 123158725263456) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451415) (lf 9127378952) (lf 69825364451415) (lf 69825364451415)) (node (lf 14167680482238421270592) (lf 990899676335620164) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 12416393353) (lf 123154631229484) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808194401697948) (lf 109964048203820) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7449927751) (lf 7231817308207136849932) (lf 7449927751) (lf 7449927751)) (lf 3195173)) (node (node (lf 6509797401) (lf 1144021520219095098) (lf 6509797401) (lf 6509797401)) (node (lf 1794243) (lf 135799081844748) (lf 1794243) (lf 1794243)) (node (lf 2056437) (lf 846754799969337358) (lf 2056437) (lf 2056437)) (lf 3228009)) (node (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 16711868569) (lf 1112518861339328548) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 15972810832) (lf 2072701) (lf 2072701)) (lf 138548129915004)))) (node (node (node (node (lf 286727) (lf 1008913529116033048) (lf 286727) (lf 286727)) (node (lf 16174620817) (lf 1117018061242564708) (lf 16174620817) (lf 16174620817)) (node (lf 8255152219) (lf 12013142086) (lf 8255152219) (lf 8255152219)) (node (lf 139105067049149) (lf 8191237158922709663770) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 147337511141389) (lf 131954482855966) (lf 147337511141389) (lf 147337511141389)) (node (lf 16711622825) (lf 8486258964412544385052) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329681) (lf 882780298453483528) (lf 70925010329681) (lf 70925010329681)) (node (lf 141303419248833) (lf 999920069864292422) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 4093878299) (lf 1035923581135798318) (lf 4093878299) (lf 4093878299)) (node (lf 12819226783) (lf 1144030867007455316) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 882782498147827724) (lf 16846266603) (lf 16846266603)) (lf 3309885)) (node (node (lf 125905424130181) (lf 1144021520621748288) (lf 125905424130181) (lf 125905424130181)) (node (lf 184724396580942) (lf 11006828580) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852564533) (lf 9445795893325266255886) (lf 7852564533) (lf 7852564533)) (lf 3408249))) (node (node (node (lf 1597579) (lf 85771235459100) (lf 1597579) (lf 1597579)) (node (lf 1466515) (lf 139654083993726) (lf 1466515) (lf 1466515)) (node (lf 53332555817045) (lf 1112511168515915868) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872510601273245884) (lf 8191237164420267802660) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7600842271574581174410) (lf 878307491728326696) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 35738222026781) (lf 9298167905236374257692) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772475619) (lf 9445723832432693313544) (lf 15772475619) (lf 15772475619)) (node (lf 3211529) (lf 1071986461069115472) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873420) (lf 1026919680415924276) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 1117024664016584800) (lf 1614019) (lf 1614019)) (node (lf 138554371817700) (lf 8191345237617185357836) (lf 138554371817700) (lf 138554371817700)) (lf 3244363)) (node (node (lf 8486285992611741450374) (lf 138551888470140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531287651155091538) (lf 14899634270) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 974935) (lf 122056797306916) (lf 974935) (lf 974935)) (lf 3211649))) (node (node (node (lf 13221601413) (lf 1008913529384468508) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 1008898685172187176) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 6936615357632695353352) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 8707863092075386617892) (lf 2105473) (lf 2105473))) (node (node (lf 10671562903) (lf 1116999921246863400) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187765) (lf 1035937876733116456) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079461) (lf 90169349013516) (lf 134706081079461) (lf 134706081079461)) (lf 3375385)) (node (node (lf 999886538786652302) (lf 963872584167505978) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736550504384708614) (lf 1071955126732570632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9372026984762365821102) (lf 129751902421006) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3490135)) (node (node (lf 1342130966160048162) (lf 1135023667417153620) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14967038163) (lf 990890334647713818) (lf 14967038163) (lf 14967038163)) (node (lf 8389615675) (lf 129755526299716) (lf 8389615675) (lf 8389615675)) (lf 105562781081664))) (node (node (node (lf 110510650499207) (lf 810734803673841694) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825639449) (lf 136352864796792) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664121374) (lf 129751499767816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002337) (lf 1153029265336877124) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 50029859676187) (lf 126453166161964) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592303) (lf 139651399532588) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720846502) (lf 8707556834106585333772) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162411)) (node (node (lf 1297089473536049180) (lf 954870336271843392) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1925259) (lf 990890333708189708) (lf 1925259) (lf 1925259)) (node (lf 2023651) (lf 882783597659455502) (lf 2023651) (lf 2023651)) (lf 3244397)) (node (node (lf 11745419407) (lf 1144031966183538774) (lf 11745419407) (lf 11745419407)) (node (lf 16711852233) (lf 135802303070268) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492573) (lf 130856648556636) (lf 70926889492573) (lf 70926889492573)) (lf 878287699444989976)))) (node (node (node (node (lf 9518817198302440767492) (lf 1035935126880305176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 131953073651856) (lf 1144039659006836836) (lf 131953073651856) (lf 131953073651856)) (node (lf 8255135771) (lf 122057803939910) (lf 8255135771) (lf 8255135771)) (node (lf 141304224653533) (lf 999883785980477466) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85771571798154) (lf 1135014319085289502) (lf 85771571798154) (lf 85771571798154)) (node (lf 4094124059) (lf 837755296490553372) (lf 4094124059) (lf 4094124059)) (node (lf 6510321745) (lf 8707745983091911983112) (lf 6510321745) (lf 6510321745)) (node (lf 9482770506746634698944) (lf 1062971565098647622) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 51131384569883) (lf 1116999921649516590) (lf 51131384569883) (lf 51131384569883)) (node (lf 8657575999) (lf 1144037464077221984) (lf 8657575999) (lf 8657575999)) (node (lf 59930565189677) (lf 8781532961585907662860) (lf 59930565189677) (lf 59930565189677)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 117661167542358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 22549364817) (lf 12617441340) (lf 22549364817) (lf 22549364817)) (node (lf 16712114389) (lf 10335338522) (lf 16712114389) (lf 16712114389)) (lf 3539321))) (node (node (node (lf 7158066364012550996100) (lf 810733704162213916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716797751741530148) (lf 1144050654123114616) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332555767837) (lf 1071986465699643500) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138711704186634616894) (lf 990882084149575716) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 9731956873) (lf 954870334661230632) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860085) (lf 9150620974244193681436) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778806341) (lf 9445804897225986129928) (lf 6778806341) (lf 6778806341)) (node (lf 3195149) (lf 9445795936206219739228) (lf 3195149) (lf 3195149))) (node (node (lf 2080595983) (lf 131953476067380) (lf 2080595983) (lf 2080595983)) (node (lf 1459221260487139394) (lf 12013600776) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13503584176538450182222) (lf 8781650055176219508748) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3178833)) (node (node (lf 2751766537) (lf 963886877818667092) (lf 2751766537) (lf 2751766537)) (node (lf 14295916741) (lf 15838666860) (lf 14295916741) (lf 14295916741)) (node (lf 2023639) (lf 107764756545596) (lf 2023639) (lf 2023639)) (lf 107212853870620))) (node (node (node (lf 4764803079) (lf 131951865454620) (lf 4764803079) (lf 4764803079)) (node (lf 1466535) (lf 13422952492) (lf 1466535) (lf 1466535)) (node (lf 1135030266232520860) (lf 8117206978352254140424) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70927023808609) (lf 8707746011679214305340) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 14429708439) (lf 1144021519011135528) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021045) (lf 1008901980485435436) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820260004) (lf 9395896332) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195163)) (node (node (lf 8191210140077751713934) (lf 1035935129162006586) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 745551) (lf 12013633548) (lf 745551) (lf 745551)) (node (lf 16175194349) (lf 693632413309550606) (lf 16175194349) (lf 16175194349)) (lf 3178845)) (node (node (lf 3020201997) (lf 1008923977362178134) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568553951382) (lf 1112496871106445348) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 14764703814) (lf 16980599003) (lf 16980599003)) (lf 123154967126112))) (node (node (node (lf 6198790635083801870468) (lf 864777999202385950) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8120705081) (lf 1117015862554853472) (lf 8120705081) (lf 8120705081)) (node (lf 123710025097375) (lf 7231817306008113594376) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358904033) (lf 1071964470836330564) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10404369013426501156891) (lf 136348770959404) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 131956831207468) (lf 4228341791) (lf 4228341791)) (node (lf 8121016421) (lf 738667310071709708) (lf 8121016421) (lf 8121016421)) (lf 3440943)) (node (node (lf 11208532131) (lf 1008913531800387648) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 1112511163147206668) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 9445615749340171108366) (lf 2056403) (lf 2056403)) (lf 3162479)) (node (node (lf 16040452239) (lf 1035951072684589152) (lf 16040452239) (lf 16040452239)) (node (lf 15101141145) (lf 107764152582212) (lf 15101141145) (lf 15101141145)) (node (lf 68726792364093) (lf 140752387571806) (lf 68726792364093) (lf 68726792364093)) (lf 810731505138958360)))) (node (node (node (node (lf 1335429) (lf 1116999920173121560) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 1135033559263707238) (lf 1466419) (lf 1466419)) (node (lf 16846135515) (lf 140749501890630) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 846766894597242916) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1216014782356905990) (lf 107213658357800) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 855787295844221082) (lf 1116978477548273692) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490653) (lf 990866690986786824) (lf 141302345490653) (lf 141302345490653)) (node (lf 3252619) (lf 1153052355081388102) (lf 3252619) (lf 3252619))) (node (node (lf 51131384569869) (lf 864790093830291508) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559295) (lf 1144039663100477540) (lf 17248559295) (lf 17248559295)) (node (lf 1639378441399517228) (lf 1062926485121712140) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3293509)) (node (node (lf 3154452519) (lf 125357748936804) (lf 3154452519) (lf 3154452519)) (node (lf 14295916691) (lf 1466438) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 129752707727386) (lf 16980549813) (lf 16980549813)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 864776899690758172) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 756690508969213980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 6051162634893771505672) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358887615) (lf 990882084149657636) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14161207443) (lf 1008913530189774888) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311925) (lf 131951998894110) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693605) (lf 639588117598289932) (lf 7315693605) (lf 7315693605)) (lf 3326221)) (node (node (lf 6375596047) (lf 1135006071473012788) (lf 6375596047) (lf 6375596047)) (node (lf 1026937276696404162) (lf 1112473779482869768) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 140203907735783) (lf 84671925010446) (lf 140203907735783) (lf 140203907735783)) (lf 3293521)) (node (node (lf 12416524453) (lf 1026937272601968724) (lf 12416524453) (lf 12416524453)) (node (lf 16443416773) (lf 17181335680) (lf 16443416773) (lf 16443416773)) (node (lf 17249018101) (lf 122058407919676) (lf 17249018101) (lf 17249018101)) (lf 92368641548328))) (node (node (node (lf 10134560903) (lf 1134992877333479452) (lf 10134560903) (lf 10134560903)) (node (lf 2023615) (lf 864790094165835828) (lf 2023615) (lf 2023615)) (node (lf 53332690034719) (lf 84671522357256) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926889590849) (lf 1071960072789737532) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1677910025) (lf 105562444922924) (lf 1677910025) (lf 1677910025)) (node (lf 139101174472861) (lf 1035926877187244076) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099008066820014244) (lf 130851279847436) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178785)) (node (node (lf 4362330137) (lf 1116999922454822970) (lf 4362330137) (lf 4362330137)) (node (lf 1695939) (lf 846775145632071692) (lf 1695939) (lf 1695939)) (node (lf 1007733) (lf 738668409583337486) (lf 1007733) (lf 1007733)) (lf 3162463)) (node (node (lf 7315234829) (lf 1035945575126450262) (lf 7315234829) (lf 7315234829)) (node (lf 15101255881) (lf 135800692539428) (lf 15101255881) (lf 15101255881)) (node (lf 17114816699) (lf 17180917830) (lf 17114816699) (lf 17114816699)) (lf 16107307147))) (node (node (node (lf 7379454317793767399558) (lf 954849991749959710) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953526453) (lf 1144040758854008934) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194702) (lf 8781343808202534502408) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224751841) (lf 8781641078763290329156) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 120407194820755) (lf 139647305891884) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 1080966177230372916) (lf 8523341855) (lf 8523341855)) (node (lf 197918938923048) (lf 8781388846397831544844) (lf 197918938923048) (lf 197918938923048)) (lf 3506485)) (node (node (lf 29140078370853) (lf 1035935129564659776) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 1112519959240359948) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 1062927584633339918) (lf 2007157) (lf 2007157)) (lf 3309935)) (node (node (lf 12953444521) (lf 1117015865977405536) (lf 12953444521) (lf 12953444521)) (node (lf 1008923978503880856) (lf 990899682174271556) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 114852675792889672121417788) (lf 7231862351899992031258) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 878307490654584856))))) (node (node (node (node (node (lf 286725) (lf 963853892469833752) (lf 286725) (lf 286725)) (node (lf 16174669969) (lf 1035953267949748324) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 1071964475467087940) (lf 1794139) (lf 1794139)) (node (lf 141304224768189) (lf 8117414153830718210074) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1155085) (lf 1026927928028200990) (lf 1155085) (lf 1155085)) (node (lf 12953526425) (lf 8264852999531353325596) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 8707601867903835865096) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303956250849) (lf 129749620490310) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 8043618172539877081226) (lf 963865987097739310) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 1144024269400817728) (lf 12819325103) (lf 12819325103)) (node (lf 1007723) (lf 8707709956493916209164) (lf 1007723) (lf 1007723)) (lf 3506487)) (node (node (lf 88255274414894044026257412) (lf 1135012668542779456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040845519) (lf 1112511163281424398) (lf 16040845519) (lf 16040845519)) (node (lf 8389566549) (lf 8707854072781503954958) (lf 8389566549) (lf 8389566549)) (lf 3539315))) (node (node (node (lf 1597575) (lf 711654512359882780) (lf 1597575) (lf 1597575)) (node (lf 1482931) (lf 136355549569144) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 135805524607056) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345000124) (lf 882795691616272420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6420178585566483398790) (lf 837761898996252712) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548349) (lf 8265006121918684200988) (lf 1548349) (lf 1548349)) (node (lf 7181475939) (lf 8191345235418162102280) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 1062971565098647632) (lf 3547567) (lf 3547567))) (node (node (lf 103364630364300) (lf 963869285632622644) (lf 103364630364300) (lf 103364630364300)) (node (lf 1597507) (lf 139654084493438) (lf 1597507) (lf 1597507)) (node (lf 1135039063399416036) (lf 1062926485121794060) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342663)) (node (node (lf 15503515811) (lf 136352864755832) (lf 15503515811) (lf 15503515811)) (node (lf 51132995625029) (lf 14764703795) (lf 51132995625029) (lf 51132995625029)) (node (lf 991351) (lf 11006427172) (lf 991351) (lf 991351)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 954870333855924252) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123072213014) (lf 783713206245113886) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 78074452492296) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445881521099733975230) (lf 8191345250811324891172) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5838675991) (lf 131952670761000) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 1008898681950535720) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497681061) (lf 8781289767206029213708) (lf 130307497681061) (lf 130307497681061)) (lf 3293455)) (node (node (lf 122606218043535) (lf 878307492936286266) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027736550504854511682) (lf 990890333439754248) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9372026984762366017742) (lf 9530114062) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539285)) (node (node (lf 3959808045) (lf 131955624009812) (lf 3959808045) (lf 3959808045)) (node (lf 52232641372183) (lf 98416626024474) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523849851) (lf 13153992772) (lf 8523849851) (lf 8523849851)) (lf 107214464483380))) (node (node (node (lf 1122313) (lf 878294296917508126) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 125357748519012) (lf 1515577) (lf 1515577)) (node (lf 52232909938719) (lf 9127460872) (lf 52232909938719) (lf 52232909938719)) (node (lf 14167680482238152835136) (lf 999906875724578884) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 101165338640520) (lf 123158389325868) (lf 101165338640520) (lf 101165338640520)) (node (lf 1135011022429913244) (lf 1008911876090232876) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449927719) (lf 693631313126834188) (lf 7449927719) (lf 7449927719)) (lf 3227941)) (node (node (lf 6510092317) (lf 109964048818240) (lf 6510092317) (lf 6510092317)) (node (lf 1925315) (lf 98415686582284) (lf 1925315) (lf 1925315)) (node (lf 2007267) (lf 8117414147233648443406) (lf 2007267) (lf 2007267)) (lf 3309929)) (node (node (lf 3154436111) (lf 1135024763170685014) (lf 3154436111) (lf 3154436111)) (node (lf 15101239497) (lf 1112519960850972708) (lf 15101239497) (lf 15101239497)) (node (lf 70926889607277) (lf 17180917840) (lf 70926889607277) (lf 70926889607277)) (lf 138551552508028)))) (node (node (node (node (lf 548871) (lf 1026904287253135384) (lf 548871) (lf 548871)) (node (lf 16174817425) (lf 1117018065000661092) (lf 16174817425) (lf 16174817425)) (node (lf 6241869851) (lf 16576544838) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719085) (lf 84667764621338) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1206988891270258692) (lf 1116979578335592478) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16711622809) (lf 1080956280014962716) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 882780299124572168) (lf 6510338129) (lf 6510338129)) (node (lf 9482770506747171700960) (lf 1062970465587003462) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 6241361947) (lf 131953073414190) (lf 6241361947) (lf 6241361947)) (node (lf 17114325167) (lf 1144031966519083094) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 8117450174931155845132) (lf 16040943843) (lf 16040943843)) (lf 3350935)) (node (node (lf 810740302977712260) (lf 116561655455828) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 184724396580942) (lf 16577232932) (lf 184724396580942) (lf 184724396580942)) (node (lf 7852433461) (lf 90170288537626) (lf 7852433461) (lf 7852433461)) (lf 3424633))) (node (node (node (lf 1335443) (lf 107212853051420) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 139654084452478) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 1112519964609069148) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089087) (lf 8707745998485074772004) (lf 2089087) (lf 2089087))) (node (node (lf 7600842271574514024582) (lf 109962438205480) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 68723839311931) (lf 8486529180390187106332) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 8707863076682223829000) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 1153051255569743952) (lf 3227913) (lf 3227913))) (node (node (lf 990895282651873420) (lf 1026927929504596020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1728707) (lf 1135039062526099552) (lf 1728707) (lf 1728707)) (node (lf 138554573168868) (lf 8707854071681992327180) (lf 138554573168868) (lf 138554573168868)) (lf 3260747)) (node (node (lf 1384489) (lf 139651399639166) (lf 1384489) (lf 1384489)) (node (lf 1531287650685304900) (lf 16577708126) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2040055) (lf 129753378816036) (lf 2040055) (lf 2040055)) (lf 3309953))) (node (node (node (lf 13221798021) (lf 1026906486276390940) (lf 13221798021) (lf 13221798021)) (node (lf 1515671) (lf 98965710602284) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 7231763262812585050120) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841401) (lf 8781713118765142343716) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10268893319) (lf 1134999474403246120) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187741) (lf 131954818482216) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497435301) (lf 103363488743436) (lf 130307497435301) (lf 130307497435301)) (lf 3408153)) (node (node (lf 999903581552459926) (lf 1008908580441292858) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1153019920025387016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762097385646) (lf 130851414065166) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3539287)) (node (node (lf 1342130966965354530) (lf 1144030862913814612) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14430134423) (lf 1112511164086730778) (lf 14430134423) (lf 14430134423)) (node (lf 8523833403) (lf 130855037943876) (lf 8523833403) (lf 8523833403)) (lf 107215269789760))) (node (node (node (lf 92919001391241) (lf 837756401438113822) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 138551888052348) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862875) (lf 130851011411976) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304359002305) (lf 990899676335702084) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 50031738724379) (lf 126456924258348) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592287) (lf 1026943867054456876) (lf 4362592287) (lf 4362592287)) (node (lf 135255434215590) (lf 6936714439023520940044) (lf 135255434215590) (lf 135255434215590)) (lf 3195179)) (node (node (lf 1297089473536032792) (lf 963875882702389312) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1053962173398139018) (lf 990868891822161932) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 2023635) (lf 8117450176030667472910) (lf 2023635) (lf 2023635)) (lf 3260781)) (node (node (lf 16040452263) (lf 1026943869671735392) (lf 16040452263) (lf 16040452263)) (node (lf 14295834777) (lf 1112510066856788028) (lf 14295834777) (lf 14295834777)) (node (lf 70926889492541) (lf 140752253354076) (lf 70926889492541) (lf 70926889492541)) (lf 756688309610414104)))) (node (node (node (node (lf 1106053) (lf 131951597019160) (lf 1106053) (lf 1106053)) (node (lf 131954281660560) (lf 1144039662764933220) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 135804584968262) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 1062934181703188506) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85771370446980) (lf 1144001176099864606) (lf 85771370446980) (lf 85771370446980)) (node (lf 4228341787) (lf 864776894657429532) (lf 4228341787) (lf 4228341787)) (node (lf 8657838173) (lf 8781532959386884407304) (lf 8657838173) (lf 8657838173)) (node (lf 9482770504547611443392) (lf 1071978764487606342) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 4093878285) (lf 1135002772938129454) (lf 4093878285) (lf 4093878285)) (node (lf 8657575997) (lf 1035953272043389028) (lf 8657575997) (lf 8657575997)) (node (lf 68726792429613) (lf 76971183226892) (lf 68726792429613) (lf 68726792429613)) (lf 3178821)) (node (node (lf 1026919682161262724) (lf 123158725222496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839167571) (lf 16577429564) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 10335420442) (lf 16712114357) (lf 16712114357)) (lf 3187075))) (node (node (node (lf 1089541) (lf 878300893853155356) (lf 1089541) (lf 1089541)) (node (lf 103916265447589) (lf 1144050657881211000) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057693) (lf 1112519965682810988) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358985967) (lf 999889283538534436) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 9731940489) (lf 963862688562855976) (lf 9731940489) (lf 9731940489)) (node (lf 33539064438813) (lf 1117024659453181980) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930162520101) (lf 78074720927756) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244301) (lf 9445804944504986124382) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 131954483036212) (lf 6375596059) (lf 6375596059)) (node (lf 1459212463387459588) (lf 9127780360) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13503516619794991923246) (lf 9445732841830971326476) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211601)) (node (node (lf 11342766245) (lf 963886881576763476) (lf 11342766245) (lf 11342766245)) (node (lf 121510330785989) (lf 16577822828) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 12617039932) (lf 2039929) (lf 2039929)) (lf 86871083409438))) (node (node (node (lf 4764852231) (lf 131954482839580) (lf 4764852231) (lf 4764852231)) (node (lf 1466519) (lf 123154966773804) (lf 1466519) (lf 1466519)) (node (lf 1135028616763703452) (lf 8707502788712033533960) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023808577) (lf 8781532987974186729532) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 14429642887) (lf 98965375057964) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 837768490630152236) (lf 139100906021021) (lf 139100906021021)) (node (lf 1062975421309026468) (lf 120955675049996) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277083)) (node (node (lf 2080612377) (lf 131953878720570) (lf 2080612377) (lf 2080612377)) (node (lf 876623) (lf 16577036300) (lf 876623) (lf 876623)) (node (lf 17248952559) (lf 6936714440123032567822) (lf 17248952559) (lf 17248952559)) (lf 3195229)) (node (node (lf 7315234853) (lf 1026938372113596502) (lf 7315234853) (lf 7315234853)) (node (lf 14430150857) (lf 98417297113124) (lf 14430150857) (lf 14430150857)) (node (lf 16980598971) (lf 14898937926) (lf 16980598971) (lf 16980598971)) (lf 123158389719136))) (node (node (node (lf 7379382255801213173892) (lf 878307491057238046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541145) (lf 1144037460319125600) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 693629114103578632) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358904001) (lf 1153029265336959044) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10404369013426366930962) (lf 136352529055788) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341883) (lf 1144024268192858158) (lf 8523341883) (lf 8523341883)) (node (lf 6913040425) (lf 8117306059743079727116) (lf 6913040425) (lf 6913040425)) (lf 3375413)) (node (node (lf 15235063971) (lf 1026926277485690944) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 1062947927746248716) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 78070694854670) (lf 2056371) (lf 2056371)) (lf 3211631)) (node (node (lf 131403384938639) (lf 131956428857440) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950489) (lf 135802839941188) (lf 16711950489) (lf 16711950489)) (node (lf 114852675792889672658419804) (lf 130857722298476) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 878300893584719896)))) (node (node (node (node (lf 1597573) (lf 1134990678310223896) (lf 1597573) (lf 1597573)) (node (lf 434227) (lf 1135033563021803622) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 140754065293382) (lf 14832853147) (lf 14832853147)) (node (lf 139104664395965) (lf 846766895268331556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1216014783430647814) (lf 783718703467708456) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1126004373065261234) (lf 6862999529118679597084) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17248821471) (lf 999873890375745544) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 999920069864292432) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 878307492533633076) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559225) (lf 131956832010342) (lf 12953559225) (lf 12953559225)) (node (lf 13429788191944845590572) (lf 1071933684510670860) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342661)) (node (node (lf 6912548903) (lf 126457260105830) (lf 6912548903) (lf 6912548903)) (node (lf 14698602707) (lf 2023494) (lf 14698602707) (lf 14698602707)) (node (lf 16443547861) (lf 130852219371546) (lf 16443547861) (lf 16443547861)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675520925874) (lf 85771571003420) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492374438441811996) (lf 6936606350433440595976) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140204578824415) (lf 999889283538616356) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14161240211) (lf 1026913083346157608) (lf 14161240211) (lf 14161240211)) (node (lf 35738221912093) (lf 8264925058224903012382) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564549) (lf 639588118269378572) (lf 7852564549) (lf 7852564549)) (lf 3162383)) (node (node (lf 52228882915343) (lf 1135014320561684532) (lf 52228882915343) (lf 52228882915343)) (node (lf 954873085387358340) (lf 846775145363636232) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132507192058031) (lf 90169483231246) (lf 132507192058031) (lf 132507192058031)) (lf 3342673)) (node (node (lf 11342749833) (lf 1026937276360065108) (lf 11342749833) (lf 11342749833)) (node (lf 134705007206597) (lf 17181892736) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114361) (lf 129754989428796) (lf 16712114361) (lf 16712114361)) (lf 107213659177000))) (node (node (node (lf 11208302727) (lf 1135014318951071772) (lf 11208302727) (lf 11208302727)) (node (lf 1368215) (lf 109963243552820) (lf 1368215) (lf 1368215)) (node (lf 69825498701911) (lf 90169080578056) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889394241) (lf 8191345264005464424508) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 3825410057) (lf 107215269134380) (lf 3825410057) (lf 3825410057)) (node (lf 139100905971869) (lf 864793387331960876) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892455) (lf 140746884644876) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 6509813785) (lf 1135009370007896122) (lf 6509813785) (lf 6509813785)) (node (lf 1794255) (lf 1112492471449255948) (lf 1794255) (lf 1794255)) (node (lf 1007699) (lf 8117306060842591354894) (lf 1007699) (lf 1007699)) (lf 3211615)) (node (node (lf 33538124849165) (lf 131955757768790) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711950551) (lf 1112510065246175268) (lf 16711950551) (lf 16711950551)) (node (lf 16846250171) (lf 14764703824) (lf 16846250171) (lf 16846250171)) (lf 16107724944))) (node (node (node (lf 7379454317793767399556) (lf 963857191004717086) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416622761) (lf 9150395792063801491480) (lf 12416622761) (lf 12416622761)) (node (lf 8265145767599913156766) (lf 9445426594857286320136) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224751809) (lf 8781650085962545086532) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 6862900449933387776138) (lf 139651063988268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 1144024268595511348) (lf 12953575611) (lf 12953575611)) (node (lf 1925227) (lf 9445471633052583362572) (lf 1925227) (lf 1925227)) (lf 3522869)) (node (node (lf 55528357437477) (lf 131954281373760) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302181903) (lf 1153019920293822476) (lf 5302181903) (lf 5302181903)) (node (lf 8389599349) (lf 1071934784022298638) (lf 8389599349) (lf 8389599349)) (lf 3342703)) (node (node (lf 11745435793) (lf 1135030260728823904) (lf 11745435793) (lf 11745435793)) (node (lf 1117015867253227672) (lf 999906881429028932) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852565098911132447113276) (lf 738675005982015514) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 109961364463640))))) (node (node (node (node (node (lf 548869) (lf 963877532842246168) (lf 548869) (lf 548869)) (node (lf 12953395345) (lf 1035953271707844708) (lf 12953395345) (lf 12953395345)) (node (lf 6376104027) (lf 1112519962998456388) (lf 6376104027) (lf 6376104027)) (node (lf 139105067180253) (lf 8707709964190497603610) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 147336437276676) (lf 1035914785042776094) (lf 147336437276676) (lf 147336437276676)) (node (lf 16711688377) (lf 756690502258327580) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 846751501434454024) (lf 70925010329693) (lf 70925010329693)) (node (lf 141303956250817) (lf 130849266335814) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 1080987068756918336) (lf 12819325087) (lf 12819325087)) (node (lf 16040960235) (lf 8781496932788888633356) (lf 16040960235) (lf 16040960235)) (lf 3522871)) (node (node (lf 125905424130211) (lf 1135014321366990912) (lf 125905424130211) (lf 125905424130211)) (node (lf 14966972559) (lf 12013748250) (lf 14966972559) (lf 14966972559)) (node (lf 8389566517) (lf 9445723835731228196878) (lf 8389566517) (lf 8389566517)) (lf 3252619))) (node (node (node (lf 1204363) (lf 878288799225069596) (lf 1204363) (lf 1204363)) (node (lf 1532083) (lf 138554572365948) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 135805658841168) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513899808129212) (lf 882795692287361060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7600770206283894702214) (lf 878304193193394216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35738222026805) (lf 131954818383900) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 8707854069482969071624) (lf 15504023779) (lf 15504023779)) (node (lf 3383707) (lf 1071978764487606352) (lf 3383707) (lf 3383707))) (node (node (lf 120956816408716) (lf 1008905281906409524) (lf 120956816408716) (lf 120956816408716)) (node (lf 565315) (lf 1144052857240010876) (lf 565315) (lf 565315)) (node (lf 131957302051044) (lf 1071933684510752780) (lf 131957302051044) (lf 131957302051044)) (lf 3162443)) (node (node (lf 11745419399) (lf 136352865214584) (lf 11745419399) (lf 11745419399)) (node (lf 64327672045637) (lf 14765416540) (lf 64327672045637) (lf 64327672045637)) (node (lf 1040503) (lf 11006509092) (lf 1040503) (lf 1040503)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 963877533110681628) (lf 13221568645) (lf 13221568645)) (node (lf 1515699) (lf 837756401773658142) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 5682236760618164142088) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881518900173848766) (lf 8707854084876131860516) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 5838725143) (lf 131954482937896) (lf 5838725143) (lf 5838725143)) (node (lf 68723570810909) (lf 7084360464600666636328) (lf 68723570810909) (lf 68723570810909)) (node (lf 125909316706469) (lf 9445372553860781031436) (lf 125909316706469) (lf 125909316706469)) (lf 3326223)) (node (node (lf 122608365592719) (lf 109963646165050) (lf 122608365592719) (lf 122608365592719)) (node (lf 12027664488512300269574) (lf 999897532694511624) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9372026984762366017710) (lf 120955809267726) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3359063)) (node (node (lf 7181033517) (lf 1117009268907638868) (lf 7181033517) (lf 7181033517)) (node (lf 12618104422856248672278) (lf 135800021368858) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615723) (lf 120959433146436) (lf 8389615723) (lf 8389615723)) (lf 102264246198330))) (node (node (node (lf 1188963496369373188) (lf 86870747086878) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362543157) (lf 126457260146790) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 120955406614536) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002361) (lf 1062957271447289924) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1269787) (lf 125353654517804) (lf 1269787) (lf 1269787)) (node (lf 1135012671898681500) (lf 1035933474257109036) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6912794663) (lf 693631313797922828) (lf 6912794663) (lf 6912794663)) (lf 3309861)) (node (node (lf 6510092313) (lf 109964250579008) (lf 6510092313) (lf 6510092313)) (node (lf 1925339) (lf 135799081926668) (lf 1925339) (lf 1925339)) (node (lf 2007219) (lf 8781496933888400261134) (lf 2007219) (lf 2007219)) (lf 3178861)) (node (node (lf 7449468943) (lf 1135024766928781398) (lf 7449468943) (lf 7449468943)) (node (lf 16711950549) (lf 882808893070671932) (lf 16711950549) (lf 16711950549)) (node (lf 70926889607261) (lf 122060555403356) (lf 70926889607261) (lf 70926889607261)) (lf 139647641542782)))) (node (node (node (node (lf 286739) (lf 1026927927625547800) (lf 286739) (lf 286739)) (node (lf 105564794585232) (lf 1135032459752079460) (lf 105564794585232) (lf 105564794585232)) (node (lf 6376087579) (lf 120958292295750) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719069) (lf 990876586591436826) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 702640716170477700) (lf 1116999920575774750) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9150449853405299277976) (lf 9150341751067296202780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838175) (lf 8117450172732132589576) (lf 8657838175) (lf 8657838175)) (node (lf 9482770506747171700928) (lf 1071977664975962182) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 33537051025421) (lf 131954482987054) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 1035951073020133472) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 8191237151226128269324) (lf 16846282987) (lf 16846282987)) (lf 3440961)) (node (node (lf 1026919682362613922) (lf 116561655914580) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 22549241934) (lf 12616958003) (lf 22549241934) (lf 22549241934)) (node (lf 16980582645) (lf 103364428267546) (lf 16980582645) (lf 16980582645)) (lf 3449251))) (node (node (node (lf 1597587) (lf 783712106397941788) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337380) (lf 1135043454868357240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398294557) (lf 1153057309057876060) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023726687) (lf 8781532974780047196196) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 79724190736521) (lf 109964250382376) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064504365) (lf 9150611967044938924060) (lf 33539064504365) (lf 33539064504365)) (node (lf 8634112179769926238370) (lf 9445732839631948070920) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326217) (lf 1153052355081388112) (lf 3326217) (lf 3326217))) (node (node (lf 120958896808076) (lf 1035926879670681652) (lf 120958896808076) (lf 120958896808076)) (node (lf 1859779) (lf 1144046261780856928) (lf 1859779) (lf 1859779)) (node (lf 1957999) (lf 9445723834631716569100) (lf 1957999) (lf 1957999)) (lf 3293515)) (node (node (lf 2751782921) (lf 139651399532611) (lf 2751782921) (lf 2751782921)) (node (lf 1531287651155091524) (lf 15838576691) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2089207) (lf 130852890460196) (lf 2089207) (lf 2089207)) (lf 83572548526104))) (node (node (node (lf 1105927) (lf 1035913685531148316) (lf 1105927) (lf 1105927)) (node (lf 2023609) (lf 102264245534764) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520916) (lf 639585918575034376) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023841377) (lf 882808885755805756) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10671546515) (lf 1135014319756378152) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472891) (lf 1117002670025932840) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705543946405) (lf 107761535320076) (lf 134705543946405) (lf 134705543946405)) (lf 3490073)) (node (node (lf 999903581552459918) (lf 1008913531397734458) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490495625) (lf 806222408020246540) (lf 13490495625) (lf 13490495625)) (node (lf 9372022478413690945710) (lf 140747018862606) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3391835)) (node (node (lf 1342130966965370914) (lf 1144030866671910996) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14967038103) (lf 1062947928685772826) (lf 14967038103) (lf 14967038103)) (node (lf 17114833147) (lf 140750642741316) (lf 17114833147) (lf 17114833147)) (lf 13422952587))) (node (node (node (lf 110511187435657) (lf 837756396606275614) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362543145) (lf 139651399680126) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 140746616209416) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358969585) (lf 999906875724660804) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10404224882845128286226) (lf 16107266092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523358271) (lf 1117015860944044076) (lf 8523358271) (lf 8523358271)) (node (lf 135255904018598) (lf 7231862344203410636812) (lf 135255904018598) (lf 135255904018598)) (lf 3309867)) (node (node (lf 1335331) (lf 963877535526600768) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1112510063635562508) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8707745986390446866446) (lf 2023603) (lf 2023603)) (lf 3309933)) (node (node (lf 12819226767) (lf 1026943873429831776) (lf 12819226767) (lf 12819226767)) (node (lf 16711852185) (lf 1112511166368432188) (lf 16711852185) (lf 16711852185)) (node (lf 70926889361469) (lf 129757271130206) (lf 70926889361469) (lf 70926889361469)) (lf 878294296514854936)))) (node (node (node (node (lf 1138821) (lf 131954482806808) (lf 1138821) (lf 1138821)) (node (lf 1080969475363504272) (lf 131956831969382) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 14967087323) (lf 129754385449030) (lf 14967087323) (lf 14967087323)) (node (lf 141304224522429) (lf 1153006175592775706) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665754) (lf 109961632120860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838161) (lf 9445615746041636225032) (lf 8657838161) (lf 8657838161)) (node (lf 9482761497348356702400) (lf 1153043558988234822) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6241361933) (lf 1135014320159031342) (lf 6241361933) (lf 6241361933)) (node (lf 11806492703664705601592) (lf 131956697792612) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639378441399517284) (lf 990868890010042380) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195205)) (node (node (lf 1026919682362613892) (lf 123158725681248) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107603027) (lf 13154803780) (lf 6107603027) (lf 6107603027)) (node (lf 16980549861) (lf 120956614574106) (lf 16980549861) (lf 16980549861)) (lf 3219847))) (node (node (node (lf 872488965) (lf 837755301926486044) (lf 872488965) (lf 872488965)) (node (lf 134702859460773) (lf 1144052853146370172) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718556701) (lf 5239505895649074839560) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358985951) (lf 1062939679261245476) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 79724123619464) (lf 963877533915988008) (lf 79724123619464) (lf 79724123619464)) (node (lf 35738221977645) (lf 837756396002181150) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852630117) (lf 6051171644292049518604) (lf 7852630117) (lf 7852630117)) (lf 3260685)) (node (node (lf 2080563215) (lf 1116991672963498036) (lf 2080563215) (lf 2080563215)) (node (lf 1459221259480481796) (lf 16577003528) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13503584176538449985582) (lf 8781713105571002810380) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3244369)) (node (node (lf 92919941079177) (lf 1008922874092453972) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832804037) (lf 15973376110) (lf 14832804037) (lf 14832804037)) (node (lf 8658034745) (lf 12617121852) (lf 8658034745) (lf 8658034745)) (lf 86871082819614))) (node (node (node (lf 4764917767) (lf 1116978478823964700) (lf 4764917767) (lf 4764917767)) (node (lf 1564839) (lf 1008901983707070510) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 8781289765007005958152) (lf 1826911) (lf 1826911)) (node (lf 70927023611969) (lf 9445615774628938547260) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7895918115861830975622) (lf 107214463729708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557138589) (lf 864790088797028396) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099004218327990436) (lf 122055186694156) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293467)) (node (node (lf 4362330141) (lf 131954483085370) (lf 4362330141) (lf 4362330141)) (node (lf 876635) (lf 806234502648332300) (lf 876635) (lf 876635)) (node (lf 17248952557) (lf 7231862345302922264590) (lf 17248952557) (lf 17248952557)) (lf 3277149)) (node (node (lf 4094009357) (lf 1026938375871692886) (lf 4094009357) (lf 4094009357)) (node (lf 16711868629) (lf 135800692457508) (lf 16711868629) (lf 16711868629)) (node (lf 17114816747) (lf 15838576710) (lf 17114816747) (lf 17114816747)) (lf 125357412974692))) (node (node (node (lf 7379454313395251101828) (lf 109961767116830) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8120639529) (lf 1035953268285292644) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 693629114774667272) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358772929) (lf 8191345268403510935620) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 87421711769747) (lf 138547794247724) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 8486511175887282241582) (lf 4228243487) (lf 4228243487)) (node (lf 8121016361) (lf 8191093036038052151308) (lf 8121016361) (lf 8121016361)) (lf 3391797)) (node (node (lf 1017911383462019235) (lf 1026927930309902400) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5436465167) (lf 1112518859728715788) (lf 5436465167) (lf 5436465167)) (node (lf 1859763) (lf 990869989521670158) (lf 1859763) (lf 1859763)) (lf 3244399)) (node (node (lf 131404458745999) (lf 131956429316192) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711753881) (lf 107764152664132) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 140753327095916) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 878304192119652376)))) (node (node (node (node (lf 1138823) (lf 1135014318682636312) (lf 1138823) (lf 1138823)) (node (lf 483379) (lf 1144040758518464614) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 120958292295760) (lf 14967070931) (lf 14967070931)) (node (lf 139104127525053) (lf 8117414159328276348964) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1216014783430770703) (lf 878297596123529256) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9224227824150620029082) (lf 7084360458003596869660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821469) (lf 1152996279988043784) (lf 17248821469) (lf 17248821469)) (node (lf 3416479) (lf 1062970465587003472) (lf 3416479) (lf 3416479))) (node (node (lf 121506572230797) (lf 109963243511860) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559293) (lf 1117019164847833190) (lf 17248559293) (lf 17248559293)) (node (lf 139104396091627) (lf 1152998479011299340) (lf 139104396091627) (lf 139104396091627)) (lf 3162439)) (node (node (lf 6912598055) (lf 126457260564582) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 655411) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 140747824168986) (lf 16443547829) (lf 16443547829)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 109961632899100) (lf 4630618117) (lf 4630618117)) (node (lf 1098979476296319140) (lf 1035913685866692636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890978005) (lf 630578719320277000) (lf 123709890978005) (lf 123709890978005)) (node (lf 140203773386943) (lf 1062939679261327396) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 945853788618670227) (lf 1026927928699289640) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723839311917) (lf 6862999530218191224862) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778560549) (lf 8117206980551277395980) (lf 6778560549) (lf 6778560549)) (lf 3211535)) (node (node (lf 87421577519247) (lf 1144013270727770164) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026930679425286276) (lf 1112492471180820488) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203907735759) (lf 103363622961166) (lf 140203907735759) (lf 140203907735759)) (lf 3375445)) (node (node (lf 101716168319113) (lf 1035944471856726100) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653364932) (lf 806234503587856410) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018041) (lf 130854501072956) (lf 17249018041) (lf 17249018041)) (lf 9664815148))) (node (node (node (lf 10134610055) (lf 1144000076588236828) (lf 10134610055) (lf 10134610055)) (node (lf 2023591) (lf 864793392700719162) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 103363220307976) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926620958785) (lf 8781641074365243818044) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1261038683667218440) (lf 13423370284) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 864795044787683484) (lf 109963645501484) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7449927779) (lf 6051225687487578062860) (lf 7449927779) (lf 7449927779)) (lf 3277089)) (node (node (lf 6510092319) (lf 1135014320964337722) (lf 6510092319) (lf 6510092319)) (node (lf 1925327) (lf 1112496869495832588) (lf 1925327) (lf 1925327)) (node (lf 111830139851395718072385586) (lf 8707601871202370748430) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3318163)) (node (node (lf 59926403915789) (lf 131955758227542) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711868617) (lf 1112511164757819428) (lf 16711868617) (lf 16711868617)) (node (lf 16846119099) (lf 14898937936) (lf 16846119099) (lf 16846119099)) (lf 136349106659448))) (node (node (node (lf 1155211) (lf 963877533244899358) (lf 1155211) (lf 1155211)) (node (lf 12416622745) (lf 1144024266716463128) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 6936714436824497684488) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224686305) (lf 8781713136357328388164) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 8043492070650799079562) (lf 864786795295408174) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 1144024268998164538) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 7231970430594467725324) (lf 7449976939) (lf 7449976939)) (lf 3359031)) (node (node (lf 55528894308389) (lf 131954483134528) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449862223) (lf 1153057303689166860) (lf 7449862223) (lf 7449862223)) (node (lf 8121131093) (lf 1152999578522927118) (lf 8121131093) (lf 8121131093)) (lf 3359091)) (node (node (lf 16174669993) (lf 1135030264486920288) (lf 16174669993) (lf 16174669993)) (node (lf 1117010369560772760) (lf 1112511166905303108) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792886373586534460) (lf 738675006653104154) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 109964250251288))))))
set_option maxRecDepth 524288 in
private def p27966 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27f41ca817f046636a46d186f50bce12cc3bf431384d208742d586cb12d227b44fe817f057608bc37b869f0d9a26541fb8f25018a037c18981ae92d31b2c32e81671e4a0fdc4d448058f3a1b32365c369089e25a44b88975130a05fc2188da8852b1eec0a985ab078216b41b48361010602041238249049a0a1c2de828d100a0fc41f586cb12da25a44b887f90b1a03144c88943136626243f989690b1a25c41b48083089e26142188d97052a06ba4d9c5ab05ea06ba4c8c083054617542ed89850c9e26224b6c3c10056009c1b483a1049a092412385ab12da03140b389b70b1a26cc2b88991129a175447389fd0ca228024c8c58d0b5626424d9c083054625344c8c2e9035d1dfe353877f0abd26363a38ec692db0da41b0808301022632365c15307820da440283eb07e20a34143824d04921eec13485ad06c2020c040896d0d96263679288090cae20843f9c5cf1e661912365c24904d21fcc062821d0b56020c1ca858d01be1b2c36686a70d3e1d1c37b87411d8e08c41d582a5054e121c78b894c92db16ac4b489710ff20e542c680c501be1b2c36686a70d3e1d1c3a08ec7090e0eaa4a5c4a709d921ee29d84ee900b007c00b828d00f21f3a400c79d0ded1ff62ed86448fe7093412480830102056c0a4887a8f9f3ce43e741af84d208740d981af1dba08ca132c6a70dfe09120a9c15307ba20020a9c5ad100a1704146828702a60f7c3f941538b5a20142e0826502a60f5c4c84153932a16b42e0828d07f60a1c126824902a616b42e0828712ca16b42e082490cae252c14687fc9297030c4d685cf0c8a11e443b41538106020479280c312962614448865702a611e451b494b8cba2592492c93b0cba246a402c595100a24941ef891e900b00a42ca80170b22064c2c9858f0f760da440283df07ba113c4ca898d129605fc4cc494b9b5210c44d449479042193c40e49058052007c32186450a8214ec1e78f30900b16442c785630b5a1eec4ea89e51002274432e864f12da27744f4830309ea190c29d89d890030fc44c84265850e0a3413283d707ce1fce4b6880502ce2742132c7f3051a0a1c1328801136625a41ee8167136d1fce140828d050e1fcc48d892507ba059c4934265802e0a0414682870f7600a400f82650b523b8c48283df00f22cd40d9818d171524161268249010602044b6815b029221f2132c287049609243dd80811e4e251c4b6894b04ca066c48281f90a7a27724a3c28707be251c4b24f47831a135a4a3c3df07ba1eec4a38ee302ce2652793c9471e4d3b8e1468287049216b43fc8811100a0f744048f250cae205441085cf0a76190a4a3c19d1dc609944a3894b8492091c041894b0546176c2ea89e90ca22792793c9d907be26724a3c249048e020c1ef83dd132a251c32b82a30bb626b2771c28712da0f7c4b242658b1a087413282e9054e232612286ff0d4e1bd411847bb919216b43dd88b91dc622a4793858f0b820a340b387ec9dc71eec45c88c50b5a020c014801f050e17042b185670af616442c785930b2a22f446688b11142193c10e88d10606191432182a308ae150429d88a5118206ac2e585a90946098c06083cf116a0e547718ec68f77007c00b83f507e21eec03c8f389e8b163c2e04f438606173c7a0cf050c893cfe16d812a9e7b15d41314f3b8b9e15e279cc08100fe02da782c36906c2020c040802b0052007c00b847d1e0a052279bc0b70fbd3cd6041807f024d3cce0a4847c81af035c1314f318356098a797c11719913cb6084810d19a93cae041807f18b6042461c46cf8d461b3a794c47902a53afe1138ebe91cf089c2d785db0af1235646a817d02f624aa46ac8e702fe235211dc225047508fe112823e9e4f2334454865d11713c96404881d0cba1fe275fc5db1d7d3c8e0ed85010a353c863d287469e3f173c3214c3b80fe30ec0ed8c849e3b05cc0d5462b883a03fa11cc2250471189e31585630c4d3c6e11385d505412b1e139826d158d3c662b884d29e2f089c14d4f158b3218a226dc5b1034a12b427544d589aa159426d4f138b3a1342788c67706061912787c3210636098a3b2c71b09f61a7634e87649e1b01fc02480908e331dac381c7870e311bce025833e83d307a412286f30f1e1c0a785c07f00960242784ca3313f2195c4c04f07834613ba782c0cb019211f41b480329e0702040544f01915a13dc4ce48eb91d613dc44c4eff8f2a1baa77ec10708a93bee19384b900760cda34dc0890d6a1a6c38c83369df312e428c4ef784f60c8a3abc7790ead3bd619384c1066d3bce19384c100820cda778c039036601a2377c69d0ddd3bbe283836c830b01041938337030a3bb638d86e78ebe1b9a775c41f0af11bb63cb86ec9da33b443764ee988460db2766c03d1d9a0222773c05300d13b961e38ee38abe1d24770c79d0f011c7e3ca871e9dbf1b8c3cb86aa9dbb091437a87a50dfd3b6e0de80769db31bac3ca86b09daf015404e4ec5861e173c7624ed58d621af63ca86bc8da31e543684ed38da63b463cb86be9d9f1dbc3af86b89d9b060c35a86e58f0e1b92765c4bb0a313b2621885850bf13b1e1ca83c69d8b16bc23a866b0c893b0e1c2854c9d8316c40d182629d7f0c241514ebd8612176c14f4ebb871202b275cc187031600ca278c1a909e13ade13382a7062d29f6133827114f9) (q (ReplayFast.packedGroup 6 0x36a46c6811119951f8e0a781af0f760b3c45c865311a20c0c2e788f28f77020c03f8029002e20343dd86590ca60dac3f188cd114a234431385cf0a4618940968191117a166c41488a1056a060444047e38f761964329836b101a1f8c4ae89610606251a3f1c7bb0cb2194c1b58819126e0c0c4a3820d0fc52206041807f1101251e2d786270b9e148c321853b09ee13e45024937810601fc014801710be28dc15a86270a460644509817d1103387c6fc811119d92066041807f02550dae1b58a2b144e189c2e785271013165c31247bb93ea1e7e10687d28807194c47d41af829e1e7c1b4844f08a2020c03f81af024a0b6c40c41af829e16d43cf83fd06d2113c228808300fe04944a382db05aa187c49281af0cbe1fe44c4891f02ba21ca0d7c029002e06342da83fd0806169445c89b7101228044a6892712e21eec2bf891f02f60ba41a788811876030c0d7492b8d9e1e42120c22504811e7e0a783b1076e0ee43cf49258ca619544b848f3914a231446885af0c861504426c1c511392036041822712491fc62e786228f7f23bc10687be8f3f0da4041807f101a04942298f1b0f3e21343f8808300fe04944938849129a0ac4666888d8212363a426c08300fe0494112823d04f6213432f88da8f3f020c1b4807f024a114c01480170f3e0894120823d032209ec42686530cbe26244be85cf10af148c311484d9012215c424479f81060da403f812508a63c6c0148017031a1e7c45c892702f623fc6d0479f8052005c0c6808300fe0494329865f111a1e7c479884c8f3f181c3cf48f381063c6c03f81250c4623cc0bd84971c3a23fe16182af106d23ce499893f0aa616bc1818642911b020c03f8125111a1fb2406c153089a182c30f880d0fda22e4446c1631051203640687f111c5215e0b089708fe320ac0b187f0909b1fe40b1883a9033236c32f88e2901b0dac0158029101a089416c82d3103225c432a89f5140216bc2bc884d047e0924321853b09aa12ba426c029002e064425384f713e120661128029002e194c32f8989128625f42d78579103208fc0c884a709ee25e240cc5af0492190c2a081c511fd20360148017031a1e7c3ddc4f909aa27b23cfc4f909aa21340b1880c82a70da422982950df20b5c0a946f99172196446646cb924e196449d46a190021e2a14ac29513fa196c4b842958cb2197c4c2415389ee13e40a9865913da26644f84153941e266450d414f810601fc01480170f76054c14a8937043a09a44ce8429029e1b2c42b89f9103211341db8125145e0a942c3865d13020b34479818d12b205ec2e5822f0df21a843cf85fd0a22145426a8a0a903327e440c8369010601fc227812505b6264242bc819126e0874041808100fe1264225814b145e22342c3812501860a9411889950ded1b2e4ce885702a60da449586cb089d24ae1f989a490af054c4ce814f0106020422589f910ae0b6c4c08f0902be2234065830f0291215e0a7808300fe04920a7c15310ae26740418081029e24ac4fc816302b2059440c888d1302032c3efc3010291053e42b8369010602042288499029622340ab87de8297052c12c814e9333129c4cc49b38b5e3d0a4cec153010601fc093896d10ad266601480171e8d26362cb852309a225a62b88620923f0c3c48f429582a6020c03f896910ae049c0a9896910ae269414a808300fe04944a382dd05ae0fcc24c8a2f130220643288a33131a020c040830f029d265634f86cd01be019479b499182ce26024c6c15b11191c46352871092d3041c0a989a5052a0da44b6845107e620640b087df8fbe25a4511496d931a020c03f896c931b020c03f8f2d1e5d25b67968d9692d308344c0494786d2020c03f8127024a0b74227429582a60a54495c3e51349249617e829a852b054c14a89e107aa269248fc0830102034c794429582a6288c4fc822506d20d8404183c1052a096c2b485af054611ec5198f0912b2193c22e8a2f179a0b641498bee852b054c4fc85a1044a0a5413d891f1466193c51782d90479247e181891f0c86176c4ac87f30406244248fc5411222247c16588f3038a256248fc27b0b42246e112823c91ab01cc1a847f3838a23ca14ac981052a2064365c3ed13490a560b389f882a70a54189815307d6247a0a9c313052a054c1e085ad0f760da41b0808301021b2c49388d50b221704124824d050e246c49286570fe624fa46ac313124e0f04015802706d20e842d6836b005224ac46a85c1048e0924143891b124a195c499893f0b9e15e4321853b095d23562d685630b1e249449d864f126624fc18186430a7613d449746cb86260fc448f43138b5a165414085c0852b16b43dd802b0052005c11682950b8215942c885930686064c18983f1133205fc6d184f5097226844ce8dad0aa613a2189c029045a005c2d682950b8216440c985930b1e15ec2b187bb02a60c4c36588d5139226ec32789c3139a0c0c321853b09ea26fa46ac7bb02a616b414a85c10af616442c78593005208b400b81930d960c4c1b4844f0ac609a41e08947141e193c50983030c8a3c1440688d512d1251e1b4844f078216b44a383f71352193c4d683031e81251e0bf826912d2251c1818643102a13d429d881092d308742d580c5046636a437a84870d4e2632365c369089e00ac00b834304d208742d589b713da) (ReplayFast.packedGroup 6 0x197c3e541af85e63c220a9c5ad051617020a7c5ad0b8103063cf8746803f053c37c865f0ca6054c00f80c1010201fc22383d9035e234427b84f9135a287c50984a70b2e148c268834f016e0a520d7c285060606bc16d832287b328ac4d083e1136506be14283690b5e26cc18185cf07b2247c32181af08a22062223c44705e51be60a9801f029e00a400b88b913ea1be427b84f913e227b425385970a46063426946f982a61a8c0a7801f1172054c17985cf13ea16bc27b84f913e21be44f646ff8b3608fa223c97d0b9e1eea179c9250fc50a563e986530fcd054e0a9814f003e0a544b688490cb2216a14ac1531e6906be2d7836906c2158c2b38645120a11f20a9c14f003e0a54450830301820a141b4844f076e0ee40a98322803f03040a7808300fe0fcc17981270896007c22381ae803f020c03f81250f9e007c00b80771342083417089650caa196c51b86fd861220da352c6a50df908c610e823085e703041f9883f01820fcc17946418b5e173c32046cb82ae1f2a179c083010225b424c814b10ee086e041807f0436335c0848d988437020c040813b026a34ea0d7c9a90cb6259206bc79d0e8103060a781af01ae030417986550c9a261410d86cb10b60da422a896c8d972334041808100fe00a400b8127088e126449d814b11ee0634448817b1b1a04cc69e42f3946e196c4c482f311a2020c040807f0052005c3658127088e126449f814b031a23ec44a817b1a7a04ec6d546cb86d211544b6885e888f020c03f82d70249100e49580de84370f944d440c18436030440a820d0f5d030610d80c100ca06bc3538083010201fc2018447093202dc0a581550f69111e0d7821b0d4e03044b6840380ca020403f80b70f6103060d7821b029e09e422386a70106020406f80c10186100c3ef88248807020c040801f002e25b4795849900f2052c1ed8402888f053c10d81af0d9a1a7c37b84470afe09e435386a301060204365849902961e3c10e8231054a203447f87be8d971b2c10e896d105208cc0bd882a888f086c0d7844713861bfc353c44b0d4d1bfe00f801710863cac10680728d47089416c827b0b3608f2223c21b035e111c35186a7810601fc79f46a387ca20fc223896c86d716c44a542f387ca26b210dc0d7035e053c10d808300fe049c179896d10750bce03f8083024e1954410816110bd086e04180810932112c0a5821b0caa20840ad88948437020c040814b10761fe40aa887281af06bc0a785af05e6173c06b821b0932112c4278f1111121a8c41d81550ff1086e0a781af05e6035c10d84750d4e0daa365c96d10650dae06b85e30c5a2054462897d06061f6c41b820106d60a9416d82d90d9624ca353c8890d47056c40a421b8b9e16bc3228309061a255440e890c81af035c42785cf0b5e1a8c24c844b0c8214ec10d86ff0d4e056c0aa883a8d47035c42786a30437086c3f646a38d461f0c31f84a08f87095c2d784f709f21564291887b14091a8e06b884f0b9e16bc41b86430c8a14ec2a0845708de204413c840304361a8c10f894302b621b210dc8a902b6218a06bc84f0b9e0c0c101883701ae226442688a481af16bc788846f04060c0c41b84570c8614ec408840304f21a8c10d821d01ae09ec44046a38b4a13dc485895113b2066c17882450e0a1a8c3a58ec7137e0f94780479f8f4a1e22179c5af035e053c3cf83030f8620dc2148499109e3c4432385c310d6080c29d87c70afa0bcc408c7ed0dff13dc40842f385e6218c353c4f7110d0bce17988a509ee2542179c0c304f2169410f82f30d4e2274460819f048a1c04382869f0d461e043a588ad07ca0f6c45888b5072a157c27083c88d4f09e42d288bd0d4e1bfc122819d0336242a45ec73f09ee3c041f283db137e276443ec395075521ae4aa87db10d620760e288ee8f3f053c3cf8a270cb625f23cfc1af0f3e20744c2815b109e22423cfc14f0cb622a42d7879f09ee15c44bc853b09d11f1e46684f714351f0e3df87c710d61f6c3e3886b04061f0a435c201041a24323e3c7c7010601fc106882f824e20ba3e3c303106e07143e3484f8106020423a814a81af16bc013801f0c861914482884f08ea035a41bc083044e176c151482f92da214a3c7c86b02aa20ca365c2790b4a08742c0896d105e20dc412819b05e2030c4644403818a030c43e41af8d96238c365814f0806053c32c81af0f1e2074041807f02c6049c42d478f8d9623bc3c783030b5e173c321853b0d9623ac0a748198aa618823c7c14f0cbe236c365c14f0d9624943c787e39312197c500478f829e1b2c3f188b9117a27d2387c70f0f1b1e3c3c647e3829e0a542e7865f12fa1eee454879f8b5e13dc27c897912ea1be629d84a709d6095c32146cb835e053c3dd87e30df219643cf8819040624543dd86cb10b60b340e2895c8df3053c3f188a1103222f437c479f85961e7a45ec5af09ee13e44f889ed0a76129c27448a19142280432689fc914319643298a368f3f20643cf865912ba080c0e28914909f00a400f853b0a8206aa40cc9f50cb2289a365c6f90052005c0c688190d951f8e0a781af0f7600a400b82db05b206343f1884f114222f43298819124d22f640c893e91432124329885e909f16bc18185cf0c86228440c84f710a614ec42748a1926614ec440c4f7125d20660bd808300fe))) (q (q (ReplayFast.packedGroup 6 0x21a62ed83090539218e09e87b51093002404d48058372070413147ad813a002c0e54765864e1d923cec56911511e6e1b889048f2f0dc41c74795871222c23c3c38510d10cd6193833486670c9c1994337864e0cda1e3c5ab078d1e162d58ec68b7316942dc43c98b560f22319c5a70c6518c62d38630869b0ca41a6434586520d121a5c32906950d2619483488f0713cc591422f843a08ba119c21d04650d1e19483468f030ba475b4773844e218a3b0c76110d91d8e1c388b88ec30dc4402470d870a2122378c70d0de11ba638686e88db31c3436c46c78e1a1b1a382c7970e091b8e3cb86e2882b1d8420a474b8ec21d2a3a1c7610e851d7e3ce87808e531e7439440b98f3a02e23adc79d0f351d463af87ac8e171d7c385474f8f0e1d8a391c7870e451b263ca86c880271e54009472f8f2a1dca396c7950eb5157e3c2855e8e571e0c2af44158ea21052394c74f08290d6639683588e4f1cac1ac47058e520d62380c72f06b11b263938358848b1c1412246998e02091205cc6c90171004e34c8012921b0c9c25c803b121925661be8ed692ab011c19f47e386561f8a353c5b10d4d25462d78f1e8c57020c315494d84ee2b1a4a5c5b11e0d0406041810081fb020c07e41038106040a082c0830209029604080a4928f020475d40ad810202b249bc27314f90a8e11382a28543089c15046498b5e1922321c5af0c8503fe04180fe87430cb41d0409380fe024a04ac07f01290cf6195833c8c8f16bc32340bf845602fa276c5b109d913c62d884f089d316c427444eb8b6213aa277c5b109dd12be19784ae86770cac19d434386560d0a1a0c32b06810cfe195833e82ef08a40bb40ab810202aa053c081014d024603f8090811f01fc04743d38b660f4a414c32b126d02a61c480a88adf15bc41449438cf2111a379c32b0de524fe1d1845092771c5c3554937809a0ef4267834291df106c477469b864e1a6a499c35d08a124be0f58f1c925707ac131477b8ebe1dea493c32b076e0d0a29bc62f0a6d24961c4891f83e6152248ac04706560edc1a7833c8d671e5c359469b83b61a6a359c6b31221017602d805c9223076c044405d80ba098a486c33712171c6428c48ff807e23fa482c03711fd1abe38686ae91ff0e3c03ec73511a2021a03dc07b002a01f247dc5970c4523de2f9843a83eb014c4104197893a1a520c7c2450abe3b84380401b832e006c0c740a9810201840fa80a891e704fc13148ef883215e2475c02f017a21ea436c86d06f20dec753489581c601ca389c11511291b5e37786d68e0f091438987068da71e5c36948b98102108c0a188b891c7238c670810d1a05238e08481171c09236e35588d18f2e1aca466c32d06d92326195804d067d231672885eb1cad23061138ebc917b25cc4c58653130522e607f8021014d22d62ec8644910317cc28d46eb91021baa458c63b03ee152a456c11502160464674484f86aa0d4c2f9884e915315c428784ed0a9d229624a843a853f089c14f484f909e146a3c0c7810abd228607a800f0399227608581191c2122660118190912b042c673469b807e12e434d48918eaa1cd23b4c7690f2e1cd2443c32b110e113a444c3bd076a21da443c3bd076a21ea440c7950e290a76113829c909b18e442646e18e1a1b8243dc36d10ef143c286857890e70cac023834f067d21b64028e8706fe3a0a402c37506e63a523a0c8050e8121ae017836c90d318fc23f48678c72152a431c5d50539217e1b6885b865e15e242bceff0ecd1aee38686ba8ef30edc22846df8ef21b7a3aac7970ea9213e3b687570875213624e847e9093105c31c849b08fd02be03f8059015e029a421c119087520ee01b8088906f16cc2d78480906716cc2d7847a905f12e425f8e4c9053094c2bb84ea8ecb1d9419b4825892e3ac2410c03700d120760ed808a8dab1de436a48198aaa152a40ac04700f1204630286110af11fe63fc8088901b08ac11480328ffb021c3fccecf0a351e3e01f878e8fe7009c00c80948fdb124c1c9476f8ebe1dba29fc35f06ce11f229cc53f0a720db23f3c5af06121ff2322c5af0c891f8e023834f068108f6112827f04790a6e113829a8e631cc41ac47df8e2e1cd23edc03f0f9f02243e5c38d0f8f1aec386873c85370c1c14d47bf8f7e21a23e1c0690d5b1e1c35647bf90ce071443647bb8f2e1da200fc64b003d0a5e10f82968f4b093412481488f471e943d147b5881e04f407847b18d7e1c5e3cb87168f1f021c19a87098d761c3438e46fd8e461e1c36046f98eb61e5439946cb83b61a7e1be80550116086e76a809a835f1e94384401f843606bc00f808301021a7c24c844b0296082c10487b10d961ed237bc1111b211a7e00f821b04163cd434f46a7834613b210dc1af043625f404180810dee1264225814b0d4e214a37bc08300fe20ba353c1571111086e3538853010602044b684990296086c444469f92da1ec22e0cccf021236421ecc69f0dee08c20d7c01f035e170422383d88b8306bc00f82070fb50a562d68f44835f1e3c00f81af04160a520d7c01f088e02043c781af0df2244437e87f30b811ebe1d885788f3f165c29186208f1f082400f474783022e2237cc30d0a8206840fc45c192b2250c32f894c888f16b41458f4487c30c342a443d993ea288c32f897c85e7165c42b42958fa6) (ReplayFast.packedGroup 6 0x14c01d83270d561c8439a8067068e0e3406d848d02c6021c3c786b51d8e1c0c2c483369f17114405e83db07413e2620e84509f0f0ec41dc8a369f0b3dec7c0c7c717253dee01b8f77822e021a4d4cad3071926961c289a88d532694354495d8dda234428081db0e0a0224202800512ba040a076c6ed11a214040ed8705011602240768005039928ce29685270ba228ca7b4c6a300353d96098870c9ddb124c72fc13306ee2bdc1c64e5d8d8e1cf2682c0110e6530f62068b8f8d921cca57bc7330d7a22e219cc3391b691c960ea8b8e8673317c6db837106a20ce4029872500722fbc35486ad0d7a1c7c39b896515ee2e4c7858dbd0162012c04a8db706e20cac61e811f1b1e34fc63fc133013530f672f8d650252141c72b89891cb92e4e249838c95ef00e40ea8af6971f140425d85191eb21ba63748770960300e45f7879715a71abc39e472580a60d4419c804b1b6e1c945c88b9517262e3c6d08091016234fc5808ad31b792c061b883290a021e5c39a87330f761c1435e871f0a36146404d8e5706920d1c2c185c9094604dc1cc8ee495a7133461d8f7b124e0d0c6df82051b720f940f3849315a51c966d0833906a23c2c02580951b6e014c1958b91172a02c469f872506e20ca403f85110a021e5c39a87330e0a1af438f840512b2026c72b8965068e071409881331b7636fc1e08d8f070a262423e8481023e143c24e863f0a7236e414e8dc10c4e17ac58047259b7a3dec26689d50aae082c1028927068636fc6e081911b720f9439240b981721a6257bc50100a60dc43cb87350e661cdc3dd871f0d5a14644f8cf6506911c9627181e70922136c57b433986a236dc4f88035009a0ce463f8c3d19da05c4680872503663bb47bb8d048e4b340402981d51a0a275468389650e4a1abc5f74c7f9f02321c63f837103a63da27c0cf851c36074c7c04f859ee63dae0e98da09ecf06cc0e98ecc93e33dac1a88ccd1b6e27c47c08c8706e23d9a7c1c613089d3e067b98db493e327c462f4f7f91a23df639a879693e336d46db879b1b7a045c0e98db913e236827bdc4cd068627442934f798e461cda50dc5070aa607cc1c480a91436149a7bbc05306e20e3c39987370e3e1ab44b28bef1a0e30ec6764f75912210f2767c5191d9e02227b9c0371ee31e5c7b7c7c701113db620687049ed736dc7b58db506e23da27b5c1db19993da66668f67871e1cd4468883b18bd3d9627a8ee69ec701043758ef49ec3008403c4f5f884605427aec5070a953d6e01d837d11721ec419b4f5982e2060a7abc1b31dd91c064b687009eab175414f4eed807212ec5f78edf9dbe060a178ceed030507a617881e89ea70dec50f4f5192563d3e0a280a69e9b129c2bc4f4b8842107c7974f4980aa0df404d47278e461c9a7a3c7171df502be1c38147015d33860818ce101fd3d1608f808e9e8717ac24a843c9e83079c4ac4f3f88a611442cc85d10af13ce62ed83090c853cde05a809082d30c440b44f3589c6140c29a4f33884e10947974f318a1a0eea797c4c3099215e2458c0b111613cb6354871f12c93cae4e68e570d8e1d62794c13311713c9e24c844e9e03011c1958955067a130c4e88f0107753c9607180e104c52256402889490bf105c24c845108a60ee41d88607146e217a78fc59709a53c761bf86c89257029c4958f029e230e842bc4f0980b202cc4b04f0789321142782c145028e098a495c30b12553b6e022805901663b6a4e6c48913993c06213836c87a30f441d04ee98d6a1c0c77d4ee3893e113a770c503039523ce02f806104c5104e0a088f28823104420983ab1daf1d0c3954ed5946e0db2763c395078e0eac06b87489d7b1c1c3a683c70f0a102421c499d881a04cc4ce80f09d7721dc4c44eb781ba1c1c3a64eb18dbe1b0a743c045037a01e272bc3810276026a728c3070539387e1e583a09c3b01541be81330212381604d8ed5010d37e627f851899d3141c4c4c083131133861838772987713344ea4bef83663b9a5e6c05100cd29f653e80869717012404a4b3586f6138c1a24ac7811229f63848336946f142c519c5090af128be0c681910996246a515c34903c613742a4497983a6140c0b88978944f1c143ae4a2386560db250fc5030e0926de1bd89b694370dac2a449f9870227e2509c02d0321232626688c8941f0df427181e714170d2437e8958927700dc0d989bf12762082500c4cb098a2802502c4250af1233630c860711de23342bc4a0191de114c22886070f5d0c16182877293fb236c41d49f9827a026a4fac04d13e3133449349ed80160d224f4c6130a491eb635c86b10dde1af43d649e58d6202324f0c04d099a0d0a4eec6670c4922a61c188a892cb0dec4b249d986be149a4eac5070aa6149a4e8c50b0a120eee1d983bb0af12736203843893931aec04349b7897e26da4e1c71f0e2926fe25f8336937705f419b49b7866e138c38a89b38e3e0d224d6c049011d26a631c847a934b1af404d499d8daa1b0c04d49998bc614724cac04b124d26460b881ca93130e1477449858a021c124c0c6c90ecd25f6378873092f3079c0e5497586ae10ea4b8c4c7099e15e24b6c77b0a690046368840d01e20044364496589c60d224b0c045037a01ca4aec2910399241601b80869173014404d48b183e602aa454c05103ce0272436c0510139)) (q (ReplayFast.packedGroup 6 0xd74053507f930a1cd283ec37f0e011106220836ca0f7014472b4f6782e212fc7b3485b865a216a774c03b03b63ba4044507981622c7a43dd0170f2d1c9601c8724887f0cac1da843f10f51ace3598734a0ef076c7b950758652101c1bc86c8a0e715242a3830f0a1e41c623a86448e4b06cc3924739891a0e4a21cc43906e61d5c39c4069836600e40344af786ee2bdc5c942f185e20cda837c04b076e0cf2836c377172541ae02c80b3163d15361c284e88a8f15341af8546a0d30f3c23e48e38b9617e2456c8ad11c5419e219887c8bef0afc28a85f6a0cb161c11850638b0208ba11dc59b047541860408d4a9feb16047fa505f837a064282ec65120b71714319505986ee086e10d89048b9b173431950578aa63e9a13ec27d0b3e062411f5055896229f2829c30106454146140891aa09f0a042ca823aa09b0df404e504b8aae185429450498ed2146a823c61f0a511f4e3ea87d30065411631683c108f5410e2c88152a0831e5c80e8732a07f045c0454f9b9f361e5a81ec123171540ee30e85789fef0e047fb50398af221dc1978fa2a06f1af4399838ea06b0d942a7503380aa2592448c891087540c622a83e508a52e3e5c7838a8d531aa40334b1f83e62c7a729cd1103ae394a817c015011d226600a889897df00e45f7477d8a6a1bc43be44a7894e13a2816c38f1dcf1cd44688ee680d30ddc028838f15a601a2815c40d026603ca796c03d1dcf074c04446dd80a63cb477340f1823e3ffa04cc13302d61b7436d86d30d7a027c04c8353001203c2758c5031d6140a626584c50af1409e24283730721036e1b880da8683011c1a0502584da08ca811c13b15a9408601d87350e661cdc38b871f0d5a27c419b501f86ea0e42435c083084e0a64435501d86fa0d1a80dc5071f4622d41b64a2b9faa3f9a04ec0550d7a1c7c515809c9deb064400d8175046e15e20c2c0411dea1c6c377876f098205c40ea8501030a3ed428e822d0522178c1725019881a043407850178ed2146280ac03b06693f1601f8334868f1c7c35e8055068e026c1e08fc48a3f0d9c28f8454a027014c1a4493f820e24fa805d00b1bc5404676e8acea01f045c4e4c43b13921d62806c0bd0741402e1b88dd8a01318542965007882e3e0a801c0c70f090ebe2188585075d3fd613685b89f13047c7c4406d80da0a240724eb18c5e14ca577c49707252bb6025834295cb01441bb89a99352019a542ca851fea186424b8de0950b186430e8a851b792b1625f8a7c950b163c2cb86190b363fd48018a85062a2b1457281dd1b5a006c103820b160d2b960838cd9023e02c48038d9b1a9637841bb813311723ac40b54ac595ca2bbc576820709f22b12803c0b518d52a961809000950b187430785990c323fd48018a848e731ce41c64a8588a236f418a8417083a37bc6cd848f021604d45528a85200b0c040a6824d0645400e30c85990b2e187424190030fc636f46e580b5016633646f08d4b022a3ebc1bb87caa00716647fa86190b2e1874225848320060d0c01a804b1b7a378466c8115010e234439a838d09320dcc6f75003a006120c6de8dcb062a12646f08def06e60e3439a873d11a21b847d7816b19b204c409a8d9b0fe618aa801c4831b9636f4635811519b240140588de12006352a802c11519b2120c0aa84991bc237bc1b9838d0e661af445c80b11a95400e028837713523fba251c4a3031d4006142832290d721ac0814fff8086023a728c1031ca203fa7fec041137d296e1548a5a9ff70df41a34ff986ee0e327fbc13d11713fd630c860f1bed3fce2258a6295f3187c30e84d095bb15fc2dc4a9588ea0c3c3234a9382460252161c971057b01341a142b5857a0b0c15a8af895232a4c56b8a91054e2a5256bca9305560ac456b4ad580a21aa40344a9395262b5415c8adc819b117c76340c9819a03240194ff18fbe0e327f7c03b00cd3fb61bb809c90c71b4435e838110c53fae36a87389fd3234439a838e9fcf12e419b4fe58aa23e9a53ec03f14f93f8e06880329fc3168411f4fdf80a202627eec6a50abd3f6e22e87849fb30ddc04f4fd786ee0e3a7eac7df071d2ac627b8ab09fa70d9c1ae8fd18b6216bc2a24fcf80a201a27e6c0511f510da61b1836904aa3f2e031880c9da712e425d8bd08f6b3b4c3da4fc9959a2c5c27c8b229f8f13fc1ba86c88437014410d48198c7220627e2c13108f93f0e206843a9f83101c1b987049f7f01541a44fbd807e3dda7ddc0431e6d3ee60918092868f01541a34fb786fe140c29b46c58d721b14044800101353ed628081cc9f67014c1a34fb18fbe0cd27d7c03f010d3eb608f80949f5701d403b80cb10092c7e1c48f028a7b0c4c0c644f18a7a13c2080c423020117462e885d306d918c617c8630963300f425d8ece852f173414b4b1585ae0c8a567c58504e20aec1184acb8cd20c342a08950959314e4321423d85ba08f237cc6f9159e2b2c2798ac88df31be427c84f716291be658f84f5163111a61b9838b0df211a2486cefb121a1c0c1aa8737071d3ea61bb838f1cba02727d3c5070a513e962e786449f47105c7d0c38506d93e7e01e81df01113e761ba838e9f3739744ac4ec38c723b0a7ccc0531f2f25947cacf790f2d3e4e08b807d17253e0e24f8f829f23178c2274f8f89fa178c2944f8d8a7e11ec187864281b7) (ReplayFast.packedGroup 6 0x74c6d651c7807e021c46887350d363f5c6f0518b8d36378434d91c5231631aa8e2c69b1a95470e0dd81b504c5212609988492031462e01f918aa3830b34082451f89620e8c28f51bf83a636a28dec1151b4146ee1b8838c9ed7075c7b551af8a5a43f48d78452a373075c62f51b783ae34fa8dac1d71b6d46ce0eb8dbca3630dd46c443838a060e0a4c8c1e3132146be08390549c43074c71051ad89ae2752867c133203138de0e98e36a0cf433c19b4353a0ce0d4a868c1d31c7d1aa60ac81630d51429630f91ab23520d9c1d190a521a146ae30f852aa353187c28f51a782763d224b6c4e312da1c6a89bc4dd226d4696181854aa34707ac0f78f24a343045469f519f822a36da04ec37d070a02728cac1ed23290e0e01f8382a33b0c7c10c519b85460b828ccc225045206328cbc3870286029a8cac1f104c5464e08b8c66a323045c6d4514f844a453a8c7c49d134945c604488d10e6a1ac435e837722e222e40ae8ff8a31b041c081518ba3063f5a315c121142618aa8c4c71f0d61461e3d18632a30b0a4c7da800f01dd460e1bb87350e661cdc46886bd0d5a241445c8155179946063758ee0a28f138c8a3517f8bc60b828bec22705c145ee0f385368dff1bfc16f51798626064a8bbc131020145d62f585168d53014435451738b5e151a8b8c83b11b62f32563c4b1158d45be2d685af0d2945b61bb8f6ea2d7076c41d5169807e0ddc51543838706079c3d6c7ad0111109e21381049f633ec41c7516783e218ec2a3516591a21c5c49f47af87721eba8b1c117114b17ac4524709807e113c22983a3020e1c228b0c41d0242114a8afc7df203d45762119100a2b7377c1bf8d94831f0ba40c7515985fa0b3c3b950e186f243828abc32f02ea00ca8aac41d0209454e2cb84d8a28f0dd48a3515183b624328a7c27b04c545360768734a29700fc5155149891a1f6a83ec40f20f90dfe1bf90e0a28f13fc29a4c3d8a0630f28a2c1e314091da63b4838a92170754485514186e645028a1c9850e4113ee27184fa822717cc089843a93e3014c01d89f0a28341fc813513f8cda25427acc1b31eb11c6619b87190a3944f627f837b0e093f561d383a51dc91cae7ea8ef2882b1054395513b8e6a1fb289cc407130944de0f18546a073180c3079038a26b1cd41c95133807628aa898c135081e11aa1ebc44f07ae1a32897c10b0526436a896c3731455449e89386aa88232ea45d284111b2d12be0ba84aea2570f2c4d2512985220b2276bc3951dae21f2893c7171ff9449601d83711455448e1ca818ea04340843cb4f639e4a01ca07bc25d04ae05cc07b4a059ec62812890c62d0a9d447e1128229032544761f983ed089d446e0019018832f18e40cb482f89c620ba88cc797222f1f7c7fe5115837e06dc13151138196098a888c4e31639443e2538b1c940b14040ea8990805b00b40c646e9870e050c5028104814314047ac86e90a39023e010811f0c560284047510d83ee051c4a3510b8932105c091845087ff03641ff4f3f9e7e0db207bc14d01ee00ca884c08100b20114406503186ba40c210ac1ef01560c0410a51078212045c6cb4a138032284a882c22504520652446c1151119418e02c9062a20712fc6d34f4f80be3d3a5ecc1d317b1390625f8e40a203050c4a38021020932260eb8c88a1ff0d443e850fd86ce14a287dc061125543e60f780aa8a3f14b428f852aa1ef04546dc4709811a1c2419a50f58c3e14b2879c03f1edf3dbc1c750f188ea11e41fe42f182e20bc2770c1711dc1273608b89cca1df14941b3844ea1db0dc4875c05320413b0626d819103763b02874c557070e07cc2838866a1cf427c39c50e583a6369a871c37321c3103c3644f1d880e140c78e50df80a6259211ac1bb0469437678480e31ea30e1c02c80b31ea1436e207813501e50d4e21d835307194366112822705c9435e1158227020543561ba900a904b123441250d3814e04fc4954a058042029a213c4271409434619a90cf8fbe0e4a866c735204d432e24683730f9543262cd891aa18f1f2c04350c581120dd47f450c3803a00c40c64235846a006a860c35f0a5515c62b1857109ad42fe2d980d304c5414e13d9052a17b0dd447f50bb897e426285cc38b0e5e1cca29bc37f0a6d42de8008218a16b165c26b50b389c62b5a858c03f213e1e5a857c73511a23ef2856c3370fbe409a833c5e30a59418e0598f0285e30104178499d821a2672811c58d20cd17de2c185f69d630e048114ad786fe3ac215ac2b515ad41761b88b929633077c58c49b7808226da815c10d20550da61298368962b09ec58a502584da418a7dfc2ef20b917361be8fbe85eb0bd42e645818b02409214bc2f5052d387e20f8e1e91630e24458490b92160cda7f0c04b067909fe13f8fe0847b166c11e50ab86be14a2854c7df1fad429e28181cca14b120c22950a3a13e0e3a850c91b0035427e3ef8336a13b187c845509b8c3e415a84cc3370fbe3e72216c42d0a2d425e2cf84d0a12b045c7d7908391a2420a1f0c3e10a89417e022905e9f8b1cd47eb493f9f8a24fc7d7478f864e1e3a849c0b51e19424602580949fdf014c7f7508f86e2404a846c61f21160534793c4171e4d422e20e812108a942261ba8ff19fe226fa843cb930f8e40fa842c7170ee91d962718764a1070ddc39a8b92a103)))) (q (q (q (ReplayFast.packedGroup 6 0x41ac3758edb1e1201140de919901c2038c4469063125607ac0f785b10ac22d8c5bd87091646246c2718b5d15c22b6c57982a704062b9a446cedb1e120fb41f981bd01660d74499911d1f06187c11e801b0a46223485b46eb9f760a143758cca95373eec835828519f60dd42818327070e33c467b848d09c6407c39a873b0e663d4c3bd871f17b11bae142906b14e6418c0f18fbb0dd529ce7dd828519a60e1c417c28520d601047dd8cdb105e335a538c5571497445c4f64a49891a12fc020915f066d28ee1ba83731a651bae25f86ea93db0e2c39c84971a6920be24690888dd7010419b86eb105d223602c80b303de02941808216905f3b8466d46ff8a5214b428484d68a6f421429b42f18b660ff2142c6ff037a011478482f1050a07bc0f5869b007e41ac417888d213212c488f8bb51e4922366118c251e4920be6198c351e491bfe178828503c61a6c83591c9007e38dc04486b511a21c0c39a8ffd1f3a39322b4c1091b3513be0e98be085e30a140f781eb105e02cc83582f11e1201140de91990ad213bc8b083f307ee40ec7928eab0dfe124c24b8c2e8dff292c53984f714e115a617880b3050a3c240f7882f0e1213be17881bd008a46641428f0903de07ac79280e30ac2246c00d84b114fa04545ca42f185e243944f6888d050a07ac835882f09de0bc40f7808500b202cc52483871e9e029c0a18127220e29f451f84b109ea28ec0e081ff03f615a429682a30dfd29261988a9b0aae0c7c5244a9b8ec200fc412838d0e6a074c4688a55a322021a4f6c88d05e2439430f882f050a07bc83589ed03fe147c53a87350ec20e3a28fc03f11a21c5c0438337066a041c28f49ed8c3e43d487e91af09620f9477e8a7c911b3dac178c82f010a016405982f11e1201140de9199111a0e1c053814321ba0fcc41984171535223617881bd008a46641428f0903de07ac41780b307e63c940718561111a1c248b08a551745223601f891b158e006a178c059016627b41c380a7028622341788acc911b27b402c80b3070e029c0a18085111a049451e49ed850a078c417906b13da1d84879803f1c82378c710808d0d721bbc7708da69c831d84879861f1c82422c1f290a69c830c9c6ef8dd11bc6365428184e320f929564128a5493db0a140f1906b0ec243cc01f919f011a1ae435886b50dde1c7c38183371ffa390428181cb1c62138c4f64acd810a2a6e8838127147929d602c80b3070e029c7a7916120d6020420b87090932423403983d5003a11ec1b6850b0c85292630a90090ae2192434983f10d1d1c2630f805901c20fb488e908d21010bc620b861f09321c22142d06b05e20a1453a81bd1492434254cd0af20b9292634d8a491b5929d614282f101661a6c8358213041e156418f91b2850b0bc402c80b31e060a140de8a9894af045c87b428585e202cc02c8f03070e0d6c052882f20d6084c10785570602191c54c8f09008a4424065828520020fb41f98a87211a24bc1318ba3104a29d45388bb90a62295a54cd0e506de00fc1c78f6b0e6a234438b8fbd010e0cdc19a810709620e8c8d491be85e302cc02c8f03070e0dbc34d914900b202cc1788f03037a0d7c4178213041e40c47b4852a950f129c76042f181660164781836f007e2a1c0d682f0950f01640598f03070e0d741b7906b150e038c039801921e62b32543c0b3105e0164781836f070e440c1af80a5007e084c107855706020c8c7b790310a5646ac16d82951c422a1c54c84f9153540c601f836f1ede12c429183370e3a1aec046810720623882881c69b22912f662998463166929267fe87030e6e3e746fa482f905e29240ff80b314d129268ad882f03de07ac76d80b320d601ec01f833117b229240e9903b14ce13d484c8daea07716c481d4bd997b2440a8b0c5572339456e0598a52a2073c942d885610ad616b426b86f89d572e8c5d08f249c6f3aac71f9181238d20be0598edb20d620bc4a58e3714ce074c6d784e31b4938de059882f035a0164781836f1db600fc178cf6f1b4e440c178482f905e01640598f03070e0d740528edb00f601dc06580191c6e084c107855706022a940a691c5214e43944128a62a14f187c8b04e378166016403b80191e060e1c1ae836f1db600fc8358acd01121f6c35a848d0e063ff46d54acd807e0c9c6d38de31ffa05c4281871b0e2a1c748ad86ef0d76429c0468291231920be02c80b31e060e1c1b78edb0d360cc483584d5159a252c8a48e3714ca20bc5334acd9db60164059869b20d647345668213041e0c7c2ac51cd9e060e1c1b79148a38f3ff471f51499bc245246f74ed9811a3b64770503b8ade3c92305c60b207538de0ed8e36a1a3076c86851c589420fa4090908b059e040a412c49310493cf60848d929c43045c6ee45698ad23cf2591c227053a15a47924acd83b63882079cb23163a13dc566400f81de03cc00783570399381e08481151c0d3f1618a82c8868f0d1c7e291c4a317045c6f44fc58d3600fc8b68de09deb3d7c0814e2183ae38821a3d18b238a0d1c8e3462b91a23f121a3c69b068e04546de43478d3604240838d9b022e37a40e98dad1bc2107434d8bb1176a00fc1bb862b09620cdc87390990e2a37bc6fa838509320d1c6eb462b837a011420e862b20be08d4509817302060a641838ef5217e472e1d883a0a393) (ReplayFast.packedGroup 6 0x29c4028ce3026201ec80c8a751a1925b617082df0c3e049a3bed0b90a690a1605780590166342c6928047050a3c0c052835d06be0d3c19f833d1f56130c1dd8307061e2a1c30485e0850b02bc1428d0a8e9f1d3c6d2874f015e1df43cb87350e66234438f89651b46000448a8a548efb1d3c0578e2709c61df405782851c4d1d3e0e9813f8e9e334409f80590166011c83584e3069e01dc4a58ae88e9f25b43a7896d06ea02cc09f8059007a26441428f03070e02244688735122a1ce45c98e8a93231b944b6ccd31ba204fc27182850efb02cc02c80a5008e41ac1a78915067e3eac71084a70282049c51f4285816601640f581ef0373011c1a781b8827f02bc09f828519de431471342858eca0dd4057877d1a12138c1428933815e02cc02c8f03070e343c68484e306520dd439c87350e761ccc3bd871f166a140c7a984630a651df63b280af0dca370a3b2c0af1b890a160f185030efa3b820c1c059016613fc142818303aa1d941ba81db19e20ca4271892f203e1cd439d87330ef61c7c29a8533166a078c781913d070e118c67b492f8926245467a476583b633ca0c1c1831b4e332c3a7cda50dcb0dd47b781c180023e5a0dccf2500e9060e14284ff00b202cc3b281ad038206e425d85190ece1dac3b88eff0e3e1b943a786bb13220294209818309f633420c1c03d011a060c79e800b12c91d96023805901660d3c03b472f83aa1cba142c28503aa02bc397c1db19dd0a160578dc50eca0e1c83181e31b4612ec6fc87671dfe1cbc8a382848ecb0dd409f87651bf212ec7b78cee8ecb1dbc39d87391b9114de46b817f11d10dfe0eb81d31c310a167708e24827f333c07bc03d1b4502be07b8765015e41ac1428cda81ef41ac29b8daf015f14dc07b80af0eca369a057c0f7008614dc1938059016604fc27f876517122e341bf80af1b550dfe39c87350e663f041bf476581663c3209fc0f70a6e04fc0598f0d1b5902be1c38f4f015e1d921f6c1d923090dfe1bf8da901e2363207bc28519a614dc14280f703d607bc5aa8b53125e332a07bc9ed12da13fc29b8285064e016405980811e0602941ad8387101a2d5466b8ccb0e723b6c78487331e3a0dfc66a8cc902820fcc1f68f2501ee24ca4b6c37509fe14dc1428035008a28140f18cf112da3f9a502c28500b202cc7818387225a33da4f6c13f050a3362485cbb51762098a44ac4c11de61c6c3b7885f8a02075428c4765912a3d4229bc5370e03010c05980908a6f0a1483585371a4e41ac1428537027e34dc77987030e6e1ce46998387228a418a29bc13f050a14dc1c3906303c629cc5028d248a6f04fc14287010a6e3492380c13f050a14dc5248d308a6f010426084ff121509fe19783650a5242d4293413f84fe3eec142813f0a6e06f40e08b5916ae3d4229bcfbb050a2d54142827f1f76217c09f90dd199504fe13f870120c607bc02c80b3014e3eec142813f037a07045ac8b5721a614da09fc27f1f760a1442f813f04fe1c0483181ef03d63eec142906b19f62dec497413f80b202cc38080a71f76418c0f7827f0a6e04fc142885f026207ac0f1876513da33cc5b3892e93db41ac51d89ed0e761ccc3bd872d14e23c947848a4a94e32dcc7db8b7e8ecb3eec42f906303d602cc2ab82191e1e16c42d68b670eca03ca42fcb57105f01148cc476596c62d645b984e31e1212341f98b288a6f0a140a680cb1e12332a13fc0b30e02418c0f78fbb050a41ac02085371e9e09fc0e0882f097e217c0d6876490bf2dec5bc8804905f2d8c5b08f508dd70744680427f9f760a146698fbb050a41ac66d870120c629c4101828503c63eec417805901661c04053853702863d3c0bc906303de07ac3758fbb050a020424c84171066217c53a861f211a01ec13f917d1e49217e24c841710661c24092885e905f0dd47fe871b0e061dec39b838b1e6a20ba538c701016614dc7a786eb1f760a1402c906b043229cc5bd8b7914e20c744954a73808242ea417c4931a2d14de417870120c6078c7dd828520d629cc29b8d2694e72a6c417870120c607fc0fd81c102f207bc3758fbb050a0cc402c80b316ce2d945398a86953720bc7dd828520d6349c3809063153620bc0f182850a6f3eec6918d291ffa140c29b4a9b905e02cc3759161150f07446db4a73a1a6402430a827d0ae2466a538c1d11a0d1c260e88b5a8e033eec1428709037a29cc380492f9e4a3c22384c709125e07bc0f582851f76332c784804523322b6a384c2851f76334c1428fbb070e0dbc37580b320d61c247fe81d10e06341c39b916113d91c261428fbb070e0dbc5388285070e3eec855870914922b1a384c3870c261c22497c2851f762a1c4978cd2950f0a147dd906b19b524be1428fbb06de0e1c83580590166029409882130aae27b4399872d0e761dec1078a9b0602292c78480452332032c543892f15b72d547924a4b99e233dc67e84e3091a18bc5254a9b86de1c246938d151a4634a47fe84e30c5e123c38d87150ef61cb4525c53306ae11aa384c36f14951c0654d8cf28dd73eec142832720d61c243758edb1e1201140de919907e62b6c1c390dd20c62d8c5b38b7b1066078c271850306e210143804adb864e336c6698cd50926335c78e8733203d2b1e0208ac6959b41d43998738958f34ac24990888e133eec14280590166)) (q (ReplayFast.packedGroup 6 0x94c12a804b00fe0cac7e547cb837a20ba3aec75d12661f6c5cd899116a60dc40598059044e3e145d58bb7174e07cc1db8499082e3c9c2289101020e04943e58617092e2eea3edc9330eba01645cb8b9b127e2d1c598869b15322d243ed8b44927f2d4c54c8bab174e105c214837101b6234438b90ed127e120c1c647db80b2270c5a185530a0e43a41b89047169a2cf424b81d70fb526de2aa831f0c721274349499986e241740868d04926702c44cc892f963e0054048475d84a2095422b892f029a26dc499825104aa115c0a68059170e27b459889c30212103c09a848d06e601640f9838916860ca45028a3b0a9618b4235875d11a21b4c382808b0392436a51dc32909fa141c8708b490d622072502c553072245345a449ed881e04d4246837308ae15d412889ed16d62d8419480b316f207cc1c48a050c8a28ec2a9839320fe2dd251dc3290a96151c28384dd16ea450c8474a05844e127c5608abd038a2ae24f6c109219624124e1c059169602cc5a1493384aa094422b814d126626de4588999976e02cc5cd493380b224cc39a8738926723444998b52925f01644978ba7204e1cd439988d112662d4c0588091002a012c58f8b97064e3c745db499180b22cca4a5c1f30712141c2a9854892673dec599492f80b22014083811f091a0dcc3e5cb3316a61f2c482492b823e2012374c4230dd1238e2118104911b161c4714805883a435a3bec1230c3e4362006c00d1f8d1dde2588999089d01ee08c807a89b702cc02c8c630166136c3bb8cd106ea3e143be84ff1ba62e745cd8037082e0edc24c8f270ef2178c08387fd120a077c35c8da50ede1c023bec0371baa1ace35987388eef02cc6e844db80b2136c63080590d3630e226dc4db0eee333c01b856c8eef136c1ba913289b701646328cd31dd237121ffc94b094e136c0c8418387820ffa059c7770166060c05880591f322014539877c901b3f04866480580b231723becf0b18c102ce0c180b10eee369c78580b28eef060c3bac0b11e1906e64e190de830706e40c18cd28ecb02f48e54183837201640c18c648dbb050c05641838372060c34d8de121be1c8446886dd1f5e147c30f919e8dbb38847d74183806e06e40c186dd174637145d0882913ea1b9486f8de10962131c39084ff11de23443dd8517010e178c08383b708a91b9602689268dbb06e46ee90df23123dea1afc35f09320f2c7c641b980b21d9436e837b00b200fc7cc81b90eea1b9484c88ff237212c408390a48eeb0dec8c988fe850b155c142456b8aae15aa36ec0590dba1d967cc8c388e9f02f470f4701905201341a184b1098e145c4778f908dbb060c02c8f9918c21b740dcc1b918d51b7602684cd13c244141d183b723261e5c59b8c670e6a274424987550a5610f62f1843c882b160c20a456d83b643122b5c49f0c2643bc7c385248307060c6d380591f32317229ac1db1b590a16309852c8307038c0c141eb8bc6422a0c1c059187202940c141779e4e387c30540b382ee02cc0c1c05918c905de02c80e3191904fe206810d1149038e01c81b30db903862f68fc48167014c4db40af81121ad43568bee80f717cc21e40758b36090202cc0751db60d3c0c180751db60d3c02c80af1731016603a8edb069e01d40598f0d00ea01140de8059233201ec78491a3126501ee0bb805900ea02bc0598f0d1a15016603a8edb069e01640578dc280b301d476d834f00ea06f40229199065207ac02c8075015e43746e4405980f601d439c87331e1202bc02c80b31b963c7407180e1027e371a0f5c07b0373076c372417780ea0d3c76d413f911a24aa03dc0751db60d3c3b2407580ea01ec83580af180e3eec5bd8c2718320dc45f28f2d11a21cd45c98915185901ee03d8fbb008e02cc02c832b00ea15b42b5825f04c202040f5813f03722dcc8cb8177017e00ca0dccb630a060ca439c8735122a3f045b7413f83d602cc02c8075050a2f5c01e813f182a0e1c8cb906303722f1a09fc03d027d0a1603d80b300ea16c4271834f14cd07ae5d1807480f701d4057807b1f762d7a03dc075015e2f4c02c80b3007a01ec5ff8387232e418c5e181b983c604240e98ed880f701d40578bf517a616bc2b585610b6202cc26b84e314ee29ec53c84bb0c5e372c2ab8c0880eb02bc02c906b010201d403d8141180901ee0dc81eb00ea41ac03d8cda83df07540f741b980ea41ac6d781eb00ea0164059906b050a37c47a8824b049206e2142c03d00ea41ac09f8de283df140425d9017071507ae03a8183815e41ac6e6413f9dce1ce203ac0750102016409f81418656011c406413f815e2e5a052c1d30dc901ee0598f0a80eb1c040c1874f00f633cc67884e300ea02bc6778cf109c624bc1ba81e30a061df203dc74f027e060c0578059016601ec0f580a51a12346c023834f00ee3eac19f86eb02820c1c180827d12d907ae05980af0e9e01ec02c81eb03de06e4684407b8e9e04fc0c1828509c601ec03ac0b300b23c0c1c3835f06ba0294057906b00ea24cc023834f00ee3eac19f833d12960c1c18784c307762c7429185e080eb34446988047069e123403b8075067a252c1f48b0e80f7060c09f874f050a138c1bd80af00b202cc0f181eb03de3c940dc8d110a06074429a8cff0eea1ddc3bd86d30e461cec4b280090e72343c1c38f4f232e) (ReplayFast.packedGroup 6 0x2a7601c8f5890af14040b8851d10ae07323acc32b1e963b5236cc6d90eb1027e1bb809e95373d2472e91ba9523141c1c28a22943f287c39a4a8780aa29c2541cf791fad26a602989a8950321dc3ae4a7b80ce45943554a7986ee23fa1dcc3b91e4d17fe8938fce8bf717ec2ad85fe94ef0c040a84a758cce1902538ce571cba1ce2533c1171b712236159888c84ff0cac13f4a5586524382525c3291ea51efe14387be8f6f16343db476588321d9207bc03f01ed29262ab9008811f005404740db9532036a393c5030e4e437a2ebc5d706d9291e35e87da948b108c0a186f09487079c7f64a0b80aa18e41c2854b0a8a078c26e8a0a90330e1440c4a3f91a244d2204c4091dc928ee88b838e940b234489d49f186ee44ca4ddc03b0d5a1c0c4dd8fce93db00e476f8fce93530dc44d449cd8dfa3fea186c541061a190a4b4c59712d213624c8cd0900aa32e24bec9751b9612ec6774975897212fc67c496d939a045c795875900021aec7bb4933823e424221cc485080e10e2495c4b115d9134e20b83b71e0d12a60238955067a167425484d2820304bc080490b9da2073a471c0831e01228608e876287af126c20b89a50c720f2c81c83d69113050c23f486f883e10841b383850c7215447f285270a8a18347a6484d91121d72424c6151fc920be01d89f1066d20160888904895b04745c541a5834a12b427647db82663d223e5c08b0d721adc3b7875712ea14723dfc687029d1ede1358232856b2a4415a87b7153a0aa454f47b7856e0abc550477d80a60dc4810475d86563e8a238cf030616029a236c47108da0db23a3c6131fc91cc608880868e130dc47c246f1870a2132068c39f01a202fa36cc6d90de2228236ac00917ed1b1e01e916c81d33e54847400786ee03b435f850103b6244404580050002001c04d80e901d625f47da40ed91a2244400380ec8d8700f40ef8b1906aa3dba2bbced11dc113be0d98fce86b30ddc43642e5870a219a12ac5071f4507e63568ef08283140458c4043807e3dc2004c75d0012010c5c040e783b6026601b8f6e8087010c04c81330212416412a809900860424099837701161ac435e86d11e922124073834717e6245460740e7813204cc02181090d621af47a4905916850266021809900aa0b940a081f901ce2ce20a0c2e501320154021837702821ac435e8359013505060a0808b020e20121acc04301320d1c17280551266039c0a088d1122a1cd48368bca81cf0ddc402810701161ac446886bd0e6a026c72b813101ce2e4c41742e5808608a412ac1db16921f2c277422986ee03be01b91830c560e3435489048133010c04c80ef179e2ce40c2c1db03f103be04c8043100a041c0c286b10d7a03bc0ed8b4303f300dc8b840ef9692014482c8e57026203ba0c2c107120a2cca04cc04301321ac40a08805020e021c01e87cb17a905065e78f9f0f962efa073c2270456455204cc6bd06ee089c11580e70136395c098809881df089c1158bcf11c630c2073c043009e2f1460b808302821a6c5f9404396a63eec0214099978a238c609404381320ddc02180e700a22cca073c6bd044e08ac04d8e5702622642021c043170d02660778b530efa010e1bb809900862dac04fc9c306ee24aa021c25104aa039c0a4807f02660ddc114822b013e02d402187b90066013c04d86bd01df1ccc8368ba6813f2e9c7768b328133094412a80e70292094c1238b5312160264091903d21222e5c0c28b88813302641498b90813304cc1138b9103b22ada008c9850d7d00263ae825104aa089c11287470fb6039c0a48009169e0ddc09980ef0022027c30f82e505c2041c188831f16fa125c04c816b03c61b6c3df86bd0aed027e073822716b60a4c0858125150500463e58b5702660ddc0738b6b092604340088127150100462068133044e1c24008902b10de1b543618359038e027a008c40d021a04cc11382250392071400880990ea60c448bf843a81df00245a7813306ee094412a825301ce052411380b716621edc52388b905261b1c5ad8a430392071452281f90a0e154c8238b6b081a1cc2004cb8104a20954073814913da1f2c09983770212039c1138225140a1ac435e86d1013e026c00480ef038a290c540812512da083455d4a05810e00f45c449ed821204cc82c825104aa039c0a48227044a02dc5238293167a25b45218311063e07145a684970131270e35e86d110911f6e3a3875d0fb524ae3998b928aef15dc2b3809f1172026c0f38b31009e2de43e58141235920161288255044e08ac07e8f5f21ad0e0e0eb83828fb71f6c113822b16a62e045c38805083a041c0908105172204c40eb808b0d621af47a48b9a8fb71f6c5c08b53174e0ddc83681170e6a1ccc46886bd010e000401a803d013624cc5c48229044a13340ca47db97022d4c84a8ba68e8f1d747dd87db1666270c3a38ba70efb24ac5c34747938627b4128825501ce05244e1803b0452089c1128b81174e0ddc0998f290efa2b5435f8b91035a1c5c149818d066e2adc3a38abe93db094412a822700922e045d38b890efa2e440e8892b02922e1c099893e9387270c5c38eed1701270e113822b17022bdc098813b132304142118baa927f0a4c55b47db8fb62e5a499c227045604c4099813b1782238c5fe47db9f761f6a417c22704562f2c4718c288fb7))) (q (q (ReplayFast.packedGroup 6 0x2dd41fd42498a42062c26285970a4612940798667052a09244a844a58b5e007400b856f0a9a17641b643c98b9e129453a86410c920f2407944a58092007400b84a50c2a184c33380f30a860db4212812d825a22b455344a58b9e0fec12b824909da0a5407943fb9f4a007400b85af0c8617647d0439d8b66174c1ce43e3979e0cfa1e4c2570c7613aa1d7c5cf0b1e199c311424388ba1e8c790905b04863f6a1d6c5d50c510c062c884d08577076c6f0428d922e196c489426994ce2ff4681426588460e1c4444263872a2de43a083ac834315f432c85b8833319f45c240cb81961efc59240cd81f20a8a065c59515fa164c585858f164e16ec2de80cb019a2c140cc82a505662bfc17e8322819b165457e80cb14fe09ac2c98b0b043a164458d858f164e056c15d8acf0dea1bec3528f210e8609941ee8b13086219742fc40cb8b262c2c0658ac30b1e2c9c1fa8b1308620f8c586857b18660332065c5bb0b2a2bf42c98b0b0af606840658b05154a0a9411882691859032e2c98b0b0342032c2c78b270b2a2bf42c88b1b04ce2e040bf8ad100da29ba0d0c0cb07c62c341ca858f164e0fd458984310b7a164458d859515fa15ec2b385ad0df61a943a187a120460ea4554828d075e2bd413181a1164213d4568428d8b76165457e858f164e0c041838b0515fe0a3444643af8b76164458d859515fa163c59383af160a0aec14684b90bf50ebe55282cd185e2baa0cccc3115ea165457e821d0b222c6c593858514fe09ac11886f50df61a9479087430f42066413283dd162610c41d7855b097217f2132ca7f0b0a0e8c4d78b0d07f616ac1ca80c50f0a0f2443e8483094a0de42038a2708d506662ca8afd04d608742b28c0f02ba2c8458983dd161a16ac132819909d930ce06180c714fe0f8c5864c31970a15942c88c3103f62b42618cb1b09ea2c942788b20851b0a341fa82951626197459342d581f20c1c16a4c2f838a2bfa616cad1040e29ba615c41708a530a61a7881498473fa404548f391e602b260cc26b20c9305e5ad8dc6981f16a46074c138ac62e12607c19f04c9098e2d881a904c5302e2a281a90a9530261a78cb897fb04646664bf7834a13b4197803297db184c2ab856b0a5243f42658a3707623e0a185c50707123f4442d88ef157506860d0830a8837106c2e8845497c314043fc43b5876a23bc79f4bd991de0ed443b8a2297ab09341248150979f3d2c5484bcb83aa23a25e3c61b0a512f160e090989787338478d4bc186a2237a5dfc61b151d01e61fa807897771804306885a976f138c4bd4bb189f2260a30dc6090c36216a5d5c3570a2d20be1bb871f105d157e08e9090894b160c2e384a50abd2e9e1bb809b1cba41b25cec7550e0a3e3c21d4b9b884603fa4ddc34f09530cac2548988923f0e2443b891e8aef079c7f689bb0aed2e567a48e5d0f2d2e4638a8703203a1cdc24191ba873b0e748144b8d8a3e1cd255fc49b157d26ee02889bb0d823fb2238c471029911161c48444971302d478548818a0207644404b8780a21ccc5a2c6bd148511162248445089a221a057c03d015d10fe1de843e895712ac276439389220e4a433c5f3139108561c2855110cd017e781805f042608548e142ed843a0bb476e8b80818315fc5a280c10b712e16143814e86170c2c8894b818b0e0aec117455d872a0eb22adc55b0aba0eaa5bfc2d720a52df62ca905085031654140823e81ab03547f14b79818a037a16ac2d51ea917e62c282310df61a943a187a1075615742fc492b874624aa5bbc52f0c9618bc3208b2493fb06cc75847ad83ce00f40e987ac92f301440e989fd1de11c9e0588f0a86f70ca41bd8726915325e476888a896eb00245d04b6f8012302a5b5c4f30fc11d6623c830f01a619142b983d284cb0bdc0618264899313243ac4b65865a0cac22983be8dff1bfc26a4b61860619125afc1171bd52d765578cce96af441c5ab8cd48bb3176477541b7808a06da5adc10d1b212d4e5a98e7896af04346644b53897638a21cdc1d51b9506de0db8b4a817f034405f839b07f12d3e12f90fa955f045c6e34a8f86ca14aa17dc46105f6416a545c83f108200ca544ca89151e2aba544caad151213cc5454aad89ee13e45564b4d86b640d237cc4ed0df12c5e20e844e8f071e0c58b4b31966236f20d3c2ff034e453a5a5c17303212d261b184509663381c5984b478e2636da5a2c46720052d0e2d685af0d192ad655a88c51b792ad62f785ed1cf12ac619584d0951b2ad45588a8c81fb0c0407e4b3d86562ce629184d081fb03f40a447838f062c72594cb2914492cce097915502492cc60858cea9567076467f4a8f956613d454740fd9dea03f2594c4f9118d10d621b843513712c8e5bb84db16f51f2e0f085f30f952c6658c8b6f02322d7258cc117022a2fb2579cb7318562e14610909517fd2ba63cb8f791ff52a0e01b918292cb0154541896495cf01545074ae1940a3ef256dc37d1ff6282c1e0836713492b568768738958f141c08f841d0aa61fcc670852895830ddc38a87030d7a1c7c39b8f491ff6117c1c64abf882e184c80384530746041c3c74abd864e3c7255dc08107123bba55cc4931eea2e4a55bc37702660e3c72e8f48819f1f9c187814b02a222d406781028daf0a4c89781710dae3ed2550ce19052637ea54fc5631e31) (ReplayFast.packedGroup 6 0x3f4207ec32b17ea16bc2d682610b620d8c1ad802f09c62864510864d0caa18bc50e897b17fe0b3c16d8837016603f218cc54d06ca0cbc195801d004a0d6c3fb8b750aa6186c274852b0632135c2c88889041607fc10480911e0623fc363c32b111a245c2718e251cc21b1c6b44917865639cc6b88e2f0d8f074c36348ff91fe2872446c32b1a12344c4468cb891130d943fb8b750c3614ac195832f09ae16442a984e911120d447dd8059122e25440e98e271c4a38bc4b28d5692a323d447684f71135245e1958c091a12344c446c991141d0c661b287f716ea186c295855300620074436853d065e13a418c888c922722ac32d88ca91ff286432d897a86330cbc2748319143a28c427b88ce86330cbc274854d11fe269c18c89830cba19444fd8a35152a0fcc447815b103523fe2a6865b063225ec27b88aa86332dd401880250406083418c81ab11b73c944b0488d86560d44444c8af10e3269c27b899e90db153419581bd20860824428c351105f259c4d3865b13551fde19586d50a851efe5168a250caa25fa3d8c1d119dd1e8624a84971cd91e0e5148a250cb625fa3a0c9f71452196451246af8b9e28b432a8a248aeb24a432b89408a9b15d42a68741134515363a0854d0d5e376c19787830aa613a44cf84e31d5e1df465947839d5a1df465846af8d5e1d0446f46af83b61aba3a0c32b0a9a0d422ecc13b1c0915362ec854d1a3e0cac73580591afe1d0474c91691d111d062ec854d1a3e0cac735835b18360cbc1b28c1d00561d044668e9100b235fc84a8e888e83176468f832b1cd600fc1b2852b20ae12c474d90991d1115362ec854d19b90fb635f86d30dda0fb238ec293001d15361958dcf0a9a370408a8de50def0dc447f454d8bb233741958dcf1bca2a6401f837100120d8c197832d1f6223fc1d181071bda2ef42a646af8bb23372341c4f70fc117ee2fd888302ce21d2324c8db03e9190635388aa8c77166c0c945d98bb23792163c363005e20f41638bc3130d17661958dcf003a02440588d4f1f760ddc31d8c9f0076176438a871d0e061af4357873711722f340ae838c8c773eec31d85d9007631ba31dc05514e20d8c1ad87150e3a1c0c5c886bd0d5e1cdc6578f49237605747f745d98bb23eec00e809106ca0cbc195833709622754293820b09d20d44457862989ea267a2ecc32b1b9e18a478680b50bb218ec3208d4f20da1cd439987370e2e1ab46ed882f18dd18ee31d86291e1a02d45c585d9023e19246c58d7f224a3162324c649193e2adc63e4649865e0cac018801d0c9212c40ca819116fa082c35383510f05192601d83370e2a367c5238dda8c833acc7489125195518ee31485d9207a12b46f68d9f013e353a314c6291bee07546d846298ade02d41958bc08bff0f6c24045fd8bfa2374157891c8bfb0aa415388d68bf705740ad89728bf321c44a7815d0fed176600e85d3816202422bac32b1b9d15be00e80908acb4134399454d8c1611522a1c365178d148619590fe894b165c268448789c62142050c1d5014111ce0d985fe8807031413c84030b71109e0f38fd887931c0c39b91ba873b06a4728422b805e33820dcd0430a7906a611580bd2051062e4128ddd1bca121c6ef412d8dee371a00bc3c9073a062c02485230a42005c1238253052a03ce1b580f2802f005c3048523031606e40d4848b003240a425280f307ce387a00bc5230092062c1ce81b903521484245801d002e006426285970c4a15d42e885d508e6109c09645218c2a04bc553826984d20dbe08a811919a90926605836b0a8906a60dc839d0942148c0c581b90d0619ec079821103520daa0dcc1b900121534124836f099a148c2908dc9090a2c42245c5b1091514860048249006a12c419b87030e6e409c3cb8dd4849309242908523094a150a2a6c1b9006a1334258854d0aca373419b87030e6e1e5c6ec45659f3242646e1454d8372011401a84cd096231b484c8c6086df06e41ce8035099a148c1b784b1094e153474790991cc5153658e84e31bd50dbe0dc8009073a09240228035098a1334290852309620dbc26e84a509da302c1c48dc7066e1c5438f854d211e374a1b7c54506de428c6e3454d98a6326c5608ca483730e741248045006a13342908523096215340dc85650a8a151c1b7838903c636047368ca1066e1ec443645658a9a0e740228035099a12c426e8c1f1cda328425283371d3a1c5438f8e8106f2404a0dcc54d073a011401a84cd096239b46508ea103723a022a6c4cd0a9a37122adcd4321be35322a6c045009200d42588c6519a60cdc38e86bb1ef5150e1c28544837306e419b44a58b62007400b84c50a4215341b685d1083e40a2220d02907f71ebc70f439d873a0f2402280490a460fe605b8a68873b0f2400e80170a420fec1b6844116ea110c2628597073a23bc2d683f887f7148c1e48607031613141c484a716ea0fec3d7848b8b5a03ca1fdc389094e133429183c9070e0d7430386130316012400c80f30b5a40a41d083dd08a22c4408383fb0916347c8888d388917122c68c91111a65122e5bb848b1a4d0fee0229055094a0fec64b8e6b0f3639d2252ce6f19221e6c73243fb96ee122c739424984920f2602284cd06a109265ba82490b9e16bc0c584c50a42165c29183c9205109262e784c50a42165c124863f0c72)) (q (ReplayFast.packedGroup 6 0x162e195858a8f4308bc11680fd0c4e00c416e81af0a9a0cac00e818d12d22c1457e811d0f4200c400e818d0656228c45f8181104e38b23d0c01d01220cac29b858b9c5237ec05a80b11902389c7768d56845f06bc11745138a9a0b34289853d865606f4428451381fa0cbc1958031003a064484b818c845f1534518865514720b3455389ff094211d4449815b105e0fcc40f417d865e0cac0bd817d127a28442cf84d883730cbc195822e835f00c400e81af03720a5e1898194835f03f4197832b050206bc117c59109b106be0d78a1111f208b407e854d065624f415b81811c5a209c70c41af845a03f42a6832b00620074313858f0c42175416e87a10f56065429e81af141224b44748943118622fa0d7c2dd006200742c787ab032a0cac0d78929126a235c1fa8dcb12862bf428987f51146047429b8dfb1c4a38a4713815b133106be16e8031003a163c3d58195054a0cac133858b114e209c47888d91286226c29b8e29045e140437a851b035e1db414b87571f85209e195801d15fa060408e80911c4a37ec714840d114a1d4c05886bd0fb6355a3d5c32f156114f62c780fd0c42173c116862705ba250447e80310b6a1534195801d0cc228b43d58dcb12861d5429e88d30e5e05ec08e8dfb1f8638a23d0c54d06561e82116c82710b208b41898834845b209c42c8aa5059a03f41168b1310ba189c2c78b1d8c42175416f4b13954a03f42a6832b1597372c420c5eb1b8d209e166883d0a9a196c32f865510ba212c4308ec5104e056c3f583f310812a96166883d0a9a0d8c197832b065a00941ad802f16262a9442c865f0caa212c43088550b5e2b2c76285cf16ea02b407f88270c16216c460859b107220d41538e010266358258dcb750c160eba552c2cd107a2c4c2c785ad065e0cac19686d50c16216c5be85d5106a2a9441c4b138a9a0d8c229885d08aa196c1f38858961b2894516864d14512c2e3298a2495870d8c2c98b64913f2e5c305463b806200742cb863a85b30b6477b456f85fe469216bc01d01290b3607e832b113e372c56182cd05ae15bc018801d04122b440c8872f160b23d444d84f911d12bfe23a87e68b830cac2e04ac3970a164418982cd0ade03f41958031003a06545618afd8e5e372a561c2cd0f810b5e19582cd003a024407e82d70f81289e1978a2695671a0c3ec489f8fba0b3610682cd01fa0cac47882d7016a0d444d142d79ca6076c55942cd81fa2b0c16d82cd05ae227a453c32b1b95227e195820d040e080456890c315ea38b429b889b114e071444f4af591e2282428a8a28958703f41b1832b003a0254561820d063a081c5688aeb170a0a542c9845516b92bae5948a0895a30cbc1958031003a1354268823703190a0e197824b050613b43fb4ac3841a2152096c12d199d13c619784f08a6f14dc0bd817d12592b065548a390cae27fa554c65d0ca2280a553c65d0cbe28c2523ca471462197c4ff4aa5854e36ca53fca350ca228c253ac54d148e196c3288a951469299e32c8972948f196c32e89fa9467267c35388ae944f14ec2744641865e19044bd45bd8b7a2892507c4f5118d26be2d785cf10b526464c184f312ed24061338b8084c724b44de880f13ae09ac13148c382f6368a446c4f7134d1b1e218884a86330cac0388350851b269c4d5864d136109461958bf509c6301a123c28d120103f600e802506b60c6412382510a46230c07e820b03fe21b40488f030d8d03f6461824704a2148c197831909d203f42a68837111a244c4a8896109ee2642489c913119d264651882bf13051a0e34187bc911b0cbc274801d004a0d6c106820301223c0c4a8896103ae22324b0c32b1c9e138c72a48c3848e0944291832f063213a4461854d2086082447f48c3943a1534195801d004a20dc50c88ff0cb208344cf89f306a20fcc0394837865e0cac018801d0a7a0b3e2c884d684a3007407e832f063213a41238251059e0244195802506b623b441b81ff1e06267c4468351037a0dfa41bc8ed140e0cac018801d118606440be837f19dd0b3e503832b0062007410588c3032223b40be837f133e33bc7dd835084a30d942958247059e0c6407e883704a1245e1a888cd87ee01ca41bc32b0062007482f819106a2111c3d8c99b09e6269a167c32b003a3eec04883510416266c27a88ae84a30cac12888e906fe1ec467f4251865613cc27a86c700b20d444d38943115d091e07e8319048e0d94167852504a2282427984f5144a111c463425186320cbc2748a16848f0cbc274854d0656091c1288be717e630141918315176d0b3e1b283190a5209fc46680fd065a40a41678836919b0cbc274832b17ea301c2718a16906f09fc41b81b9806200740dc4889a086063241bc54d063223c41b285290baa0cbc2748a25142e28b44ab865512fe071448781fb0b791fde5128a170b7b13dc463431986320d6c1b285531fa20c4c2b387f7051616f4197832b065a430c26b8a328fef0d9414a814f0b2214922b3c2470ace053a18cc35b0aa60c6426e80fd06ca151443485491fa20cac512895709e613dc50488c703f6415c478897f059e0aa45f3431981fa0cac36a835b06ca154c7e8854d065e285c35384ed1652092c12b8c0b14120b3c1918782859f0d94197802b06b623342e7880881fb15341b2832b06b60c6407e8c070aa6) (ReplayFast.packedGroup 6 0xac42ba817d0ca20e5c0d7854d05ce0ac416683f50a2915d60be8107035e0ac422482cd01fa15341958acb130d1456560898b130e193c4b943af8bd225fa158c2b1035e16b4197832d0aea06bc2c7817d020e03f41b1832b005e188c2ea81031b66042c6c842b1835e163c158817d020e0b3407e8b1d0c4d0b9e0d78313059a0ebc1738987035e05f408380fd0a9a0cbc195832d08922ad417188e70b2625ac21b8dc6875f06bc2c7839b8ace26ba173c1af02fa041c07e836306560e6c1f7845505ce05f408381af07360fbc1b184550656272c6e3843313fe144c1d7439b873605f408381af089203f419582e785ce372a224c36308a60f9c22a42e782fa0b041588107059a0cac17388c4873705f41cbc161103d0ac618981ae845f28a432e89f6835f00bc0be810706c606bc08185c102fa041c16b41af8a9a11240d7839b05c106be2a682cd089203f4195898312fe262c32689870baa08bc48e82b10f3e0e5c4bb81af11b9129625288bc88930b342a6832f065a239c28a8449148e260c5338986889305f40838363065600742cc8451089114560be81071d7e144e1b1802f02062bfc07f42e194fe196c32a8a38858f16bc2e78b7510b50ac6166817d020e0cac1708db305620b1c4a244b586562e5a1cdc17d020e0cac00e839b089302545ae43af8656305a1cdc54d06560b8418a8db285c30cbc195832d1732227a117c59b0baa0b4c31141af8302368a0bec0fd06560b840be832f09a2165c224417d835e0e6c0be422d865e0cac84b41af81fa0b8411681af045e0ebc224c51302f90c06197832b06010b860be8313046f00c400e8889032905f611b8281046e08bc0d7822d059a03f42a6832b003a0b8432d8655075e1e0c51c88f915fa2a4c048811f10d2082c4af88cf02fa2a821d7c54d08960b7422442e1846e08bc0d7822d01fa15341d782e1089611262cd87f109490ebe195812315fa23d2170c54d01fa0cac6e58a310bda38640ea88f4846f03f41958237075e12d46e582e11462145447a42e1875e08dc25884b5045a06bc2a6822f148e11242d182cd065e0cb432d8655127a28e4473895f054e0b841958e19030223e22f2c9f70cbe289225ac54d045e0ebc11681af089612942d78237065e0cb45ba860b096a197c49c85e5030223d22f2c32b062a386225ac9fb096a13e445d44b5865e1a9c27989f2894b1294501865513f5129632f865714690ebe11781af045a03f42a684a50896163c25a85e5075e054c45d865711a517a6516865713ed17962d681af065e0cb42bac5670c1512d6252822d035e112c11b84b1045e03f42a6832b096a14dc5e844b58b1e16b4197832b065a182c42d83af0baa15d40bf8e19054e253c32b8962894b12944d581af06c60fac1f8844e894b08dc11781af045a15341b184b5094a1794554844f09ea289c1f5899e8bcb03f41958dcb046e145423444a58b061974214893513ee0f740bf844913be24044e28395094a1bea25ac2370b0608bc2a6865d035e10a411680fd0656372c28a85e50bd2228c45d821d08920f7445988b70b560e541d4873f0e8a1dfc35284b5120117a61b181530b26113c234c3f111bd08de11781af045a03f42a6823708d206e4508865d13de14f61f8899a88d30cac26a8a110cb6283211bc32f0656112c11b915313de197c5064237865e0cb42d681b913de195c58d8a14845f03f4195823709aa0b341978977045e11a44c3853d11561a9c4a1899112f514f6166897708d2261c07e832b1b962dd411b81af045a0cbc196853d0bd2182c29b8bd28a7b0b345d8832b046e0b342348987045a06bc22589730a7a24740bf8e1901fa163c31185d50bfa251229ec2cd01fa15342cd904f0c46260c2e78653131511a607e832b1b960b3429e4237845a00c411b801d08d20b344bb80fd0656372c0ca85e985ba261c29ec51511b90e5e4bb832f006200740c986a7072d11a6195854d059a11a44c380fd1b9617b46d944a58e860ea2234c237035e08b4166844b12e625fc1668977006200742348983088e45e2234c2cd0a9a194c4c58a27072f13cc4bd4237835e03f4197832b046e1294166817901fa15344c3832b1b9617a42f6842906c60cbc2688f130b3e16444b5844f123a260c241864d204a1bec3a18499075236ec6db8397072a11a211bc22d035e048416680fd065e0cac29e8621046e1342310c9870a9a00c400e82e1031a410c4c1864d1d7e262a29ec32f06562be20d7c22d059a03f41958031003a06bc29e89870c4e0b743108195131a25fa310c2cd0a7a261c07e862711ba0b7448e832b003a25a457e8977012204740c0858a8a7b0b3407e854d065614f426a897716a617ac6e5453d8c4215342f182cd0f06260c326898b144e25ec27b853d1225188619580fd065e0c04189839b806200740ca422f859a25fa0d7c22f035d0a5e1f889a2845f153407e832b045e0a5c0dc8dcb0bd638a425d8bca852f153432d80fd065623d46e585eb03aa38a2117c32b0a9a03f455a8031003a08bc5688190845f00c400e822f20860a5a117c54d0cb6178c16680fd06561e0c47a8dcb0a2a21b450641af845a03f42a6832b006200740d7822f0c4e0b743d0839b032a165c4c686af0c410e6e07e832b07362bf4478820b0f810e6e07e8627003a024408e839b041623c21cdc32b0736))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c4be407784d61f84290801d004a01da135c7e500f21f74123c5b5065e15542748ab280ef233403b424582763d6a121c45f13d508de17482ad062d08c6197832b059d05ee20c817a843b193c121420384d608c20f4c03f066d06e632782fa8333163c0cc41af860644fa03cc5e300f106061be8a0a82f715cc1af415b869e238a063c07902a6261c0be8a3916ea031c51440cf865e1a9a063c3030b5e0cac0188025041a080c104853b0356031c1a889aa818f00740128f6280f3031c2a68079019e1d041068031003a009401787e10cb21f4a067c15b07e6031c067815b04120cac00e8025041a2352067c15b018e05f40128a2d06060f6c0c085a513be05ec49a827b162a255c42a821f07e6205c13c80c502aa222c54a84750a5e033c04b8b1f03e6081c48788c7033607a20bdc15b02f60fcc40b417b8302056c2a6817d145a0f6c4ef85af01fa2dd40638303035e0c8c2a182a50afa1694197832b018a306437a86fb1e421d0c1f289c5072a1e141d584570bce2d840bd856309a228220d7c0790506031a0c0c0791449056e4d180c7041201e40ad88af144e21c20adc079051a153203cc0c702b601e41f8820d0fa101e60ad80c7050e05f403c832306060c2203cc15b07e201e2065c537117e228c0c0889a80f3031c0be80cb018e16b407e830316ea150c03c82d7162a08dc0dc8af51b5a12fc4cd4079818e056c10e80790fa2031c0ad802506b6080405b80ad182606ba03cc01d004a01e210ec2070fa1056e0ad89a307ee0fac0ad82cd018e0a1c0be815b145a0c0c19182a513ee161c4e288170862306437d874307be21f44ef415b818e082410687d1041a0cac00e8025122d031e0a980c70a9a056c4b9836312ce0fac4b5844f0862125c6ee415b818e054c0ad40c782a6260c2a6817d13160a5c48e858704da19644b980c70fce2514159882f07b612844b7842907ca25ac118887d0e861bea063c1530a9a260c32c8973052e24741368587043a05f44c5845708de11d44b78875018e09144a282b3105e0b2c3c282468597054c4c1826d07b21d22123c3e512d509160638153130616942a6878302fa262c197832d0bb6239c79c830d0a76091c47f82f7033e09143a584f30f0a25dc2ce896a852f0c4c0a9854d0f0605f44c582970b3e289c4c888fe852f16bc112885b0f06260c51388ff13220cac2b8818909ee244a0bec17d02a6153414b864d130618b4586854d0c9a08343f0427b84f60bf41658322852f05f40a989870a9a18b4586820d0fc908be27c8a10833b0894117417d8c5a15341b1835b02fa06741f883eb07be27fc22789e708f6117424a8de6833b26ac0bec2e70a9a193c0be89ef05ce14f20bec5c50a9a193c2d380fd0b0606741fb83f107d6202c1ef83131372274c0be8928833b1534327819d132e0f9c4c7419d8b8a153432785a7033a265a117c5ad06ca0d8c2ca885b0bc20b2c5be419d81fa160c1fa831307ba1ffc490899302fb0e540bdc21d097e12cc7ee87b682b70fc44b341538a9a0c440a9862d0ca214540bd82e082a7056c2a68311105e054c0ad8a310a9a0c443c18a39144e23fc27b891306321f920adc15302b627fc0bdc3f11355056e0a989ab07ee059c40f41538a9a19740be817b02b60674560822f061a158c0a982e2833b056c0be817b07ce0b9c14b83f109e226c41ee830d0ac6170c2ed83f502a622bc4c7899b0ffe264c4a4899f04de06742c280c50b560e5410f82e909450b36189893482b705f40bd815b059a0bac176830987e226c2176ca9507e20b9c4d188af133614ec31442eb87e226c40d7856302a50b362a6865d065e2b04483875905d6274c2d582cd0626054c35389290b2627cc10e82671372067c4cb83f71016031480842cd8a9a08bc1718ac082b705f40bd854d0cba056c560822f120e220c16682e385c60b9c4f742e39176289c27a89f2859b0bac2a6865d065e0c4c0a986a71252164c4f9821d04ce26e42d4819f132e0fdc171880a82b705f40bd832f07e20b3417383e702b60c4c35383f50612240c43c899f12421ffc2d4819f04ce060406182ec861326f44848885140e24b440782eb0b52067c10e826705c72b3c0618edc82b705f4171817b05ce0fc41fa815b136222bc513862882b722140ad880e85cf410c41b42e382f6222c1fa815b102d0b360be846902f50b061978a3282f7153432d831110b21e0c52382e1059a223c17182c112b6176c3f38309061a11bc321824713c614ec06388ff033e23d418882e10f06196c43482d11272099c17687e102f6082c48942c18a9a196c2a682c10a9a0c443c182050fc10b0618882c085c715343c1832f0b5216ac47f89e30a7613ac23782570c8d0b362a682e1148e0c443c1865b14ea2bfc2a0895b0583091c0e288f4835f0c3c838417d820e153432e865b06220d8c192817d0f06291c1708513035e11544e384370b0a289c5d28dd3175223fc270882f1bba0f6c1b8841113c62e3c2e38ed6835f153432d81af148d05f60be83f1059905f62b38313020e11240be82c10a9a197418884351b720b8c2d680fd0a9a0cbc1968ac111ce16444f784b9177e37a2166c54d0cba265c1fa81610ffd0ac6195832d0b420efa0d7c3e902c2206a0bec3e7158503f62a6832b01fa05f408381af05ce0ac42248dcb059a210451c42cd8a9a) (q (ReplayFast.packedGroup 6 0xcbc1958031003a134426b8615145d02b611580ad0a9a089c197832d05460a8412d8810815b089c226822b07360684039801d004a0d6c3df82050416025486182a30542096c183885b0c3602b42cb83aa84570d8c86b802f065e0cb4115846110223382233c0710fed1186115836506c600bc07f801d012a040c183877316aa412c34d8bb484570d8c86b802f0206175422680ff02620e6c24181a10a9a1efc11585610b620684039836506b60814105854f218610dc0658be517ae2f6c54d80b3170508ae1cd81a10a9a0d8c86b802f0206175422687bf003a025403980ff065e00c4196885b0b2e0654115861b0c16128410581430757032c1d5422b86c608aa226c5ad0b1e216a1cdc363005e0e6c8ac810287370e6c039820d040e430c13f439b80e6120c066832b003a025410390c3061a032c1cd841980b20d421cdc34719e633c465b8cdf02662a6a163c5fd128a0b1c48c439790221532186c32f0656454a155c2b9106a0aac48c42b985720a9c41c407780ee260a0d0c5af0b9e06e4066807306c60cac00e802f06a20c64037839716ea216c18681a10c760e6c3348a270196254420886190c3621a420c80950252041418790f11f4910667b58cca87cf02d409783e6882301cc02c80b507570d1c665439b819a01cc18c839716ea068457543978b1e199c1cd431786c60d6c31b847a85f30d941ad8b5710d609a2178c89d1b6d0bbe039832b0416155c26a822d218506be116832b006200740d740c1930625ac4b7898b10ea253406042c18b2e11ba15fc86110b2195441e427d875628b213bc47f07a5090e20c86950a9908f611e8a030486225a11ec23d1106117443f423d88c2119c4e942379406208c0ae889683730cbc19682f0835f063426a41a18b2e26ba066c1af132e09dc4b389a30372269c32f854d047a19a44d58967134e09cc32f8031003a0094017816502be2a2c43c830f03421e4c38882371292176c066423d92ce265c0dc89a70cbe15341398031003a0094017869102ca057c0b38a8b10f21ffc11e82d5124211344a4870f0f0106e64b3827b037226c213dcb750cde0e5c0a941b98cae153433c89ab057e195c2a68679135606e43d3875b0b8a3b244c7816707de1ffa0dccfbf0372115c22e887901a6264a13bc27700e6080448188df22b207144a44277935601e413b8675134509de4d58079035e09ec457827704fa267a13bc2c1135601e417789b1132e264c22e89ab0b8a01e432589a70d1a09dc27881a112061e2417c9186858326ac4d885c500f2192c4cb82c1133e0bbc4d3868d04ee13c40d089030f120be43d186330372115c069887885df1a1c10442c1935601e413ec88d0d0e268a13dc9ab136201e40d689a30d0e0b044d380790c9609ec3d4878d1fea1ec413e892084f7171403c864b04f601ca0d7c9a3082222bc25189a704ee06bc325868b0cfe19cc4b389ab13620bbc2be85b90f261c4418b41af882222bc25189a700f226ac0d784f91335128e0398b75065e0cb42d6868500f226ac2c785790baa25241028903038a237a234c20d00e5104620889a70d0a250c03c89aa882306b416085b5082201e44d581af0f6110460d682c100e6192c345867f0ce6259c4d589b104e615f42e285b90f121e8c13dc27b03fa240a18bc317057f0afc46f41af80e62dd433f85970a9a26bc4d88655041a259a03bc859057224e2039c7d1035e0fc41f9807700e610442cb87d6882310443ee84690a9a01dc197832b0946195459c8a0c89472dd403b89af09462852039c32f06560074012835100e61a9c5b587d889b3260c4c8897709f21902251c7dd00ee11be1978b3c88d306bc03b867f0fb90bc6112859b0af10b1e15b88d8848f16b417841ff8b9e163c4ee41af80ee06bc2c782c70a9a19e43ee41af806200bc00e80250fa606bc3e680770fc2197c2a684690f8a08942cd89af0d2a07fc1234469835e1f343f0865f00ee3fd43c9871102be1e043dc87c905aa05943d9445f969a0cac57e834712ea285450389090a6234dc44a8cfa889b0c24224cff50b7215fc4914437865e0cac29184d8883317944bf42c7858e1f52208c1af0f990fd62d685af09490b1e0d787cd00ee195c16387e887cf09a454443d992de11744c542e185c2234a1afc363005e1754301835e87572c2c4fb43978b1e26ba1afc10311590c262cc8308861b16644d7430986560cb422683be85fb0cbc19687f715d616c410485971e75082619782cd09d106be104807705fa06bc3ee80770b9e16bc0d6832f065a2dd429d85790fb2163c34142fd8fd21f7403b832f06560bf42cb8b3885fb0bf418487d5061a1f8410484f90fad0c361f887d08613153403b865303321f8217ec0770d021f72104c7bd04121f7217dca2d0a62285a170c2e108c22192176c25f04a62eea175ca0d09ee281a171c8bb09ea27ba170c45708ba034c45b42cf919613cc45f42cd86ca0074015802506b600bc6058bf70a890b2e49a8a25138a09b481286a115b90ace3fd8983080625ba156c5ad0b5e1a3a14bca2513be100c40b428d944a285c2798a0885070cbc27640d3865a034c1e9427984f209c44c1427b8a6218c20a9c15300f2261a0bec07902fa28e2135c5630c8501de03b87e500f21f740ffc32b003a00941ad855703fe148478187c1012206f457e84d50fae) (ReplayFast.packedGroup 6 0x2b403a916f041602b40d080c100ea090c066822b0b1e01dc3d5807300e20074018819080ef02b40d080c100ea090c09580cd00e608ac03880d300ee0c3482780cb020e0b1c06f412b844e175422640df80e636dc02c8d5514f202d467640d3818202b403a916f065e0cb45ba881080eb01dc05680cd06c60cbc1928031003a0cb41ad8b7504060b0403a82dd0322185430b8811019620cc5f18bdd17be2f6c203914080eb03341958351019a080c160801d006201dc056836306b60684069847f03220b5406080750545034e06680ad00ee041c0698679003a0cb40158025005e037c1e9825d17ee04aa0a4c2eb09f213d450c412b80b203341608203034201cc018801d040a02d40c8845f12a1037e066807300de01dc056830907f9034e1018b7500e60d8c1958031003a0d6c3098bbb0a460d441278833032201bc11d824701960e8c5ee8bdf08722f6a060c07301a6083406040d3840e01ca060c0ad034203042a6819904f903060398b75019a0cac12f832106360d6c0d08073040202b41b18031004a030423f847b217e08240d540c1819a0cac20c867d06ca01cc100915906b606842a58077019a0d8c197802f016e03040828a7704ba0522060c67d05b604ac301860f01be216a03bc0ad034201cc1b2836306b600bc0bf80770182034c1218b7505ae080418f854b19c245640a7835f115a2cc45a3860f0d36216c5918b5116c620cc5438b72829f20b441881c51071052627587f681a7030433e8077015a034c4fb816512fd034e03b8854818301dc05681a1019a0d8c00e854d04fa16b42c78b7510b60fac04a845105f2215203bc17f034201cc1ad8b7500ee163c33c844d029e156412582050f3901de05681a100e608fc5ba80ad034203340398363065e0cb40178233102208ac037805900ee06e42ea860302060d8c196835b056243241fe824d0f4a09da03bc23316ea02b419780771692180c3d7407780ee095c066807300de080c340828f005e00741968b75065e08cc408802b004a0a845fb83e680ef0334039806f015a06841018681051e00bc02c832d16ea0cbc11988110c960d8c1ad80c1054201dc23f83cf19c2052203bc01d019a068405683d500e601bc0178363065a00ac01280d307a603fc12e8bf7047a36ec03b894d08921e243d1823705ea3d542fc423d86c600bc07f816105c212341788aad10b10586425880b02c225ca060c0cd00e601bc05681a1005e05fc02c8065065a2dd4197823310221a04325820306c60d6c23d80c1048208f2060c36306b611ec0178dbb018209060a581030baa3c541fe40c1805e0d8c07f80c10af6158c159829f05550306195832d075a0efc15580c0846705fc05681a1019a158423782410466185c1b180ad06b620cc12d82610b660684066832b003a00bc1698095020608ac0a68059047a2bca120c0cd0ac211bc056824f02fe068448d823386c60d6c419825b04c216cc1018073006200740c982330162054411e8c21182a44645ef423380620074101819304560164065834716b105fe066832f003a05fc5ba82030a46025411982410c2618542a88bbb09d22c645444241846605fc05681a100e608fe2a6820d094908ce066817f0406148c5ba85ad0cf2113430d819906261754151417f815a06840bf82330a9a06641d742338b5a082e5ba8bba82ff02b40d0827d0a9a184c30a8b7517760b5c58c885481bf01cc03885b10fed02b606683f1019a068405680df041600bc00e86a3012a166c1b187bf0a9a05fc48d824f037217543018103115a21520bfc0ad005e037c066801d0d46068410587bf0a9a08cc04a822506c60cbc19682d30c2e2044081817f09622d5c53e8b5482ff01cc018801d02fd08ce351859b044a0cbc1968281048208fc3df824f072d082e017801d0d4602542cd822506c60cbc018832d0cfe0fc4237854d057e080c0c88241047e0b4c12781030c162d5a101c31900e505fe18c819080eb0b7403a40df815a037c33f867b019a0cac1a88225019a01cc03882fc81bf02b42cd844b00e60b7406681a106c600c400e835b0a9a128431383f107b612045bf87bf0a460c640c88240815b03341958351019a01cc0388065015a112c1f981a107e20f941ed8b7501be0b6c05a812e81bf037c48e894102fe24e206fc28f04161e2c3c888010d9e037a0bfc6550a9a19fc17e40df82fe09e406f8203018a26d20bfc82310361fec3f786550b0205fc2a682a1101d080e2c6827904062de44b782b711c1082e197832b04da1634105827904ce1b34400823302f242d4065420b9046206c10587fa84db271c1838ff484cf099c4c187fb12de09b45bc4267926e099c5bc88230416206a133c9eb13c6082e32a8ff4815b03341f9839b015a082c2ea83e5108a20d441e87eb0b1a0ae413382030df61b3c115806516f20f6c423422b86560d42105c0ad04560334039832b041615343028603115a097e05a83508417033405685d50ac60e6c0d0825f00e6082c16f90c3086e0a8a12fc3f10f7d02b65ba80cd06560d44066807300e20e6c0d0844d04be15343df80ad05be0bcc1514307939e271c32a896a854700c400e8193058e032c6d0425f834219fc166844d019a0cac151825f10b6165c1a8867f019a01cc0388aea854703341958351065e13ac33f844d019a119c03942a18b2e))) (q (q (ReplayFast.packedGroup 6 0xea47318bfb17f2251439f885b0b961dfc07c84e109d225ea017c077019a01d407e836306560d6c1f886870cde25cc4c383eb07be113c4b583d908f610c473b4025819a00941378271040601dc06683f70fdd00960128311005e01dc03a80fd0cf216b41b2832f065a149c038881100ea03f403b867906ca00bc293866700e60cac10482cd012a39fc0b080de812b01dc03a80fd0cce19e4104802f00e600c400e8095032207f40a988f0812b01dc03a80fd0cf20d940178527012a23c2038c0750656007460091051da60254474402f80ee163c09585ad00ea03f43d5860102fe06e4163402580ee16b4066807501fa0d941b1832f06560094112859510b600bc1f8866f0bc20fac22780711b9615442748a8f046202b605682d117160a640a7817d025a121c73140ad96fa01da038c077019a080c288830100ee00c400e8191050100be012822500ee16b42ca885b0b860c44066807501fa0cbc19683f107be1a4c18b80f911ce033403b83eb07e20f7c01785ab065e13a41b1844f00ea0cac0388e7b1cd2300c73e83c3078a12244f9894f09ce13840c74071819a01dc1f583f107be00bc2d5832f09d20d8c22783f700ea0cac50b84e309be13945f88e651cc612244a7880b13720ba40629122805f0cbc2748363089e01d419589e7136a274c4ed84311cc6138c73d402580ee033403a807306ca0cac018801d06b600bc0128529060202b457a819500e207f47338c931c5a15240718e7e805f01dc066822b00ca0f7c01740ad804a037a017c0cd00ee0fc4039807501fa08ac037832b07d60d941b1866f089e0d6c23d8203218608c4131852b0196372c5a980951c4e38ac24288e48057009401580cd0ac61eac03a80730656037c0388c60805701dc2d680cd00ea03f4039832b0b761eac42d8b4100e2037a012c0770b5a01d407e832f003a00ac012802f04122fdc27482530c6a059a03bc0cd01ae034c067807501fa052434783db065601dc1b280ad0a4a031c2d884a70c6a216c2bd83f306a201943258296829301dc056807501fa0cbc2a884e881af01dc06980cf00ea03f434b8a270d2101de0678149019a01cc195897b01ae27cc1a8806f00ed035e0a48a19019e25ec139807501fa192c0698a1d0afa03341ed89db0b721e2c06b855d07ca2702069c0cf015a05240bf80d312f605e4112822712620a9c4a941798292034c0bc89f3015a01d407e860d06c60cac1ad8bbb135e16cc4198a2113b611745ff41798292034c03a80fd0cfe285a069c0ad00ea03f41768282819f02b403a80fd01a61a041768179019e0dac575417980ea03f406986810292285a069c0d3015b02b40bc807501fa0cbc2aa84e882f3052447680cd040601d41958dcb006200740bc81a082a70d941ad854500ea0cac0a98192815b02b410180cc82fb01d41958dcc829305f40a441a18322025603a832b03b202540ea8e18812b007403a832b15fa02540398a93023a07542c5414989ba03340a48203059d064e0ec8e5482ff01d407e861506562f9c5f48bba82fb01d407e817905de01d407e8365065e0cac196835b0b7a14a413f85970c2a06240be8fd1059a2eec33688e7058e2f9a0bec07501fa1854039825112c22eec1138207058d05e60668073063206ba0b3c5bb10b5059608a81e10115058e08b85d882c307f40a9c2fb121d03e603a80fd0c6a0b32063c4b500eb01cc03a80c700e20332063c22b019903061b891bb00f33de41a440758182031c066807507e22baa03ac07500f2054c06382ad01820cbc34b86930b76037c27684e904a618d442d40df9412283c50b40c780f2037c07c80c702c6059c41e40c780ea01e40a980c70d0a03e406f80d902c103e603a836506c601e4063827b16ea16b40a980cd065616ec42d85e10d0a0d6c1ef847b06a2037c2fd80f900b2052a06fc07500f2054c063868504f6030432580cd07ee0f7c1f5881f1016208c407880710061614218821d0b8a1e6425c85f4818f0304039832b019a080c1a8806f01be01e406084d9019a080c063807900ea054c3488a270182059c17189f2818f0334039832b06a201bc10180c1018e037e40d880f09f21fba063c0cd00ea080c06080c7119e08bc51840c7819a0f9410180c1018e26f44e384f91165031e03c8279019a0cac1a8806500ea054c33983db0182192c0638983141a28d44f18b790b8a1b343ad85f711e9031e066820307b6030406388b709f2275a063c0cd06560d442c2807500f2054c032864b0805030603a807902a60bbc066807500e60c641b28529035d01e623480cd01be0fac039820d018201e406380df81be01cc10380ad835e02b2063c303050e19c41914079818201d4063867700f211a4514414f82ca272c42e843313fd031e06080df018e19c433a864b054a053c0564165886a1b1c422414f865608b426a81790595031e18180750a9a11a43a08b85018e09aa06fc07501a701cc1b2820d0a51030603a807302fa0304344868b019a0c6410487f68183033403a80c100e605f4106868c818301d40be822b0d0e01cc038819d00ea01cc1b28031003a02d402c85290602065457a80cb068e33e2056c32f051a1a9c575407782ce204a03ac32b0062007406681a1015a030403a854d094a0ebc1fa894305ce04ac5ba83510626064c06582c70822186c6d040758182) (ReplayFast.packedGroup 6 0x3ee46e68c6d05de36fa186cc451f323532180cfbb00fe09b411b89d51a8231146a484b1059d0bbe0e884bf05dd0bee3d78f26852f0a5c04f87970e661af43938d470fb6365a17acae71bd50ba66338f991bd50b5e6338b011b510a5e04f82fb1b8d027e1b88329052e0ba45c48b930e6a1c9c04f8d9b0a0226147e0840506e22e4c399871f0d7a1cd43dd8c5b1a7636640298f991f662e9c16b83c102620e14240901d0c72053c6cf84b122e9027e174872706e22e4c39a82970652103404f89851a950ba614b82fb1b2210341b88b9306021cd214bc2fb06e23eec14b8d910e4e2e4c39986bd0e3e0bd40298f991a760c3416b8a7105d10bd639380091f7601fc6238b3b00aa29c481982f518f62f3c4ea430d98b636340aa8d3a852f3eec1b88329081a0a5c3939091020e124c5c9809f0e6a1ccc5ce871f0aa60a8e2ad8c44852f0bec14b8775013e350214bc40d1f760bec1b8832916b6124c5c9809f0e6a1cdc5ce86ad0aa60a5c5f782a318990c263cb84bb0e6a1eec42f4301865226146e542fd98a602cc17e42fb85f60dc46cb877d071e319c39980590d7a1f6c6a342fb85f60dc45c990eb06020c1e7dd877518890c0604f909318b50bf6653826d19510bee17e837105f50bf61b88b930e6a43ac38b8ffd1b1a317404f80591a790bee51d8da8835701540d542f99f76319a17acfbb18f1003e09982930216003a179cc4d1602355a178c0531de21aac37181d115390bbe0298ef10d561b8c54e419f8926067a176c4b110f50bae0d9817113d90ba62838553187641341c28e0a85cf4464723427b892636b46d084b904f50b8625c83330f760b82171c371172643ac63542e18a0210b44c24149870a052216fc1810c4a09ce1c2827285af35343ed8d9c85ab0e1c36e41a78aaa3b0a02dc02300b6069c0c642d38efa371a168c423231d09ce210850f0445067e13d892b00f503066e6849300aa41740608a9b14e21cd439985a9026e04e438b86bd0e3e25647fd819f04e631b2167c03b21cd09ee2f98bab04f50b3623584fd22410b2e24c847c858f310461b8081046d0b068228532857f02cc69b42838506320213fc27f19250ae636986ed001d0ace28389e8855b2a7c15642b1816a3ffa156c49f11f5023e0479078855701545388e4b082e0e14152c49920810a8e0598c94854301fc20b838704450a7e24f86130aae43f42948b431f0e113a14cc61907710a5e71780b31aad048e30f812318550a3e1ab88a4851b1cd439986ed0d7a3ed47a4829122ed0a0605a8280850701646ab4281823a3ffa13fc0591add06c619884b909aa0d445324155a0ba1ccc35e89590e3e423c0cf85a906e23ecc39b86ad0e6a1d5457b8137027201545388493065200e47e78bcd012a06c40aa8ebc84fb07cc0bc427b8be6210a10fc5a90b560d120e6c21f039909e61c28fd3106509de282870484e70ca401d89a9202a025475b900284e300647b0426fa0ba010484f42678a0e09bc65f826714e21ccc69591bb0302125c697426f929613740608497091a34bc8748d2a84db02c450d426b816637aa133c05514e241341c28d2a84c70e147e88eeb044509462a9825084bf18b433042558aae443c4aa40fd81fa2062128c6091f4d090e01e81d31ee109061c28564803b007420d40d5803a0352064c01d019108fe00e8aba847b0074674423b803a11b211bc01d04a908ce00e901a846300747d1422f803a2b22116c01d1d7508ae00e8988844f007429c4225803a3ae2111c01d06d900ce00e8032843b0e1c264420b869e2322104c42323822e6a102c61f0a3e3df2101c059068d07e626e89b2838b12fc85141b98a0e0dc43cb90a30e6606be25889d9209906ae3da89f8834714040ec87970e6a1eec77c41a186e21caa06fc4cd01bd060628385510301067620384850875065600e88290712020419f833d098e111421f83b483271374492418f896226520bfc5ed20921e5a0bec053082e1c3424d89a502620f0404d86fd1f6505e62d89172829b18e40a64167870a058620b84992039054e01c8472829f1bcc1f28aec829b014c35e871f1fda44dc84741498c720922096cf0511e504ae20b83d7070a20ca07ec3670de103e60f980b1042503ce0fc873681bf2bb41d190910a56041c21e40d7803a275482b808103e60e244a58abb179e17441b58f2f04ba092c12b84250049034e5699026819f046c47b40cd8be6146c42787688197079c7e640c7871e1cd43dd8880815b02dc51e40958442088c009407983460daa03bc613235d01d61d1834080e70aec669407180aa0df44ce80031c3900c600e88b50bae1912017c37100f21e5a015c0f31f9100960a688f2803b0074018832b06c60d9403a80fd019a01dc2d680250af600ac5ba820307e219e4337885b0bc20fac227802f060208c42a883ff015a0632017c025005e28442c489ca805f00942c28583137900ae012857b00ee16b4066807501fa0cac36a885b005628243d5860107d628a42c289c48057009403b80cd0b120fac4e2402580ee01d407e8025005619f433c897e8057009403b807501fa0d941958031003a00bc0388671059a0674294830100562bd40ca8e671cfe038c7164071804a261c01780770b5a033403a80fd06c60cbc195832d07d60fc42dd83df089e25ac4b9869312de0e5421888e70b56)) (q (ReplayFast.packedGroup 6 0x3de7c0808a817b076c843409b817a026c12180a506e20d3c02380f7067a0e8c6d790570bc6045c55c40f7848636b40ed817d017b090c04d8c5d048624546d4409b81362a6407f824306e2026c8a5814d0aa600fc07b81b90179026e0a780f701fe090c1418e290136154c28387971f361ccc82683851c56071c566417d86e2421a0a7c37121e603dc1218371210e38a207bc0ff0486053c0a685530a0e411c07b89d5096242c41bf414f86e2452c01a872f01ed05367168203190903de1b880f71edd03fe12180a506e238bc01f80ff1f26392207fc243014a0dc48a58e4d040a388c08a86f681c732ac8748ca4814b259405280b31a79037e2178a4a8183006467040bd9aba0164641409b806a2bf2047c62d1eb901d6283821480cb12c403a403580ca00d402480bc806b038c15880c1006a023c04d80930162315c5398c4881371df4060408f806a030407182b100aa3e5c3be8c6c806b0304071817d01be0194158808f006a026c84d877d18a9026e01a806501c605f404780c101be0ac45638dbd1abe0bbc62a403581820194071817d083a037c158805514e203fc549909b006a026c2398ffd195a0e145c840ff81c603040be80650562037c563809b008211cc63540c18182038e032811f02f9037e1b882b1018244cc0d08c5c8183030406f817d00ca0ac4179808f016632545808e2e81bf01940be841d172a04c43f980fe8183019402580bd9f5a05f204fc5190b920e6420a409b8556019604d809f00ca0be204fc09f052e026c07180bd01823c3406f80b105fa1df46b640df80aa29c4174823d05e10306653877d1cf102f604d87271a8e038c04d80bd18760bd205ec09f013637a204fc09b013e063c04f82970136351c39380b106a20ba453488b10aaa050c41284a114c5027e14b809b06e2027c8998c670502068c6dc409f81c6424c04d809f05a6323a04fc2970abe026c3cb873305d21af48d38de71b72108c1c2901d0a020764176814e8137038c0248f370136038c1b880bd09260e3404f87330d7a1c7c06f82e321d60c1c8d3903318d208f406040df81be0dc4249838d0e661c7c35e91a7206603046e5823d1b9102f604d80e3017a027a06fc7751a8102f63cb87350e2e0dc419482e106e2031c2568db28137038c849814d01c6027c1b88493071a1ccc38f87270136352c61d82a281370dc4249838d0e661c7c35e87350eaa00248d3805501363fec8198131078202f461d89e101be2ee44e840bd895a01fc5da8df51bde108c139822b070a14fc240814f10d225c405e8104829b038c84980e30f2e027c39a8733095a1d543dd86bd0e3e067c3938b8b067234fc0838fe1234e40cc1d18dbb1e86370462f8dbf0aaa05320aac63f0a95038e071815502fe063e02c8d4682ff05fc0aa80e3031e02c4393835103de09b413541ef89aa299425f8b52831f2c04629417f9b520556071837102aa05fc2498b930e6a1cdc38b86ad1ffa2fbc0c780590166325413681ef04fd063e7dd8c4c82ff05540718371172634f402c8c5d21d6368a0aac0e302aa3eec1b88b930e6e1ab45f7804b012202c462241558096038c2e98d3c81c705f40bf827b02aa0b9c0c780e30571063e0bf827b02aa0b5c0c742f19cee1df465242e785ce39e216bc05502fa446473c823d14e239da0c7c17f04f605540be8e47150e08f4722415580aa3e5c0aa8fbb018105561b88b930e6a1c5c02a8f9714e205f40c781551ffa372c11e8fbb1921063e02a8a71031e05f213dc27b05ae0bc4071cdeb01c60be2178c27b02fa2a1c178823d1bcd0bc60bf827b1bd10b5e13d8da8857301545388f971c8a08f4724427b82fe01540be8a711f2e09ec0aa82b91f7631b215cc27b02aa0ae47dd823d18d10ae663589bb1bdd09ee02a8f97031f36bc6d6823d1b5505fe3cb87350f7605fc0c7827b060236a213dc7970e6a1eec0be83010f2e1cd43dd87550a2231746d1828104f5063e0bf80550f2e1cd43dd8f9714e214440be818f0602392464189bb1c89063e0be855f0f2e1cd43dd875506e2067c24981ef1b4105fe3cb87350f761d540be837100ca2c0489982d71b46067c2af8da082fb063c0be83170eea34ea0bec2f1031e0a5c02a8317207a0ae45388f971b3a0dc46cc8d8f02fa14040ec817f1b3d0c5e0c783171602363218bc2f1031e0a5c3cb87350f760c5c180891518e10c5e6c681a11b210bc615c818f05e2014c7cb8d9c85e3063c6cd82f10572063c14b807f046e27d44ea84b11b320b3c6c842f18572063c1788d8d01c63672178c18f1b360ae40c782970aa6141c4ea9047096236341788d8e85733eec15c430d922a372a15ccc5b031f0a5c15c830d062e2adc81e87751a7e0dc428081d9226621ec0c78d40862f0dc43cb8b0122661ccc35e8da30fb61c9c69e430d85722adc1838fbb0f2e1cd43dd8c5d060314040ea8eca836314440d842b986020a5c15c8fbb18d50ae61868d4b0eea02c40598dad1f7237d45f78dbd11621aac08581d1052604c415c430d86e21f6c35f86c10d7a1b4c35687230e662fbc8198aef1b5a37d46fb903d02fa36f48978dee86033eec0048297060227d4393830d1a7a31140718bef1a9a1ab43a3873715de353a186c9f51f761f6c36086bd0d5a1ccc577829f18de2fbc6d843019f760a5c55b8301061a1dd405880b31b5e) (ReplayFast.packedGroup 6 0xd41b88de91bde01c42498b93174e366c399873d0262020c21186bd0e3e1b844ac85cd1ff60d3c0f184dd0782015c113817c81ef003402c8009006a03661a38dca80af06f41088311041205b406c8270806b026c10580f7006a015c6e6800d040a04546df40f7806a015c5af800c80af015c4ea84b10a0e154c823800d022a42c46d94057801a154c08b818f155e00fc0dc4035806a01640068d4d14f2373201ac0570a0e154c82389d5096200d482b8607001a29e402a809b14e2055c6e4403580b200341b88a7d006a358202bc057001a29e46e385530a0e003453c805520da29c4399809d1b9103a60eb80f680af016400680570dee35b202bc00d1532350201ac1d71845003609c8965006a03a402b8cc5001a049c48a815a80af00d407480b319b5003607f803500ae33040748cc5001a00d407480ff198a32e40938cc3029a0a1401a80e901fe331402b8cc10e721cec3bd90b3198d03fe07f803501d202cc68940ff81d200d402b80b301fe2b54699414d89622f1209cc0e902fd015e093849900ae00d4093841701d20dc43cb873b0e661dec38f8139197233140e08a2a82730dc41c381391a2644cc07f413989c613fc1608b3480af00d422b80e9024e10a40048371027232e46628f9d1f2e1ccc02b871f166a00048518fb1097a3b1a09cc499082e020415f8387053220cc1118a3702f60ec48034135882e020c116884d201903a60748055006a04d45388cd6826b03a41c28127082e0a92074c13901360534093803501020e2402c81f3040608840268cd90f2e1cd407487bb06e20ca410a8ccc81d31e5c3998127013620a402683890102002401a8371065230e407484dd16aa335c09a8195043a3322110c059029a00d41b88241006a0dc46888d31188243ac39c42038012049c11084170712026c3cb87350f76080c12184991065090e040875d0a1a13f4414838917b21264380422180b200d41b882210483333c8998c388443053409380351a221df4163421583b226142028a2309fa085428c421d883a0484511850d10ee2f647c54203829a080a10ac4b1124d05360a68055024e002404d803514e2154c4ea90570c0e335c0abc4c50a0e0e1411b8fd1004e11020a6c1270012026c01a855313aa415c26584c50c0e0c2c65a4139806a32d2093c12702ae015401a8f9719b5049e0ab8055006a0dc4194821514e2049c5b48b6d1a5a34ac3cb8b951f5200bc57487350e7604c409b81390266078c26e84e707821d440be862d0c7234bc24b898507320f1c3a4874d0e521c1c2e4814c824f055c1b88b930e661c7c2e684e1043e3fec39a87bb00aa2e9c09b8035042a29c419481271a622dc40a78501043a2612093c15706e22e4c399871f0b9a13747fd83c10d7a25640f18055174e04c410a81a702fa18b40ab8055174e0dc45c987330e3e049c2e6421d843a1022093c37117261cec3a887350f761d54249803519b2049c66e4215842a055c02a80350aa6099a10ac37117261ccc0ab805514e2141c01a8553209a0e1466b41a188462a4207fc0b301fd055e01a8cb502ae08520cfc63d0f39055e0cf80351f32336c1948371006a067c82e873502ae1ccc38f90130342335c89c8cd8834313744a5415787120dc482e87330e3e404c26e8fb30e761d4439a815703e6069c1e08493006a0dc419487bb0eaa336466e89850a0204fc2f584051992145c0a184f304be12020abc38906e24174399871f202613740408009013600d428381a116aa288c4f084cd0842055a0cfc19f006a016465a421d8be212dc28b41cd8442073210ac03519a9080e01a8cd883df12f41d38332814b02947fc87330d7a1c7c7a484651ff5029622d8459014906b62a882b283431df4667415782ae0eea089c40d0225056e01a8f971f32015461b41578a1212ba09ac48d0e5a103c09a82cd21c5049e2f586610cc613cc0ab828f0a2d026e04d803519962c04093414f881609da093c127006a026c61c4127829e049c0ad81a110e6130c023834f067a154c02a80091f3600bc0f184dd0a8e16bc1dd85cf20ad068609380551f2e026c0bfc03519b5056e093817f029e026c01a837102b6141c0d6855303de06841c682411a1d07be249817e835b2a1c093415b80aa3e5c04d803503de344a093c17f0852053c004809b006a06b41018331008e056c02c8b51181233041f1823d16ae049c41f415b808e0d3c19e83a3087232d4214800907122d5c5aa815a840705fc04d803500b232e40f7c4bf04dd06b60f78203008e05fc0a78009013600d41a78873067a12c425383b3042a138c7ce873b00b2095434e8cc7092206b210accc516f634cc040821c8407026c01a805901fe29cc65c41ef82fe07bc02390270e761a74242809b006a0d3c439833d0962129c66d81ad869e138c7cb84fb161e013c0d683e9185107be0bf90270e6a12140d08407013600d45258d1283473cbc19d41a187923ff20bfc09b02fe067e01a8c3882ff026c01a87970e6a1c5c7fe8ccf122a33520a7c309029d05f61c2848106ce153a0a7c035013633620a6c5b70cc103fe6218059198902964e68f48801b1e5c399871f0e761dec1b884e309fe3e5c59a853308c6003204dc09b0e12090c04d80ff014a36bc0a680e909ba252c1148d5c829b1e6c84d91bc81ff026c7b982430a69026e04d824318b9)))) (q (q (q (ReplayFast.packedGroup 6 0x2752018c0070062019c5b38b750aa6141c00990470e8e275482b8db71a5213142658607003e23bc1188d23062a025409d848f0db605ac083839d168d019e2a9850700ce001c0188c3b13aa12c48cf8a7d1b8900c62a985070062019e82380128063004c0038cd30062020c283841d047e08c400391b5233e02746ad803d00ce023435a86ad17de2454628409d800e0274358808f0119027602a80070d7a395c6ef40318026001c6db803119ce37fc0ee803d0aa6141c389808d0d621ad4356809d1aa601645f78c76813b1c7c35e837d00aa026c7a48959070a105c09881e30a9213741a683c1059500c60098507006208c40038db719a6043c8da81251055023e01e8da68063001c6db871316ea154c092808f03e60e2402c8f5d11820274012c55303e60e247ae823f0102141c01281ad0a4a00c4221830f068600544a3409d9b6e0d441498aa2811f001c6a2800719a6001c6db810f236a377c0d588630006279203ecba3174215e201ac72d0069015e1398262806b0e2409880a3011e11aa009c0071bba01f400980351876154c0038057220e369c01e80870d621af4283809d0135015e03e8013006a30ec02a837d000e08f46d38e211bbe00f42ec403580fa004c01a8c3b000e369c4ea8007012e2e8c669809f00fe012c1c28056813f31946ef803913f9026e02a80071cae1f6c709409580aa001c35e904d1cae0e14691407d80fa004c2a980071b8a141c0038e211f5e29f40d786b080fb2dd40098035012a001c669807f13aa415c258859705be01f46e24095800e02546e280071b4e054c63240958aa6141c0038cd300fe09444ea8dc50962132c262826300fb377c1228c64806b001c7dd8cd2804b154c1c481f30a0e3f444a58081179e00d4006836b04ba092c012401380262dd4003802f1a89019e0038d6b158a356a009c5110026001c0338db7023602146a2805903ae04bc1a88a9680cf144400980071a8a371402c8c6500a6019c49d8da680cf154c2888013000e35146e28059129600fc710835118ca1374043878f14fa014c35886b5074612c438f86ad149208d4296834b1fde0a540c140578a0e2f3c1b4822280872124517401d8cd63e92009c013003900d60418f330445004e00980071bc100be4a585b101ad00760038d448027001c1368cd2801b095c1b583e0800f0034003907706e2001c006801d1efe241401b8012803b00740218035013627d402b802f05d1007602b800d000e026c01a83710f360e3c399871f1f660f0461d9061020e00240268de91a962ed41c483b7068600742b4876512e1015e0068709000d010e0038f991be9001e3cb87330d7a010c003802f1e8231b2003c79700861ccc38f8ffb07821cd446880350136019c4148057001a0024017837106522cdc003898518b6029409a8c6880cf1e5c39a88d100ae010c017800d06e20ca4633806703b614044888c5b01162b340028107051a31a202bc09b006a30ec03e4043805e311402b802f0085015e0178c451efa026c04a8057006a00bc006837111a22dd40268165013e2cfc19c8194813f0e240408829009a2cdc0ca80ed043a316a04ac797005e319c39a88d1001a015c0ed903e80af00bc02b8c6a80cf1b4c4688111081a3db4398808b0392000c07a4057813600d40178c451876010e0598c6c806b3dfc006804322d600d2009c0130d520e32009c00d1076241401b805306e20ca439a87330e6e1af438f80950d5a25647a4821f1f662084033819b01860bdc13a81c703861c14009839901d602e201ac3711fd2010c0068905006a015c00681151b6500d601a80571b9500d601a909b00ae010c7cc8dcc80af1df4021c057001a010c04b8347008600bc4b28c6d001a00fc04f40438086003434d807d805e31aa021c035001a010c006802f040a01f464481d70166312a03ec00d13aa12c48584035806a01f4114800c80fb00d402a8097005e003403e8c8f007e0d1c7cb8ca9013f154c0dc407d805e01f405e8035005e01f404f89651929027e017807d06e2141c2a9809f071a409c2488c910302325a04fc02f00fa003408b87350e66234435e904d011625641c281c720ea324201ac0351b8e00343848035005e323c04f80bd992600341b880bc813f00bc01a8c8f189a00bc006837101663e4c5c98c9500021ccc0fc894a806b003404f803501b21a6c8c540d9813e01f4006803501b61c5c0f484b121da46ec24b8a57149237b204fc07d001a00bc629809f0e6a23448c98fae813f00bc006869b194e46ec059848d092e038c654407d9532003202bc02f18c100d63cd800c805f01f402a8057006a00341b883290f2e2ba401787350b5613843dd86ed022e042453881db0a020734791809f130901f604d8057020e01640de8035001a0dc419487970e6a1eec0ed850101da146469d84b11426257202bc0351efe20740064035806a003403e805901b100d648a807d006a00348c5805680fb026c01a805900fa037c4fa89651a81037e02c800d040a25948db804280fb026c105803500b201f44b28d411a8e0dc47ce87351f2e000406f8fb080fb00d402bc00d1f2e3e74000807c806b003402c8009006a0d1c186800d001200d48c58009006a37d402b891501ed015e004803500ae36f4006837101d237a202bc059001200d46a58055001a29c404d80f70012) (ReplayFast.packedGroup 6 0x15bc7e882d900be152c1038fa50036141c26284cb0a46015a013c027070a00340098b6f20ae002428385530ade3f440168045037a037c16c8549034a0632016c553004e004c5b79057001a06640048351005a3f241038a68805b141c26284cb1342015a013c00d20ae00242838553004e06f401689d9003615bc16c402d801206f40228553001a004c5b790570962026c7d282d9031a06942a380c301bd00a603c81fb0a8d009e2a980e2801b27540098b6f20ae002428384c5099a132c291800d00ae009c0de83511341009e004801316de415c00b85070a461314265800d00ae00a40c68385049218f47e89029004e08f407b802d07f61892016d09b05ba2d5c429400d80262dbc82b8523001213342588507001a3eec02c81bd042208640f881ed1f4a0dac124835d06c2018c035806f014a1dcc01680410c0e030c81480bf07b6112c3b28a8d168e3cf468c8d0101463392061cbf5181a30545b1803f21cd02fe26287af205228041fe83cd073e054459940418942062c02080da805b133400b84cb09622dbc2d68313005a181c09782b501ad02960098b6f20ae148c004800d037a086410881f103da141c7d2824906ba018c03584cd06c23eec00b84cb0962426c30484a10316034c01680411bb500b618983eb07be00b407540638a4606f400b8b6f09163c947438023031a0c4c015400da0ae148c00484cd06a2030c03c80d9129600342258b8b07f1003682b8523001213341a880c3088e01e406c8607129606d428380a504b2096c006806306c208940d480be8187002426683510026415c2918507009e084407c81f103da3e94124835d01fe1dcc0158313052a00b404e8bd5020a36ec6438db71ac6030c70140ffa0ae148c84d80d8814b01e42918fa50a8e07f4534409d813a029207bc50700fe015a07ac24b005503b64a58079009d035606a840081d7455c788409b84ae0c0c17f809a806300c45be83df005a0e82018c045037e061c018911481d309a40978a8c81c70d441fc40bd817a29b2069cb6317ea303460880d31829037e00481ed0402016a06dce891d22347c73580d31d2d0366250818b1621009601280d79b6e340472c8dbb1c9e034e01f90ac81870dcc81b8ff6813b027458140a595c62b641538ade805b0064016402f814a00ba05eca6b0c9a29ba052c0a5055e296a052ca59056e297a04ec2b705522bea027c219042207cc05b4041965e2cac32a8b06804b294c52e82c5055e29b43b98a608013013c0098da50012426c0208013004a002403f823704da2b1c82b814b014a327463a8c4f027a0272052c039036637547588d4281471ce47f5912e8013004c0048da4806b177c14e4009804a002401a850700fe0e1402080130aa62754051824906a208ec6e984931621028e283807f070a088c20f855313aa3f4426440358082004c63180131ba6009400980a32122041c13690570bc602545c987350e6e1d54356819d0069028e012801304da27542588dd5059e35a409d8af6813b31d464381d11e3624fa02ec50700fe0e1411182730aa63f4402e40758252024a02ec05d0a4e202487e406989661d7a012c025009f004c6e8402f949a293c1538a50804b004c6d2804100d2004c668802f002600941b980392136028c24687ce804b3d9c01c802f0012004c84d80a310761ad4356802503663f3c6a14035807213bc6bc4025810208dc0128e64805f010401a8c5d005e00d40098e32807b0144538402f806a00bc0098cf0805f00d4009802f1ab20ddc0288037007a058c71a403d8a0e08ac6fe88050d62234435e873506b2078c03a83931c7100be01a8013007a00d4009802f1c4900f601b804f007a38d2027c55321d238e42488f77022e1adc4688a7d0eae1cd4052403d86e63e1201ac0350026374a01ac04f007a010401a8069002600bc7b3809c805f0024017409d9cca43a40e98e6b10761f1c5774035806a01a60098c62809f004c6684035880e12141b981f30aa602f40279027163e251c01a8732807b010400980d30082004c0618069007a027400989791a8502760098c75189e1cc41bb89c30d6101a604e8013047a32740348d78813b004c04e80d3993601a46bb40c3997601a461f40bd81a63bc2020c059008102e623880a6813b045c01e849306e6431a033c497091a3a5a020c0131ba2004c6a18b751f76004c04e909b00822f5c6788e3300ce425471240a589620d4a020c37716ea004c020803d2136074c05e808918221ad40338703137e398a020d09b16ea3eec0098b631a2e124c0338d0900823fc2033c87300ce0944797409d813a004c6d2409d813a004c7dd80a3017200f404486b90d621ad437786d10e0626fc05e80a5122a38240078e4e817b00f48418088813b004c7dd80a301060ddc00980b9007a022435a88d10e061cd44df90870e7202f448a809c817b020c74581a11cc502e60098fbb19a1029635886d10d721bbc707800f1cb1028e0518cf103ae386a051c1d30dd5027e1bb803f0389027611b8e6481370dac2a3409586e60ddc6bc405b837a011402d88da80cf011c1a783b306790176283838510de088a018c05d017600ca009c03104da01fc2a980070a0e004c8238231158e36dc6a2800701361afc3698ddf225e3652018c553000e141c0338031197a02040f983891eba004c3a38233001a)) (q (ReplayFast.packedGroup 6 0x2ac434830504ca120424e83db07ba02f46ed404f81de00240278d4b01be0292027c0a501de002400680f506ee014481b88b91fda0bdc01d8327092641b409b8ae517662ebc39a80dd03ca1c5c0a786991f62013c0f783a500d103d64f8800c814b03bc004800d007603d46c280a5225a360a052c00901ea361401d80f706aa12e477d890d20ce1c6c0ec8483092e1dbc6b28d870a2e155431c831f014903de00491331b0903d600489f11bd103be07780d481e729cc69e40ef800e032c6ec40ed836a2d2a074c0510aed0266006809901d22b848a88009000e3a32074c00d0132002466c803d000e345a06fc03d0019035e203837a8133036c04d80d720163e1201ecefb0fbe1fb2006c00d01c500d6281917a801b00f4006803501d600240378099000e1c9c6a140998096002404d8a9320de0edc19c89950132107408f8f8908aa2e2c156409980a2001c1bb8d9300bb042c09983ed18fd00d600680350e4e03aa01ac00d007a03ac07480071a86001c6ec8377000e012c7ce87330d7a3eb47948d92801b026400480db000e0034733803501be399201ac0990012036c003800d16ea00f40768e671cc6020401b84991222234439a8aef1cd61554095400d8132001c0048dd716ea00f404c80db01da00dc004809b001a1acc02e400d83e60e2424c84170ef20034092814322ba1e1c01a400d810209cc20b8389093220cc3ae850d0ef20edc79381f30c16185c0bb82db0796003400c802108f60d0c886822f1e3e470c10840ed81b6001c04c80ed1ad218ac004800722d6399a076c0db000e00dc04c8009007a026c1db80ef1af61b0c6ac80ed057903be003803700120ddc028818515063fe45778a710d523a647498f6520b103b6258850103b63b3a04cc09901d7001c6e14099807a026404d80db000e03ac6ec89f506ea001c01b902d1b4903ae0038dd9000e136c6eb409b800e374a04cc03d013603a407580ed012a001c04c40ed81d603bc01b800701d903be04a80eb81d6001c0658d1c81d7105c24c8779020e18ac482409b807a036c01b800701d6026c076c56d1af9026e04d80ee81d7036c00380e901d602666be8d7b13ea02646ac40eb81b603a40288a71000e3a4c74a89f5115238d2074c0071aee032c74740e78a1627440d1403d807a038e0038c6281a72344369911b1eed031e28187ac807b00f406980c6806b0a742ee803481a7034c059872701ae3342069c0071a860dd45c38b92818f00f406380d30e4e036a063c0c70079037e1b980e681b300240038d1a818f03641bb80c71f0a036e0038cd081b3031c00380d31975031e0638eed01ab001c6a140c7818e001c6ec80c98012375a063c0c7000e364a063c0c7023207642f984930191031e2af80072122041c0638dbb08720e8c19c8fe0818f01fc5ba83391cb62fac7f082731e6208aa01ec03d18c1010e0f3850308462e6c08181310522242c213403d807a010c01e80cb1a8100f6630803d01aa036c06f80c71ae2014407980d881bf1c9401ec03d1b9a031e0048dca807b035406d803d1b9a037c6d18d41095a0ddc0638db281bf037c7768d9081bf3544249840d021a140406f8d6102260a4c0ec86d881bf043420684930fda1cd43aa813f087635cc2f189b6807b036c6e4803d1a81036e06f8c950012324c645832906e2124c28088b1101a036c5c740df81be001c3928e690012399a06fc0070eea389204cc37503a6026206dcc91081a050c63940d9a0da35c206bc3751f0903566678c6101a728147bd409b86e6026a066cb8d1f390326066884f06ae22441c540c3800e33c205fc0071aed02ee3bb8342814b178c349409d86ce010443b409b86ee46c204ac007197501e60038d0880df001c6eb406b806e403a031c00900bf001c6ec405d800e375202bc1d70e39013e01d90a2808b00240038d1c808702cc6e140258bde009201ac0351e2e020c1114041893a44aa018c38903ee0552016c385033d006e129801a805715548b3400d883e0032014c03714f5009e2d58fd4803b075442b401b84ba2d3a00bc1d50dad004e04a8e83070235d2006c0bb07a1002682b800d0c2a15440048c3b002e01247dd83510026009c0cc801a8027002461d80171f760d44786801316de415c00686130c2a017428385510a4e012403f818700f207f48b381790a8e470c0ff801d0055006e00980171f76002461d8b6f20ae0034309861500ba15441a880490422009c0f8867b0ee62c440208dbb091a36da00bc00920ae003430686150aa2006c3368321002e27647ae81fb2141005e006801b0026415c3368199001230ec30a85510a0e12c400b8149005200b4061800d00262dbc82b866d0aa200a4004801706420c6c06f8547034a010a00dc01b13a900ae06480d4803700342a885070292006c02c80ec803700240098b6f20ae12c461d800d0c02185430985510a0e006c0de821103e207b43b9836b01a6035c814802b01d2199c1f5824906ba0d84018402b805601065be809c804b046c4e4401b8012004c82b84b11876003430a86130aa20d4400d818900f2459c05b8024803700342a8804e801b415c004800d0332006c7868b8b05b6083461d8fbb13aa081c1a8809b01ea0c8a00dc0091876006a016c351004f00ac1258173145d006e006801316de415c004802707120204283855303e6) (ReplayFast.packedGroup 6 0x76280806f06fa02e40de8b75080e41d438287670e4245d42e680bd09ba1554015821300b6086200bc0e316ea02fc05c807f016a424c0788fb9006a026c08284c10526005c00e814904e6178c28682fa829301fc11841418bda17cc06d40cf8be6078409387fd0d6e0d5c3ab80ce827f140409ec1db0ff104e628081db0bd61fe2039c0bd00e617ac5f0413582e207547ab412d8106107411140a18a02028200bc0e3006a026c00b80c8821f12ec0ea8a9c80f700dc70e40658f96019403d40a19eda1afc63f4039897600e40d980a080af043c02b401b8496006a095c3bd17b104a61c3812c80ab01540288c62824f0784046408f9e720402000c001011d01f6000807c80e70004039412380020aea08fc0011c41044e0008b46822300048da410d80022f22085c001184904160008db68207000469340ff8002349207cc0011a5103de0008c2681eb000465140f3800238fa077c0011d0903ae0008ea481d3000475640e38002378206fc0011a4103760008e9e81b7000475140d98002348a06ac0011d5103360008e70819700046e240c98002377a063c0011bc5030e0008ddc8183000463240bf8002334a05ec0011bc902e60008ba2814f00045cf40a580023a9a051c0011d41027e0008eae813700046ca40998002385204ac0011c21024e0008e168123000463b40798002383203ac0011d0501be0008dd080cf000464c4063800238c2027c0011a2901260008e80808b0004606404380023a22020c0011c7900fe0008e42807b000471d40358002369a014c00119e500360008b66800f3514000c00d00b2001c000802900dd001e0068059009200d4003800115c202fa01ac0070092000403a400780f20006000806300dd0006003800100ce00fc7ce9099212a42f439d84b10ef6441c006803d00de417c0b781bd142600040838a57149200d2003c06f0002019c00390bd019a045430f8db4806b37b401a80431bcd00060208f9d0e661af402284b1213200045214045808200f40068fbb037a417c509816f1f3a1ccc35e87350dda0ddc28181e7009e109c0e78405026204cc1488105199100f601e8045013e024403780091b5d0116048800d00de3eec0224091807a29cc049803d000e0ddc048803f1f2638ca049c03d14e600f4049806f000e0e0c70d861f0199024e01e8a73012300347dd80c2807b01bc0038009007a39a41bb8041018e001c01e8e2480df001c6eb80490d3601bc006805900f300f46a0406f80920ddc8a5806680d30274308869280cf00f4075404180ce010202dc1ed00b5019e7dd800c809300347dd80da808301e401ec007007a0324020403d809200f403340498092003402c8915017d0126033803d00ce003402481bd00d214040ed806f0a3212c41a08899036e417c40a817507de1be2037c3770ee21dbc35d873b0d8a022c0ac83908093019c0038049028238ca034c34f0019019e0068b8901b5017e2aa919c809324540064041801a2454020809b00be03540068fbb06ea036c5c98f930e6600045a2403d83b6124c01e404180b2003201eca3f207d00ee1db8081070e105c24c8f270ef2288c2f1810709fa1ff2017c41f008100a60048d4c801b038c006803b06622dd401e8029009202c43ba8fb900de00240488093002a047c003829f00d21d84033838d0e6a1c5c19b84b1005e43041a88ff2805f029c05c829b200a093411c802f1b6901a620b82a1070e01a2037c00d005201bc0244077883a047c7a280c108a501be0588775000e06c46eb4049805200f4006803b16ea0124004806f000e1d8403b8067071a1cd439d873311a21c5c3bd87510e5a0cd419b83a3096202547d78107022a46a46da4095800e019c00487611a32347468f862f2262339484e8d01062a19942798ad680ef00243b080070aae01dc68c8b63059e12c42b540778c2601dc2418b8d071901be0048081082e0e1c11180db157e01a624c829902f620cc51b404f864e287c7ce4049801a001c6eb800722a23342014c03d001a00a4027806900de012400480f31a9901be006803d0052013c034806f0093012481e8fad1a9234fc0518d3a80df352c6a480a51a7901a60278029007a00345ba805100d229c45d6806f17da01246f98fad092e397c6cc406f801236ac0748df080d3013c006805114e20ddc8998dee809f03545ba800d007a00a402783310932025403485570c2601bc5a18bec812b048c20b811f0fe63384615406f8532155c30986ff050901a60038d931bb6125c72f404f800e00344f88dd6805300f40068029009e0d1c004806900de01d439c873511a23ebc28f81150c3e359a03ac3471f3a1cd44688faf0a3e187c8d0406f801236247ce873511a23ebc28f81150c3e36ea034c03b00a242a419b84b1050a29c400480cb1d6a2a0c5774029807a00340278347001200a46a684171f3a1cd424c91648053105c198837700a240dc45c80b7093200a41a8815d14c5013e04a804f000e032c06c8d1c809f00348a8800701ea32ea01ec03d009e0024037404f800e0264027800d00d201d43b08b930e66017c55e8dd480eb01a400380b11d163c3416784bf1c6501a605880bd01ba01a403a40dd800e02c419388a100be43546c98c3d172502f605880071d1e3c345398e32814b1304167403d801a00f404d4069870e001c0a186e90846))) (q (q (ReplayFast.packedGroup 6 0x2c24f8059001a032c1db8027017e00040158081000201fc02f80370016107400680cb093e1de408383b70082183c30b85e300562dd41c48a451446044427e88770eca0f0404686b90d621dbc38f804f01de02ec01c804d00c5013e2f180671e4603aa006c00100160104307802b00be01c4006801d148a155406c805b0e2a1c7c027800116ea017c1bc8fb320260f0426e8765123d01c6015801680c33ba40714041817e00ac005841d0082017600b80ca80830edc771402b80162dd414f400b80160172014c05f1dd2032a005c00101220254522800900d2017c015800b01e606cc019400b8052076c00540298052017a005c00100be002c41d86b10e3e06cc020803d00c641d40298379069213f40c9400b80be076c41d86b50d5a07d403184bb001500ce07f80dd01de19247bd4029809e04d4014402b8002024404a802b03e60e240228b750066018419081bb04210186000841311e500ce000807f009a07cc1c48b7504960184076817311e600cc26780fb11d500ae00082570f2a01c401540958116024e01780008093000405180b3009102462ab8555011701a4041404580020114059827d01ed022608c8037019d020e000808181c6136c063407f81020002005c1df006e3e7c766800b0d6901ee0a2906880f3050c132886902010146214805080eb01a405f4073828e43e2038c50d09d9015602280b301ed010e02a80c1013e035406b804280d30004393805c80cf0de47d9406582561434096405d8196017400080c70012038c34d80bf016224ba02fc0550181017603780b30001015602c800080a3047c05f404b817e042404d404781c600be03780090166031a003c0a903e6069c255881880030004003402784c2093c0728246800300040638ae700dd007e1d9874e803b03fc26d81028027040c059804e802302940598074801f075c0e880288017002c3e1400581623ee2001c0af00dd00060378027002200040018105010a044c002800900e202640f0903f0d3e04c40098046800b0014004801f03c2022c35c86b10dde1b4400e800f00f1007635e83850fb6058404a40038012038c0088027000200740178047000604cc04d4003803a2dd404d80d30d7e000c24e86390aaa0c7c13c86930c22027440c81e31fbe019a001c0030179011e08b80710d96024409880371ef61ac435b86bd0eae25640f180fd012617ac8b18357027900be017806e8007103408b84950bd6458c4e4875300061b44867402f804e0044000801d022e1b2c098881d002701c408b80050d721ac435b876f0d7a1d5c4ac81e301fa024c7a183a300261f8a00ec0050012007400fc09901ba245407a807b01dd007600f8005003a1b2c037401f800a2dd41c281310266043404a8499082e0edc793870d08fa187404983cb003e2a0200ec1070212134c04a40018012011c07780270002007408281e1005e045c2148085012e04bc0564047804e0214008802f003a041400081170852108c004837d008e03d47bd821b0d7204c438581010de20a4407483150bde075c1644047804e021404b8011005e02dc00e81050002045c2148423001207842f9869f02621bc4313812f148100be002801116ea011c022802e808f00141a78011003a0414013800100122dd4023810b005d011e08b8429010a07842f9903f0d3e1ae435b81310e161d5c08082910592057c032401d804e0004008800901c6012c022804716ea00740428009018200dc039401d893a18e42aa831f00d20072025c047022e108c04280090246030434f803702621bc40394047817200145ba802e8003009c008804716ea030c08281150846020c1c2800509320edc13988330e9e0b0c00081d7011a1ac480e806e808f004400280c3084612640908778804f009c02380bf000a2e2400480e30136015402f806e808f009c0028011008e02fc2af80b9000a08ac2868105010609cc0048b7507761d3c57682c30962012c07a80f303a20baa025c5f3006a00e40604047800a0d3c0048011017e424c254401d803a0b42017c34f008e020c115833d04e63cc2013cb75018600240088385000a126420b83b71e4e20cc05f807f0292442c57682730a1a23ec2cb802f0af1004e25880a08023032400880130012030401b907b0d7e234409180888027004400980c9000a011c1a7896d07460cf2009c005122a030a008c04b0026002407180c901860044194806e802703040098b890009004e02783290026036402580df080e002401380fe8097001448a80bf12660014060804b1526002404d80e3020a0144009805c814f045407040a1914a0d5c8ba401d879e0072009c09706fa004a02fc32906fa028202dcefb01fd009e4c2813b0d7e3d2402740058012032c0718005004e3bec25c871b0e2a1dbc38f850100b6030c8ba80bd0aaa127456d806e80b7001477d8715004e059c0374011880e0e04008907a804f00140648f470d7e41ea002c0050181007631c8555070a152c60591951e1e16fc0cb40058196001400bc69b01c5001600280e3112a00d2002c017017e038c05a89ad020e06f419380a700de030c1be85010972007402d81050be6076428e87190ece1dac3b680051dfe1c7c36487030dbe072c7fd85cd08160ccc0f184e1004e10ac1078137018a05a202dc501016a06f4140805f013602f4206898122e9) (ReplayFast.packedGroup 5 0x12c0108087128e1ae423a876f00ea2dd402f80bd0e0200aa008c011001a143c0228b750a1a003c1dd863900123c7c793801280230004006850f008a2dd4286800f077618e41b3800703e60e1c1a182bd0032005470f89470af211d4008800100ea076c02f80370076004a008c07f16ea002403a805f01d200ac5428886801f002402e8074801b00044928011001a0dac007400d800207cc011800d128d003e00081f3008a2dd401880110252002402f8075006e0214001800f037608d40c881050226044400a804d011a251c06586b90d6204c437786d1002e015c04c40178d3601d2007c00103e60b9403f800900ea021402f800f01de03cc029893b036603343ae8032801f01fc007875d002701d40ed805f10761ae4373805f00ea00dc087803f027200f2008c001070e07cc018804516ea092c00688f2800f00040f9804516ea0e1c00d80730252001c0558059005a0034286801309da085c8398547050e0c748008010802700041c3828905161a9c8398547002311e4878840107760d42006c00100fe0e1c11184770019003e0148074801b00040f9854a801704940008499082e1144793838700f6000c0bb82db01a20844223806d07f9001603f83d6800701d4000800301961a6c02340038002005c049800b000a000c414808b071204b428786230dca131c026800d067a2c5c1ed876500f900361db800a800701a400b8105001e017c05f80030069002e0008b75000a005c034800b0012003400f801d020a017c0248043002600442f7840700d5007e03f8001070e050c211801f0202088c79c80790bfe039a00ec0010906062c1328143011d002e000801700d20014005848300f2062a005c069002e0414002805f0016007406d808901f100760008005002e04140348027001605043138315004a00740f980390942050c16a8021025e2e6a01ccb09041a2cb2012c017020a017c0028069062a05041b7803703c2049c35c86b70e161b7c053816b052204c408084a115e1002e00b810500d20dbc002805f01fe03a406e80370016021c20386b901d61c2c0124027802e0014313810500d200e407480dd0bde009a01cc005002e01a431381050282009e0008269025e1d8c250818b1555005e0008027002e02c483c811d205d005e00b80be804f005c03480138026000200bc00100fe00e401380090712017c01b8b750172038c00b80cb027e01940f54039804e002402f8005005f02f4015c037018604e40714027800200bc0428082804b00040288143020a040418a81d70bde44a2006c0550001002e01b811b10ce009407440058016127c00680010162001403b400d8002)) (q (ReplayFast.packedGroup 3 0x24c071808b0002032402f8075021200dc04386b10a02295403740018012038c000800500be01d401b8ee90196076c01d4005800a15540048075005e017a002c00900ea017c002806101950016000800d0a1a143c1b38007008a2dd40f98075010a000c1dd800f09320014005400f80de000403a80850006012c02f80370012021c358871f03e6003c2a384dd001a0d9c029834b0782463c017400f8002002400780110c7203a4006850f008a2dd428683bb06ce001c0f98075010a000c02f802b0932002e005877880230004006850f008a2dd4286800f077618e427e81f30012017c03a8037010a000c00882c31c3e) (ReplayFast.packedGroup 0 0x30136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27966 : (runProg 6 (evenMask 217) (s27966,get4 s27966 0) p27966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h36 h38 h52 h56 h74 h80 h85 h86 h88 h99 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4086,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1235 88),Z4670,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 Z2274 108),Z6558,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3186,Z7343,Z3186,Z3186⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4226,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1424 91),(R Z5058 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2434,Z6796,Z2434,Z2434⟩,⟨Z3305,(R (R Z7770 u99 99) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z668,Z4380,Z668,Z668⟩,⟨(R u91 Z1585 91),(R Z5703 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6983 u99 99),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3574⟩,⟨⟨Z901,Z4542,Z901,Z901⟩,⟨(R u37 Z1973 37),(R (R Z6102 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2950 57),(R Z7146 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4708,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),(R Z6612 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3205,Z7519,Z3205,Z3205⟩⟩,⟨⟨Z331,Z4262,Z331,Z331⟩,⟨(R Z1498 u85 85),Z5127,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6857 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3333,(R Z7806 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z707,(R Z4432 u36 36),Z707,Z707⟩,⟨(R u88 Z1650 88),(R Z5782 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2784,(R Z7010 u104 104),Z2784,Z2784⟩,Z3644⟩,⟨⟨(R u91 Z967 91),(R (R Z4574 u36 36) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2112,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2112,Z2112⟩,⟨(R u121 Z2982 121),(R (R Z7204 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4152 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1358 u74 74),(R Z4766 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2358,Z6728,Z2358,Z2358⟩,⟨Z3258,(R Z7544 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨Z1516,Z5251,Z1516,Z1516⟩,⟨Z2560,Z6896,Z2560,Z2560⟩,Z3385⟩,⟨⟨Z764,Z4468,Z764,Z764⟩,⟨Z1762,Z5990,Z1762,Z1762⟩,⟨Z2841,(R (R Z7043 u10 10) u74 74),Z2841,Z2841⟩,Z3708⟩,⟨⟨(R u88 Z1032 88),Z4604,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2170,Z6254,Z2170,Z2170⟩,⟨(R Z3100 u116 116),(R (R Z7247 u10 10) u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩,(R (R Z3992 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1392 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2392,(R (R Z6754 u10 10) u74 74),Z2392,Z2392⟩,⟨(R Z3285 u56 56),(R (R Z7733 u99 99) u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4340 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1548 u86 86),(R Z5449 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u52 Z2597 52),Z6921,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3475⟩,⟨⟨(R u16 Z789 16),Z4510,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1897 101),(R Z6066 u99 99),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2930 121),Z7118,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3763⟩,⟨⟨Z1115,Z4638,Z1115,Z1115⟩,⟨(R u108 Z2258 108),Z6390,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3155,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3155,Z3155⟩,(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4094,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1245 88),(R Z4680 u56 56),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u37 Z2281 37),Z6568,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3193,(R Z7353 u99 99),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4238 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1428 91),Z5082,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2439 16),Z6837,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3309,(R (R Z7775 u99 99) u104 104),Z3309,Z3309⟩⟩,⟨⟨(R u16 Z673 16),Z4400,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1592 91),Z5736,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),(R Z6992 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3589⟩,⟨⟨Z924,Z4550,Z924,Z924⟩,⟨(R u101 Z2000 101),(R (R Z6178 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2954 57),Z7165,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4716 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,Z6654,Z2329,Z2329⟩,⟨Z3209,Z7525,Z3209,Z3209⟩⟩,⟨⟨Z349,Z4270,Z349,Z349⟩,⟨Z1502,(R Z5156 u36 36),Z1502,Z1502⟩,⟨(R u121 Z2519 121),Z6872,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3351,(R Z7811 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4444,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5843 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7015 u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3663⟩,⟨⟨(R u91 Z980 91),(R Z4582 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2138 u44 44),(R (R Z6211 u10 10) u74 74),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7209 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4162,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1379 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,Z6734,Z2368,Z2368⟩,⟨Z3263,Z7555,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z541 91),Z4302,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1524,(R Z5376 u36 36),Z1524,Z1524⟩,⟨Z2584,(R (R Z6901 u10 10) u74 74),Z2584,Z2584⟩,Z3403⟩,⟨⟨(R Z771 u80 80),(R Z4476 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1788 u36 36),Z6018,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2855,(R (R Z7048 u10 10) u74 74),Z2855,Z2855⟩,Z3718⟩,⟨⟨(R u21 Z1051 21),Z4614,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z2194 u44 44),(R Z6264 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3111 57),(R (R Z7252 u10 10) u74 74),(R u57 Z3111 57),(R u57 Z3111 57)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4198,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1396 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2403,(R (R Z6759 u10 10) u74 74),Z2403,Z2403⟩,⟨Z3292,(R Z7739 u99 99),Z3292,Z3292⟩⟩,⟨⟨Z621,(R Z4348 u86 86),Z621,Z621⟩,⟨(R u27 Z1554 27),(R (R Z5468 u36 36) u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6926,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3496⟩,⟨⟨(R u16 Z800 16),Z4518,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u101 Z1902 101),Z6077,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2935 121),(R Z7128 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3811⟩,⟨⟨(R Z1173 u24 24),Z4646,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2262 108),Z6496,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3169,(R (R Z7280 u10 10) u74 74),Z3169,Z3169⟩,(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4102,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R Z1249 u86 86) 88),Z4688,(R u88 (R Z1249 u86 86) 88),(R u88 (R Z1249 u86 86) 88)⟩,⟨(R u37 Z2294 37),(R Z6580 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3197,(R Z7371 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4246,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1447,(R Z5089 u86 86),Z1447,Z1447⟩,⟨Z2449,Z6843,Z2449,Z2449⟩,⟨Z3313,(R Z7786 u99 99),Z3313,Z3313⟩⟩,⟨⟨Z680,Z4410,Z680,Z680⟩,⟨Z1606,(R (R Z5770 u36 36) u56 56),Z1606,Z1606⟩,⟨Z2753,Z6998,Z2753,Z2753⟩,Z3619⟩,⟨⟨(R Z932 u86 86),(R Z4558 u36 36),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6190 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2974 121),(R (R Z7178 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4136,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1330 u10 10),Z4724,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2341,Z6678,Z2341,Z2341⟩,⟨Z3233,(R (R Z7531 u99 99) u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u88 Z382 88),Z4278,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1506,(R Z5183 u56 56),Z1506,Z1506⟩,⟨Z2541,Z6882,Z2541,Z2541⟩,⟨Z3372,Z7836,Z3372,Z3372⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨Z2824,Z7028,Z2824,Z2824⟩,Z3670⟩,⟨⟨Z1003,(R Z4588 u36 36),Z1003,Z1003⟩,⟨(R u108 Z2144 108),(R (R Z6222 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7214 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4172,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1383 91),(R (R Z4802 u8 8) u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2377 u102 102),(R Z6740 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3268,Z7691,Z3268,Z3268⟩⟩,⟨⟨(R u91 Z554 91),Z4310,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1532,(R Z5381 u36 36),Z1532,Z1532⟩,⟨(R Z2588 u116 116),(R (R (R Z6908 u10 10) u74 74) u99 99),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3441⟩,⟨⟨(R Z775 u80 80),Z4494,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6032,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2887,Z7058,Z2887,Z2887⟩,Z3739⟩,⟨⟨(R u21 Z1100 21),Z4622,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R u121 Z3136 121),(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩,(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨Z186,Z4208,Z186,Z186⟩,⟨(R u27 Z1400 27),(R Z4884 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2416,Z6765,Z2416,Z2416⟩,⟨Z3297,(R Z7745 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4356 u56 56) u86 86),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1564 27),(R Z5492 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2646 u99 99),(R Z6950 u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3525⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4526,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1959 37),Z6081,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2939 121),Z7135,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3817⟩,⟨⟨(R u88 Z1183 88),Z4654,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z2266 108),(R Z6533 u99 99),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3175,(R (R Z7285 u10 10) u74 74),Z3175,Z3175⟩,(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R Z1253 u86 86) 88),Z4700,(R u88 (R Z1253 u86 86) 88),(R u88 (R Z1253 u86 86) 88)⟩,⟨(R u101 Z2307 101),(R Z6596 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,Z7512,Z3201,Z3201⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4254 u86 86),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1483,(R Z5096 u86 86),Z1483,Z1483⟩,⟨(R u108 Z2462 108),(R (R Z6848 u99 99) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3317,(R Z7795 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z687 16),Z4424,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u88 Z1634 88),(R Z5776 u36 36),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7004 u99 99),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3635⟩,⟨⟨Z936,(R Z4566 u36 36),Z936,Z936⟩,⟨(R u57 Z2076 57),(R (R Z6196 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2978 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4144,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1354 u74 74),Z4732,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2351 u38 38),(R (R Z6714 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3245,(R Z7538 u99 99),Z3245,Z3245⟩⟩,⟨⟨(R Z429 u10 10),Z4286,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1512,(R Z5215 u86 86),Z1512,Z1512⟩,⟨(R u52 Z2553 52),Z6891,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3378⟩,⟨⟨(R u16 Z732 16),Z4460,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1754,Z5966,Z1754,Z1754⟩,⟨Z2834,Z7036,Z2834,Z2834⟩,Z3692⟩,⟨⟨(R u88 Z1021 88),Z4596,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u108 Z2155 108),(R (R Z6228 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z3075 u44 44),(R (R Z7242 u10 10) u74 74),(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4180,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1388 91),(R Z4826 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2383,Z6747,Z2383,Z2383⟩,⟨Z3276,(R Z7699 u99 99),Z3276,Z3276⟩⟩,⟨⟨Z565,(R Z4324 u86 86),Z565,Z565⟩,⟨Z1539,(R (R Z5433 u36 36) u86 86),Z1539,Z1539⟩,⟨Z2592,(R (R Z6914 u10 10) u74 74),Z2592,Z2592⟩,Z3449⟩,⟨⟨(R u16 Z781 16),Z4502,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6048,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7086 u99 99),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3749⟩,⟨⟨(R u21 Z1104 21),Z4630,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z2253 108),(R Z6370 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z7263 u10 10) u74 74) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z191,(R Z4216 u36 36),Z191,Z191⟩,⟨(R u27 Z1404 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,Z6774,Z2427,Z2427⟩,⟨Z3301,Z7756,Z3301,Z3301⟩⟩,⟨⟨Z647,(R Z4364 u86 86),Z647,Z647⟩,⟨(R u27 Z1571 27),Z5587,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2662 52),Z6956,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3566⟩,⟨⟨Z883,Z4534,Z883,Z883⟩,⟨(R u37 Z1969 37),Z6094,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2945 121),(R Z7140 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3823⟩,⟨⟨(R Z1200 u85 85),Z4662,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2270 108),Z6545,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3181,Z7309,Z3181,Z3181⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1236 88),Z4672,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2275 108),Z6561,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3187,(R Z7344 u99 99),Z3187,Z3187⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4228,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1425 91),Z5061,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,Z6800,Z2435,Z2435⟩,⟨Z3306,(R (R Z7771 u99 99) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z669,(R Z4384 u36 36),Z669,Z669⟩,⟨(R u91 Z1586 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6986,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3575⟩,⟨⟨Z906,Z4544,Z906,Z906⟩,⟨(R u37 Z1974 37),Z6116,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2951 57),Z7158,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4710 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),(R Z6618 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3206,Z7520,Z3206,Z3206⟩⟩,⟨⟨Z334,Z4264,Z334,Z334⟩,⟨(R Z1499 u85 85),(R Z5128 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2490 57),(R Z6860 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3337,(R Z7807 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z717,Z4436,Z717,Z717⟩,⟨(R Z1655 u80 80),(R (R Z5783 u36 36) u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2790,(R Z7011 u104 104),Z2790,Z2790⟩,Z3645⟩,⟨⟨(R u91 Z971 91),(R (R Z4576 u36 36) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2117,Z2117⟩,⟨Z2998,(R (R Z7205 u10 10) u74 74),Z2998,Z2998⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4154,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1372 27),(R (R Z4769 u8 8) u86 86),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2361,Z6729,Z2361,Z2361⟩,⟨Z3259,(R Z7545 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u27 Z518 27),Z4296,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1517,(R Z5276 u36 36),Z1517,Z1517⟩,⟨Z2573,Z6898,Z2573,Z2573⟩,Z3386⟩,⟨⟨Z765,Z4470,Z765,Z765⟩,⟨(R Z1763 u102 102),(R Z5994 u99 99),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2849,(R (R (R Z7044 u10 10) u74 74) u99 99),Z2849,Z2849⟩,Z3713⟩,⟨⟨(R u21 Z1043 21),(R Z4606 u56 56),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2181,Z6256,Z2181,Z2181⟩,⟨Z3105,(R (R (R Z7248 u10 10) u74 74) u99 99),Z3105,Z3105⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4190,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u91 Z1393 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2394,(R (R (R Z6755 u10 10) u74 74) u99 99),Z2394,Z2394⟩,⟨(R Z3288 u56 56),(R Z7735 u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4342 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1549,(R (R Z5454 u36 36) u86 86),Z1549,Z1549⟩,⟨(R u52 Z2600 52),Z6922,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3489⟩,⟨⟨(R u16 Z790 16),Z4512,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 Z1898 101),(R Z6068 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2931 121),(R Z7119 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3795⟩,⟨⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u108 Z2259 108),Z6392,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3158,Z3158⟩,(R Z4042 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4096,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1246 88),Z4682,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u37 Z2284 37),(R (R Z6570 u99 99) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3194,Z7357,Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4240 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1429 91),Z5083,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2443,(R Z6839 u99 99),Z2443,Z2443⟩,⟨Z3310,(R Z7782 u99 99),Z3310,Z3310⟩⟩,⟨⟨(R u16 Z674 16),Z4402,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1596 91),(R Z5760 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),(R Z6993 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3603⟩,⟨⟨Z925,Z4552,Z925,Z925⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6179 u10 10) u74 74),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2955 57),Z7171,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4130 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4718 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2330,Z6656,Z2330,Z2330⟩,⟨Z3210,Z7526,Z3210,Z3210⟩⟩,⟨⟨Z350,Z4272,Z350,Z350⟩,⟨Z1503,Z5176,Z1503,Z1503⟩,⟨(R u121 Z2525 121),Z6873,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3352,(R Z7815 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u80 80),Z4446,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5847 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7022,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3665⟩,⟨⟨Z985,(R Z4584 u36 36),Z985,Z985⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6214 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7210 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4164,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1380 91),(R Z4792 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,Z6737,Z2371,Z2371⟩,⟨Z3264,Z7558,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z544 91),Z4304,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1527,(R Z5377 u36 36),Z1527,Z1527⟩,⟨Z2585,(R (R Z6903 u10 10) u74 74),Z2585,Z2585⟩,Z3432⟩,⟨⟨(R Z772 u80 80),Z4482,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1789 u36 36),Z6022,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2856,(R (R Z7050 u10 10) u74 74),Z2856,Z2856⟩,Z3722⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4616,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z2197 108),Z6270,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3112 57),(R (R Z7254 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨Z174,Z4202,Z174,Z174⟩,⟨(R u27 Z1397 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2406,(R (R Z6761 u10 10) u74 74),Z2406,Z2406⟩,⟨Z3293,(R Z7740 u99 99),Z3293,Z3293⟩⟩,⟨⟨Z622,(R Z4350 u86 86),Z622,Z622⟩,⟨(R u27 Z1558 27),(R (R Z5472 u36 36) u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2642 u116 116),Z6929,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3517⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4520,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1903 101),Z6078,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2936 121),(R Z7129 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3813⟩,⟨⟨(R u88 Z1180 88),Z4648,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2263 108),(R Z6500 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3172,(R (R Z7281 u10 10) u74 74),Z3172,Z3172⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4104,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u88 (R Z1250 u86 86) 88),Z4690,(R u88 (R Z1250 u86 86) 88),(R u88 (R Z1250 u86 86) 88)⟩,⟨(R u37 Z2296 37),(R Z6582 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3198,(R Z7372 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4248,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u21 Z1455 21),(R Z5090 u86 86),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u16 Z2450 16),Z6845,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3314,(R Z7788 u99 99),Z3314,Z3314⟩⟩,⟨⟨Z681,Z4412,Z681,Z681⟩,⟨(R u16 Z1616 16),(R Z5773 u36 36),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2760,Z6999,Z2760,Z2760⟩,Z3620⟩,⟨⟨Z933,(R Z4560 u36 36),Z933,Z933⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6191 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2975 121),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4138,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1331 u10 10),Z4726,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2342,Z6702,Z2342,Z2342⟩,⟨Z3234,(R Z7533 u99 99),Z3234,Z3234⟩⟩,⟨⟨(R u88 Z385 88),Z4280,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1507,Z5184,Z1507,Z1507⟩,⟨(R u52 Z2544 52),Z6883,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3373,Z7841,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z726 16),(R Z4454 u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5962 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2827 u56 56),Z7029,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3689⟩,⟨⟨(R u52 Z1005 52),Z4590,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z2145 108),(R (R Z6223 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7238 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4174 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1384 91),(R (R (R Z4803 u8 8) u36 36) u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2379 u102 102),Z6742,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3270,Z7694,Z3270,Z3270⟩⟩,⟨⟨(R u91 Z557 91),Z4312,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1533,(R Z5424 u86 86),Z1533,Z1533⟩,⟨(R Z2589 u116 116),(R (R (R Z6909 u10 10) u74 74) u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3443⟩,⟨⟨Z776,Z4496,Z776,Z776⟩,⟨(R u37 Z1879 37),(R (R Z6034 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u88 Z2889 88),(R Z7060 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3742⟩,⟨⟨(R u21 Z1101 21),Z4624,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2222 u99 99),Z6364,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z3137 121),(R (R (R Z7259 u10 10) u74 74) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩,(R Z4022 u8 8)⟩⟩,⟨⟨⟨Z188,Z4210,Z188,Z188⟩,⟨(R u27 Z1401 27),(R Z4886 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2417,Z6769,Z2417,Z2417⟩,⟨Z3298,(R Z7746 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R Z642 u5 5),(R Z4358 u86 86),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1565 27),(R (R Z5499 u56 56) u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2649 52),(R Z6951 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3539⟩,⟨⟨(R u65 Z859 65),Z4528,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1960 37),Z6084,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2940 121),Z7136,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3818⟩,⟨⟨(R u88 Z1184 88),Z4656,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z2267 108),(R Z6534 u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3178,(R (R Z7286 u10 10) u74 74),Z3178,Z3178⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,Z4702,Z1254,Z1254⟩,⟨(R u101 Z2310 101),(R Z6598 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3202,(R Z7513 u99 99),Z3202,Z3202⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4256 u86 86),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1494 u85 85),(R Z5099 u86 86),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2464,(R Z6850 u99 99),Z2464,Z2464⟩,⟨Z3322,(R Z7796 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z691,Z4426,Z691,Z691⟩,⟨(R u88 Z1641 88),(R Z5778 u36 36),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7006 u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3639⟩,⟨⟨(R u27 Z941 27),(R Z4568 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2100 121),(R (R (R Z6198 u10 10) u74 74) u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,(R Z4752 u8 8),Z1355,Z1355⟩,⟨(R Z2353 u38 38),Z6717,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3246,(R Z7540 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z447 65),Z4288,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1513,(R (R Z5218 u56 56) u86 86),Z1513,Z1513⟩,⟨(R u52 Z2554 52),(R Z6892 u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3380⟩,⟨⟨(R u16 Z733 16),Z4462,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1759 u102 102),Z5968,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2837,(R (R Z7037 u10 10) u74 74),Z2837,Z2837⟩,Z3694⟩,⟨⟨(R u88 Z1026 88),Z4598,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u108 Z2157 108),(R (R Z6230 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3090 108),(R (R Z7243 u10 10) u74 74),(R u108 Z3090 108),(R u108 Z3090 108)⟩,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4182,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1389 91),(R Z4827 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2386,(R (R Z6748 u10 10) u74 74),Z2386,Z2386⟩,⟨Z3277,(R Z7703 u99 99),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z570 16),(R Z4326 u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1542,(R Z5438 u86 86),Z1542,Z1542⟩,⟨(R Z2593 u116 116),(R (R Z6915 u10 10) u74 74),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3469⟩,⟨⟨(R u16 Z783 16),Z4504,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1894 101),Z6058,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2915 57),(R Z7087 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3750⟩,⟨⟨(R u21 Z1105 21),Z4632,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2254 108),(R Z6372 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7264 u10 10) u74 74) u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R (R Z4034 u8 8) u56 56)⟩⟩,⟨⟨⟨Z192,Z4218,Z192,Z192⟩,⟨(R u91 Z1421 91),(R Z4897 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2429,Z6777,Z2429,Z2429⟩,⟨Z3302,Z7757,Z3302,Z3302⟩⟩,⟨⟨Z657,(R Z4366 u86 86),Z657,Z657⟩,⟨(R u27 Z1572 27),(R Z5594 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6957,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3569⟩,⟨⟨Z894,Z4536,Z894,Z894⟩,⟨(R u37 Z1970 37),Z6096,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2946,(R Z7142 u99 99),Z2946,Z2946⟩,Z3824⟩,⟨⟨(R u88 Z1232 88),Z4664,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2271 108),Z6546,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3182,Z7310,Z3182,Z3182⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4090,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1237 88),Z4674,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2276,Z6562,Z2276,Z2276⟩,⟨Z3188,Z7347,Z3188,Z3188⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨(R u91 Z1426 91),Z5066,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,Z6803,Z2437,Z2437⟩,⟨Z3307,(R (R Z7773 u99 99) u104 104),Z3307,Z3307⟩⟩,⟨⟨Z670,Z4390,Z670,Z670⟩,⟨(R u91 Z1590 91),(R Z5716 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6989,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3578⟩,⟨⟨Z908,Z4546,Z908,Z908⟩,⟨(R u101 Z1998 101),Z6152,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2952 57),Z7160,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4712 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6620 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3207,(R Z7522 u99 99),Z3207,Z3207⟩⟩,⟨⟨Z347,Z4266,Z347,Z347⟩,⟨Z1500,Z5141,Z1500,Z1500⟩,⟨(R u57 Z2493 57),Z6869,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3339,(R Z7809 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4438,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1659,(R (R Z5785 u36 36) u56 56),Z1659,Z1659⟩,⟨(R Z2800 u102 102),(R Z7013 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3651⟩,⟨⟨(R u91 Z977 91),(R Z4578 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2122,(R (R Z6209 u10 10) u74 74),Z2122,Z2122⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7206 u10 10) u74 74) u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1377 27),(R Z4770 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,(R (R Z6731 u10 10) u74 74),Z2362,Z2362⟩,⟨Z3260,Z7552,Z3260,Z3260⟩⟩,⟨⟨(R u27 Z522 27),(R Z4298 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1518,(R Z5320 u86 86),Z1518,Z1518⟩,⟨Z2574,Z6899,Z2574,Z2574⟩,Z3388⟩,⟨⟨Z768,Z4472,Z768,Z768⟩,⟨(R Z1786 u36 36),Z6006,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2853,(R (R (R Z7045 u10 10) u74 74) u104 104),Z2853,Z2853⟩,Z3715⟩,⟨⟨(R u21 Z1044 21),(R Z4608 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2188,(R Z6258 u99 99),Z2188,Z2188⟩,⟨(R u57 Z3106 57),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z141,Z4192,Z141,Z141⟩,⟨Z1394,(R (R Z4862 u8 8) u36 36),Z1394,Z1394⟩,⟨Z2395,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2395,Z2395⟩,⟨(R Z3289 u56 56),(R Z7736 u99 99),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4344 u86 86),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R Z1551 u86 86),(R Z5457 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u52 Z2601 52),(R Z6923 u99 99),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3491⟩,⟨⟨(R u16 Z793 16),(R Z4514 u36 36),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 Z1899 101),(R Z6070 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2932 121),Z7122,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3799⟩,⟨⟨(R u21 Z1160 21),Z4642,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2260 108),Z6396,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3160,(R (R (R Z7271 u10 10) u74 74) u104 104),Z3160,Z3160⟩,(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4098,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1247 88),Z4684,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u37 Z2285 37),(R (R Z6572 u99 99) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3195,(R (R Z7362 u99 99) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4242,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1430 91),(R Z5084 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u16 Z2444 16),(R Z6840 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3311,(R Z7784 u99 99),Z3311,Z3311⟩⟩,⟨⟨(R u16 Z675 16),(R Z4406 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1597 91),(R Z5767 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),Z6995,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩,⟨⟨(R Z930 u86 86),(R Z4554 u36 36),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6180 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2956 57),(R (R Z7174 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4132 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R Z4720 u56 56),Z1307,Z1307⟩,⟨Z2335,Z6668,Z2335,Z2335⟩,⟨Z3211,Z7528,Z3211,Z3211⟩⟩,⟨⟨Z352,(R Z4274 u36 36),Z352,Z352⟩,⟨Z1504,Z5178,Z1504,Z1504⟩,⟨(R u121 Z2529 121),Z6875,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,(R Z7816 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z722 u74 74),Z4448,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5848 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7024,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3666⟩,⟨⟨Z989,(R Z4586 u36 36),Z989,Z989⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6216 u10 10) u74 74),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7212 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4166,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1381 91),(R (R Z4800 u8 8) u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z6738,Z2374,Z2374⟩,⟨Z3265,Z7564,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z546 91),Z4306,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1529,(R (R Z5378 u36 36) u56 56),Z1529,Z1529⟩,⟨Z2586,(R (R Z6906 u10 10) u74 74),Z2586,Z2586⟩,Z3433⟩,⟨⟨(R Z773 u80 80),Z4486,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1791,Z6026,Z1791,Z1791⟩,⟨Z2857,(R (R Z7051 u10 10) u74 74),Z2857,Z2857⟩,Z3724⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4618,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z2200 108),Z6276,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z3118 57),(R (R Z7255 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z184,Z4206,Z184,Z184⟩,⟨(R u27 Z1398 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2411,(R (R Z6762 u10 10) u74 74),Z2411,Z2411⟩,⟨Z3294,(R Z7742 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z628,(R Z4352 u86 86),Z628,Z628⟩,⟨(R u27 Z1559 27),(R Z5488 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6948,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3519⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4522,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6079,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u121 Z2937 121),Z7131,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3814⟩,⟨⟨(R u88 Z1181 88),Z4650,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2264 108),Z6512,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3173,(R (R Z7282 u10 10) u74 74),Z3173,Z3173⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4106 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R Z1251 u86 86) 88),Z4692,(R u88 (R Z1251 u86 86) 88),(R u88 (R Z1251 u86 86) 88)⟩,⟨Z2299,(R Z6584 u99 99),Z2299,Z2299⟩,⟨Z3199,(R Z7374 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4250,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u21 Z1461 21),(R Z5091 u86 86),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u16 Z2451 16),Z6846,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3315,(R Z7789 u99 99),Z3315,Z3315⟩⟩,⟨⟨(R u16 Z685 16),Z4414,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u16 Z1622 16),(R Z5774 u36 36),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2771,(R (R Z7001 u99 99) u104 104),Z2771,Z2771⟩,Z3632⟩,⟨⟨(R Z934 u86 86),(R Z4562 u36 36),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u57 Z2067 57),(R (R Z6192 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4140,Z35,Z35⟩,⟨Z1344,Z4728,Z1344,Z1344⟩,⟨Z2345,Z6704,Z2345,Z2345⟩,⟨Z3239,(R Z7534 u99 99),Z3239,Z3239⟩⟩,⟨⟨(R u88 Z391 88),Z4282,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1508,(R Z5187 u56 56),Z1508,Z1508⟩,⟨Z2548,(R (R Z6884 u10 10) u74 74),Z2548,Z2548⟩,⟨Z3375,Z7848,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z728 16),(R Z4456 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5963 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2829 u56 56),Z7030,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3690⟩,⟨⟨(R u88 Z1016 88),Z4592,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2148,(R (R Z6224 u10 10) u74 74),Z2148,Z2148⟩,⟨Z3052,(R (R (R Z7239 u10 10) u74 74) u99 99),Z3052,Z3052⟩,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4176 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1385 91),(R (R Z4806 u8 8) u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2380 u102 102),Z6745,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3271,Z7695,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z558 91),(R Z4318 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1536,(R Z5431 u86 86),Z1536,Z1536⟩,⟨(R Z2590 u116 116),(R (R Z6911 u10 10) u74 74),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3446⟩,⟨⟨(R u16 Z778 16),(R Z4498 u56 56),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 Z1880 37),(R (R Z6036 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u88 Z2894 88),Z7084,(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z3743⟩,⟨⟨(R u21 Z1102 21),Z4626,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2251 108),(R Z6366 u99 99),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3138 121),(R (R (R Z7260 u10 10) u74 74) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z189,Z4212,Z189,Z189⟩,⟨(R u27 Z1402 27),(R Z4888 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,(R Z6770 u99 99),Z2418,Z2418⟩,⟨Z3299,(R Z7747 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R Z643 u5 5),(R Z4360 u86 86),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1566 27),(R Z5550 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2651 52),Z6953,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3563⟩,⟨⟨(R u65 Z866 65),Z4530,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1961 37),Z6090,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2941 121),(R (R Z7137 u99 99) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3820⟩,⟨⟨Z1193,(R Z4658 u56 56),Z1193,Z1193⟩,⟨(R u108 Z2268 108),(R Z6536 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3179,(R (R Z7290 u10 10) u74 74),Z3179,Z3179⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4704,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),(R Z6600 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3203,(R Z7514 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4258,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1495 u85 85),Z5115,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2467 108),(R Z6851 u99 99),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3326,(R Z7803 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z705,Z4428,Z705,Z705⟩,⟨(R u88 Z1643 88),(R (R Z5779 u36 36) u56 56),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2778 u38 38),(R Z7007 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3641⟩,⟨⟨(R u27 Z945 27),(R Z4570 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2102 121),(R (R (R Z6200 u10 10) u74 74) u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2980 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1356 u74 74),(R (R Z4753 u8 8) u86 86),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2355 u38 38),Z6720,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3251,(R Z7541 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u65 Z450 65),Z4290,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1514,Z5228,Z1514,Z1514⟩,⟨(R u52 Z2555 52),(R Z6893 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3382⟩,⟨⟨Z739,Z4464,Z739,Z739⟩,⟨(R Z1760 u102 102),Z5986,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2839,(R (R Z7039 u10 10) u74 74),Z2839,Z2839⟩,Z3696⟩,⟨⟨(R u88 Z1027 88),Z4600,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2160,(R (R Z6232 u10 10) u74 74),Z2160,Z2160⟩,⟨(R u108 Z3094 108),(R (R Z7245 u10 10) u74 74),(R u108 Z3094 108),(R u108 Z3094 108)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4184,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1390 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2388,(R (R Z6750 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3280,Z7718,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z582 16),(R Z4328 u86 86),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1545,(R Z5443 u86 86),Z1545,Z1545⟩,⟨Z2594,(R (R Z6916 u10 10) u74 74),Z2594,Z2594⟩,Z3470⟩,⟨⟨(R u16 Z784 16),Z4506,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1895 101),Z6060,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2924 57),Z7089,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3752⟩,⟨⟨Z1112,(R Z4634 u56 56),Z1112,Z1112⟩,⟨(R u108 Z2255 108),Z6380,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3149 121),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z193,Z4222,Z193,Z193⟩,⟨(R u91 Z1422 91),Z4988,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2430,Z6778,Z2430,Z2430⟩,⟨Z3303,Z7761,Z3303,Z3303⟩⟩,⟨⟨Z665,(R Z4368 u86 86),Z665,Z665⟩,⟨(R u91 Z1580 91),(R Z5616 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2700,Z6958,Z2700,Z2700⟩,Z3570⟩,⟨⟨Z896,(R Z4538 u56 56),Z896,Z896⟩,⟨(R u37 Z1971 37),Z6098,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2947 57),(R Z7143 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3825⟩,⟨⟨(R u88 Z1233 88),Z4666,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u108 Z2272 108),Z6550,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3183,(R Z7311 u99 99),Z3183,Z3183⟩,(R Z4082 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4092,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1244 88),Z4676,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u37 Z2278 37),Z6564,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3192,Z7350,Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4234,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1427 91),(R Z5073 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R Z6830 u99 99),Z2438,Z2438⟩,⟨Z3308,(R (R Z7774 u99 99) u104 104),Z3308,Z3308⟩⟩,⟨⟨Z671,Z4396,Z671,Z671⟩,⟨(R u91 Z1591 91),(R Z5734 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2729 101),Z6990,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3579⟩,⟨⟨Z913,Z4548,Z913,Z913⟩,⟨(R u101 Z1999 101),(R (R Z6170 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2953 57),Z7162,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4124,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4714 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),(R Z6624 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3208,(R Z7523 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z348,Z4268,Z348,Z348⟩,⟨Z1501,(R (R Z5153 u36 36) u56 56),Z1501,Z1501⟩,⟨(R u121 Z2516 121),Z6871,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3341,(R Z7810 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4442,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5788 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7014 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3661⟩,⟨⟨(R u91 Z979 91),(R Z4580 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2134,(R (R Z6210 u10 10) u74 74),Z2134,Z2134⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1378 91),(R Z4772 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,Z6732,Z2367,Z2367⟩,⟨Z3262,Z7554,Z3262,Z3262⟩⟩,⟨⟨(R u27 Z531 27),(R Z4300 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1519,Z5341,Z1519,Z1519⟩,⟨Z2577,Z6900,Z2577,Z2577⟩,Z3390⟩,⟨⟨Z770,(R Z4474 u36 36),Z770,Z770⟩,⟨(R Z1787 u36 36),Z6010,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2854,(R (R Z7047 u10 10) u74 74),Z2854,Z2854⟩,Z3716⟩,⟨⟨(R u21 Z1046 21),Z4612,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z2193 u44 44),(R Z6260 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3110 57),(R (R Z7251 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4194 u86 86),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),(R (R Z4863 u8 8) u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R (R Z6758 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3291,(R Z7738 u99 99),Z3291,Z3291⟩⟩,⟨⟨Z618,(R Z4346 u86 86),Z618,Z618⟩,⟨(R Z1552 u86 86),(R Z5459 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u52 Z2604 52),(R Z6924 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3495⟩,⟨⟨(R u16 Z796 16),(R Z4516 u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1901 101),(R Z6072 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2934 121),Z7126,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3810⟩,⟨⟨(R u21 Z1164 21),Z4644,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2261 108),Z6494,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3161,(R (R Z7278 u10 10) u74 74),Z3161,Z3161⟩,(R Z4046 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4100,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R Z1248 u86 86) 88),Z4686,(R u88 (R Z1248 u86 86) 88),(R u88 (R Z1248 u86 86) 88)⟩,⟨(R u37 Z2291 37),(R Z6578 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3196,(R Z7364 u99 99),Z3196,Z3196⟩⟩,⟨⟨(R Z295 u102 102),Z4244,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1446,Z5085,Z1446,Z1446⟩,⟨(R u16 Z2445 16),Z6842,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3312,(R Z7785 u99 99),Z3312,Z3312⟩⟩,⟨⟨Z679,(R Z4408 u56 56),Z679,Z679⟩,⟨(R u91 Z1598 91),(R Z5769 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),Z6996,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3616⟩,⟨⟨(R Z931 u86 86),(R Z4556 u36 36),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6189 u10 10) u74 74),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1329,Z4722,Z1329,Z1329⟩,⟨Z2336,Z6672,Z2336,Z2336⟩,⟨Z3219,Z7529,Z3219,Z3219⟩⟩,⟨⟨Z380,(R Z4276 u36 36),Z380,Z380⟩,⟨Z1505,Z5180,Z1505,Z1505⟩,⟨Z2537,Z6877,Z2537,Z2537⟩,⟨Z3359,(R Z7817 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4450,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5849 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2806,Z7026,Z2806,Z2806⟩,Z3668⟩,⟨⟨(R u52 Z999 52),(R Z4587 u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6221 u10 10) u74 74),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7213 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z88,Z4170,Z88,Z88⟩,⟨(R u91 Z1382 91),(R (R Z4801 u8 8) u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2376 u102 102),(R Z6739 u99 99),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3267,(R Z7688 u99 99),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z550 91),Z4308,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1530,(R Z5379 u36 36),Z1530,Z1530⟩,⟨Z2587,(R (R Z6907 u10 10) u74 74),Z2587,Z2587⟩,Z3437⟩,⟨⟨(R Z774 u80 80),Z4488,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u108 Z1859 108),Z6030,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2858,(R (R Z7052 u10 10) u74 74),Z2858,Z2858⟩,Z3735⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4620,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2203 108),Z6282,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3132 121),(R (R Z7256 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R (R Z4010 u8 8) u36 36)⟩⟩,⟨⟨⟨Z185,Z4207,Z185,Z185⟩,⟨(R u27 Z1399 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,(R (R Z6763 u10 10) u74 74),Z2414,Z2414⟩,⟨Z3295,(R Z7743 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4354 u56 56) u86 86),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1560 27),(R Z5491 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6949,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3524⟩,⟨⟨Z830,Z4524,Z830,Z830⟩,⟨Z1958,Z6080,Z1958,Z1958⟩,⟨(R u121 Z2938 121),Z7134,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3816⟩,⟨⟨(R u88 Z1182 88),Z4652,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z2265 108),Z6516,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3174,(R (R Z7284 u10 10) u74 74),Z3174,Z3174⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1252 88),(R Z4696 u56 56),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u101 Z2304 101),(R Z6590 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3200,(R Z7376 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨Z1470,(R (R Z5092 u36 36) u86 86),Z1470,Z1470⟩,⟨(R u16 Z2455 16),Z6847,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3316,(R Z7790 u99 99),Z3316,Z3316⟩⟩,⟨⟨(R u16 Z686 16),Z4416,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R Z1628 u24 24),(R (R Z5775 u36 36) u56 56),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7003 u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3633⟩,⟨⟨(R Z935 u86 86),(R Z4564 u36 36),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u57 Z2070 57),(R (R Z6194 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2977 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4142,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1351,Z4730,Z1351,Z1351⟩,⟨Z2348,Z6713,Z2348,Z2348⟩,⟨Z3240,(R Z7536 u99 99),Z3240,Z3240⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4284,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1511,(R Z5210 u86 86),Z1511,Z1511⟩,⟨(R u52 Z2552 52),Z6887,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3376⟩,⟨⟨(R u16 Z729 16),Z4458,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5964 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2830 u56 56),Z7034,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3691⟩,⟨⟨Z1018,Z4594,Z1018,Z1018⟩,⟨(R u108 Z2154 108),(R (R Z6226 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u52 Z3070 52),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u52 Z3070 52),(R u52 Z3070 52)⟩,(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4178,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1387 91),(R Z4819 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z6746,Z2382,Z2382⟩,⟨Z3274,Z7696,Z3274,Z3274⟩⟩,⟨⟨Z560,(R Z4320 u86 86),Z560,Z560⟩,⟨Z1538,(R Z5432 u86 86),Z1538,Z1538⟩,⟨(R Z2591 u116 116),(R (R Z6912 u10 10) u74 74),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3447⟩,⟨⟨(R u16 Z780 16),(R Z4500 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u37 Z1885 37),Z6046,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u88 Z2900 88),Z7085,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3746⟩,⟨⟨(R u21 Z1103 21),Z4628,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z2252 108),(R Z6368 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7262 u10 10) u74 74) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z190,(R Z4214 u36 36),Z190,Z190⟩,⟨(R u27 Z1403 27),(R Z4889 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,(R Z6771 u104 104),Z2424,Z2424⟩,⟨Z3300,Z7754,Z3300,Z3300⟩⟩,⟨⟨Z645,(R Z4362 u86 86),Z645,Z645⟩,⟨(R u27 Z1570 27),Z5567,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2656 52),Z6954,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3564⟩,⟨⟨(R Z878 u85 85),Z4532,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1962 37),Z6092,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2943 121),(R Z7139 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3821⟩,⟨⟨Z1194,(R Z4660 u56 56),Z1194,Z1194⟩,⟨(R u108 Z2269 108),(R Z6538 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3180,(R (R Z7291 u10 10) u74 74),Z3180,Z3180⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4706,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6606 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3204,Z7516,Z3204,Z3204⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4260,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1496,Z5116,Z1496,Z1496⟩,⟨(R u108 Z2473 108),(R Z6855 u99 99),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3331,(R Z7805 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z706,(R Z4430 u36 36),Z706,Z706⟩,⟨(R u88 Z1647 88),(R Z5780 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2781,(R Z7008 u99 99),Z2781,Z2781⟩,Z3642⟩,⟨⟨(R u27 Z954 27),(R Z4572 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2981 121),(R (R Z7187 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4150 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1357 u74 74),(R Z4763 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2356,(R Z6722 u99 99),Z2356,Z2356⟩,⟨Z3257,(R Z7543 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R Z455 u74 74),Z4292,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1515,Z5235,Z1515,Z1515⟩,⟨(R u52 Z2557 52),Z6895,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3384⟩,⟨⟨Z761,Z4466,Z761,Z761⟩,⟨(R Z1761 u102 102),Z5988,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2840,(R (R Z7042 u10 10) u74 74),Z2840,Z2840⟩,Z3707⟩,⟨⟨Z1029,Z4602,Z1029,Z1029⟩,⟨(R Z2168 u74 74),Z6238,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u108 Z3097 108),(R (R Z7246 u10 10) u74 74),(R u108 Z3097 108),(R u108 Z3097 108)⟩,(R (R Z3990 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4186,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1391 91),(R Z4838 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,(R (R Z6753 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3283,Z7721,Z3283,Z3283⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4332 u36 36) u86 86),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1547 u86 86),(R (R Z5444 u36 36) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u52 Z2595 52),Z6918,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3472⟩,⟨⟨(R u16 Z787 16),Z4508,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1896 101),Z6064,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2929 57),Z7092,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3756⟩,⟨⟨Z1114,(R Z4636 u56 56),Z1114,Z1114⟩,⟨(R u108 Z2257 108),Z6384,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3150 121),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩,(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4224,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1423 91),(R Z5020 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,Z6795,Z2432,Z2432⟩,⟨Z3304,Z7766,Z3304,Z3304⟩⟩,⟨⟨Z666,Z4378,Z666,Z666⟩,⟨(R u91 Z1584 91),(R Z5671 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2703 37),Z6982,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩,⟨⟨Z898,(R Z4540 u56 56),Z898,Z898⟩,⟨(R u37 Z1972 37),Z6100,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2949 57),(R Z7144 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3833⟩,⟨⟨(R u88 Z1234 88),Z4668,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2273 108),Z6552,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3184,(R Z7312 u104 104),Z3184,Z3184⟩,(R Z4084 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27966 ok27966)
