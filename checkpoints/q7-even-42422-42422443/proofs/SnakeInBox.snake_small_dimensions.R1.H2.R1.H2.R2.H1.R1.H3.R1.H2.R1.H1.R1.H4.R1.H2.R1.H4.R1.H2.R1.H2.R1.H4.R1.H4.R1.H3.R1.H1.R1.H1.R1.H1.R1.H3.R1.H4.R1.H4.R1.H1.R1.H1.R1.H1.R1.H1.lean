import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s26349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 1044933528968298504) (lf 128104447385737) (lf 128104447385737)) (node (lf 8120885333) (lf 990895278289027104) (lf 8120885333) (lf 8120885333)) (lf 16980598971)) (node (node (lf 9740061028098481635332) (lf 8486258964412544385052) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2023609) (lf 1112519962998456388) (lf 2023609) (lf 2023609)) (node (lf 6913040483) (lf 8707854102468317904964) (lf 6913040483) (lf 6913040483)) (lf 70926621089857)) (node (node (lf 14429642899) (lf 1026907583976079390) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 990868890009731084) (lf 139101174472891) (lf 139101174472891)) (lf 66527500738601) (lf 3522871)) (node (node (lf 999903581552459918) (lf 9150611975841031946284) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 116561454579844) (lf 7231970431693979353102) (lf 116561454579844) (lf 116561454579844)) (lf 13577380161132323242088) (lf 3482023))) (node (node (node (lf 1204359) (lf 1138800) (lf 1204359) (lf 1204359)) (node (lf 7315234853) (lf 806234502782550030) (lf 7315234853) (lf 7315234853)) (node (lf 14832853203) (lf 129753378816036) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672121417788)) (node (node (lf 1206988891270258692) (lf 7895990175650529263644) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4362543129) (lf 8781280757807751200776) (lf 4362543129) (lf 4362543129)) (lf 59930162274341) (lf 3178761)) (node (node (lf 10404369013426366930962) (lf 102265856147496) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808194401697948) (lf 8781496932788888633356) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8255299691) (lf 3260741)) (node (node (lf 55528894308389) (lf 837768494254080052) (lf 55528894308389) (lf 55528894308389)) (node (lf 876611) (lf 990876586591125530) (lf 876611) (lf 876611)) (lf 2056419) (lf 3441021))) (node (node (node (lf 9463472261) (lf 85772107743256) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1466400) (lf 1433647) (lf 1433647)) (node (lf 1567320846287667228) (lf 122058944790596) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 139104664395965)) (node (node (lf 1171593) (lf 138548935098396) (lf 1171593) (lf 1171593)) (node (lf 4094124059) (lf 90169080578056) (lf 4094124059) (lf 4094124059)) (lf 130307497435301) (lf 3326223)) (node (node (lf 51131384602653) (lf 95669054717996) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325103) (lf 9445804899425009385484) (lf 12819325103) (lf 12819325103)) (lf 13429788193594314407980) (lf 3424597)) (node (node (lf 125906229436549) (lf 9372081002112122585152) (lf 125906229436549) (lf 125906229436549)) (node (lf 6107603027) (lf 8781496940485470027802) (lf 6107603027) (lf 6107603027)) (lf 16980582645) (lf 864776899690758172))) (node (node (node (lf 4764917767) (lf 116558433779736) (lf 4764917767) (lf 4764917767)) (node (lf 1466515) (lf 14764925020) (lf 1466515) (lf 1466515)) (node (lf 12913288357382309134366) (lf 127558247841886) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 140204578824383)) (node (node (lf 14295670937) (lf 7822194193255813709854) (lf 14295670937) (lf 14295670937)) (node (lf 33539064504349) (lf 8781641045777941495816) (lf 33539064504349) (lf 33539064504349)) (lf 131407143526599) (lf 3375401)) (node (node (lf 52229017165839) (lf 9150449846254446313516) (lf 52229017165839) (lf 52229017165839)) (node (lf 140750441922744) (lf 1071934784021987342) (lf 140750441922744) (lf 140750441922744)) (lf 69826438291503) (lf 3514795)) (node (node (lf 15503515811) (lf 139654620758136) (lf 15503515811) (lf 15503515811)) (node (lf 14832804051) (lf 8707908122574102265882) (lf 14832804051) (lf 14832804051)) (lf 2023655) (lf 1026907585788018718)))) (node (node (node (node (lf 286727) (lf 13087801408) (lf 286727) (lf 286727)) (node (lf 1044928033423917192) (lf 135799081533452) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 189124053745748) (lf 1044942872669356064) (lf 189124053745748) (lf 189124053745748)) (lf 16846250171)) (node (node (lf 11342520455) (lf 9371702679952213475356) (lf 11342520455) (lf 11342520455)) (node (lf 1564839) (lf 1112516666074136668) (lf 1564839) (lf 1564839)) (node (lf 15369789603) (lf 9445804930211334963268) (lf 15369789603) (lf 15369789603)) (lf 141304358969537)) (node (node (lf 7895918115861830975622) (lf 9372080983420424912926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557138605) (lf 8781388846397831544844) (lf 106115557138605) (lf 106115557138605)) (lf 136904835916005) (lf 3506491)) (node (node (lf 1297054836638056472) (lf 1144008871808729132) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1630279) (lf 7305793436785970806798) (lf 1630279) (lf 1630279)) (lf 1007733) (lf 3252619))) (node (node (node (lf 1335435) (lf 16912572540) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 882803942785318926) (lf 33538124849165) (lf 33538124849165)) (node (lf 16846151899) (lf 8781641061171104284708) (lf 16846151899) (lf 16846151899)) (lf 141304224768221)) (node (node (lf 774704907278172292) (lf 9150368772665060474908) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120639513) (lf 8781289765007005958152) (lf 8120639513) (lf 8120639513)) (lf 128108474425509) (lf 3293449)) (node (node (lf 8043618172539944263818) (lf 125355600674856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 8781532961585907662860) (lf 1564735) (lf 1564735)) (lf 15906726115) (lf 3211591)) (node (node (lf 95119098552483) (lf 138550948364346) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925315) (lf 103364428267546) (lf 1925315) (lf 1925315)) (lf 1859763) (lf 3383707))) (node (node (node (lf 1155205) (lf 9150296712871999160344) (lf 1155205) (lf 1155205)) (node (lf 131404458745999) (lf 12013830180) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766869) (lf 140750642741316) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345000124)) (node (node (lf 10109185075051814371347) (lf 9150620974244193681436) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 138001528627387) (lf 108860778528776) (lf 138001528627387) (lf 138001528627387)) (lf 8707908163813707907236) (lf 3277083)) (node (node (lf 14832345243) (lf 6862999537914772619308) (lf 14832345243) (lf 14832345243)) (node (lf 17114325167) (lf 7231817309306648477710) (lf 17114325167) (lf 17114325167)) (lf 139104127639725) (lf 3178845)) (node (node (lf 8412526037914533249156) (lf 14362214486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698602707) (lf 8560172040397571784730) (lf 14698602707) (lf 14698602707)) (lf 16980549861) (lf 1116978478823964700))) (node (node (node (lf 11208302727) (lf 139648178307096) (lf 11208302727) (lf 11208302727)) (node (lf 11363716797751741530148) (lf 15570722920) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 17114587351) (lf 129757942218856) (lf 17114587351) (lf 17114587351)) (lf 9445881518900173848766)) (node (node (lf 954862087250788484) (lf 9371720695450234617886) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 68723570860061) (lf 9445804897225986129928) (lf 68723570860061) (lf 68723570860061)) (lf 9076843046387410583718) (lf 3260715)) (node (node (lf 86441664369572614550798358) (lf 136350985551916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 680003) (lf 7305649321597894688782) (lf 680003) (lf 680003)) (lf 131407411994799) (lf 3178861)) (node (node (lf 1384489) (lf 9298276022413756923988) (lf 1384489) (lf 1384489)) (node (lf 16443482325) (lf 1044925280483049504) (lf 16443482325) (lf 16443482325)) (lf 113643749955258445950943288) (lf 1144001176099864606)))) (node (node (node (node (lf 548899) (lf 1116998270033264704) (lf 548899) (lf 548899)) (node (lf 1342104577880981538) (lf 16577036300) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 189124053729304) (lf 1071977664975962144) (lf 189124053729304) (lf 189124053729304)) (lf 68727732019293)) (node (node (lf 756688309476966532) (lf 94568469331996) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2023591) (lf 1112519964743286878) (lf 2023591) (lf 2023591)) (node (lf 8634112179769926238370) (lf 8707908158857985982556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 17249050817)) (node (node (lf 12416393353) (lf 8412490009113151242280) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472877) (lf 120955675049996) (lf 139101174472877) (lf 139101174472877)) (lf 136355080093924) (lf 3375425)) (node (node (lf 1335331) (lf 7822284274044454305838) (lf 1335331) (lf 1335331)) (node (lf 127008023044231) (lf 8117459183229922230286) (lf 127008023044231) (lf 127008023044231)) (lf 2056437) (lf 3449251))) (node (node (node (lf 1597603) (lf 1135023667417153620) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 999897533097164814) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224371956933029675162) (lf 120958896275516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 1216014783430647814) (lf 7084387479601361141788) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16711622837) (lf 7305604282303086018568) (lf 16711622837) (lf 16711622837)) (lf 134706081112293) (lf 3244301)) (node (node (lf 18143888236557) (lf 138549740404776) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341791) (lf 8781541968785162420236) (lf 4228341791) (lf 4228341791)) (lf 1126030764565946594) (lf 3342663)) (node (node (lf 125906229436579) (lf 12885819456) (lf 125906229436579) (lf 125906229436579)) (node (lf 128657491771530) (lf 122056126218266) (lf 128657491771530) (lf 128657491771530)) (lf 8121131109) (lf 711652313336627224))) (node (node (node (lf 1613957) (lf 7822194189957278826520) (lf 1613957) (lf 1613957)) (node (lf 130854635823246) (lf 13153894451) (lf 130854635823246) (lf 130854635823246)) (node (lf 139103053717661) (lf 129755660517446) (lf 139103053717661) (lf 139103053717661)) (lf 2089087)) (node (node (lf 10403111059) (lf 1144000075715706908) (lf 10403111059) (lf 10403111059)) (node (lf 1126003273486450842) (lf 129751499767816) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1892455) (lf 3178785)) (node (node (lf 14832345229) (lf 7822257251347178405932) (lf 14832345229) (lf 14832345229)) (node (lf 35738356260897) (lf 738668406630514702) (lf 35738356260897) (lf 35738356260897)) (lf 138554371817644) (lf 3293533)) (node (node (lf 3154452519) (lf 15301738596) (lf 3154452519) (lf 3154452519)) (node (lf 1744981) (lf 8781541976481743814682) (lf 1744981) (lf 1744981)) (lf 16443547829) (lf 774706006654812190))) (node (node (node (lf 13355835527) (lf 6862900449926877265948) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460773) (lf 15973376110) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610245099679) (lf 140753327095916) (lf 122610245099679) (lf 122610245099679)) (lf 70927023841393)) (node (node (lf 2080563219) (lf 117658348077086) (lf 2080563219) (lf 2080563219)) (node (lf 35738221912093) (lf 6936669403027247153164) (lf 35738221912093) (lf 35738221912093)) (lf 62129454243941) (lf 3375413)) (node (node (lf 105014032031887) (lf 8486457131592242069548) (lf 105014032031887) (lf 105014032031887)) (node (lf 1728707) (lf 107761669537806) (lf 1728707) (lf 1728707)) (lf 131407344877742) (lf 3309933)) (node (node (lf 57727112224777) (lf 9298276032309361573990) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376054855) (lf 13153894432) (lf 6376054855) (lf 6376054855)) (lf 1121531563521933496) (lf 13087637548)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (node (lf 1342130966965370914) (lf 1112519959240359948) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241869851) (lf 108862657576996) (lf 6241869851) (lf 6241869851)) (lf 68727329366109)) (node (node (lf 1155085) (lf 9371720694350722990108) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 76974940848136) (lf 3825639465) (lf 3825639465)) (lf 59930430971973) (lf 3252619)) (node (node (lf 50031738707987) (lf 9371720700947792756776) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100905971869) (lf 130851279847436) (lf 139100905971869) (lf 139100905971869)) (lf 1925227) (lf 3547567)) (node (node (lf 15235080355) (lf 9298194936729743179822) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575395639430) (lf 8781650056275731136526) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056439) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1135043454868357240) (lf 4630585349) (lf 4630585349)) (node (lf 103365704188044) (lf 12013748250) (lf 103365704188044) (lf 103365704188044)) (node (lf 1567320846287716436) (lf 130854501072956) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 141304224653501)) (node (node (lf 11745222791) (lf 125354795368476) (lf 11745222791) (lf 11745222791)) (node (lf 12416524441) (lf 891787497707929608) (lf 12416524441) (lf 12416524441)) (lf 134705812644005) (lf 3162383)) (node (node (lf 51129237069837) (lf 9298194933431208296488) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575611) (lf 8707863078881247084556) (lf 12953575611) (lf 12953575611)) (lf 68727060930605) (lf 3260747)) (node (node (lf 99517145063557) (lf 1135012667536048192) (lf 99517145063557) (lf 99517145063557)) (node (lf 7449862223) (lf 140747824168986) (lf 7449862223) (lf 7449862223)) (lf 8389566549) (lf 1116976279800709144))) (node (node (node (lf 1543577607) (lf 95667712540696) (lf 1543577607) (lf 1543577607)) (node (lf 483379) (lf 13289021510) (lf 483379) (lf 483379)) (node (lf 12913288357382577635406) (lf 127558113624156) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 115457138711704186634616894)) (node (node (lf 12147990681) (lf 6346436652957855711262) (lf 12147990681) (lf 12147990681)) (node (lf 35738222026797) (lf 8117459179931387346952) (lf 35738222026797) (lf 35738222026797)) (lf 128108608643271) (lf 3195173)) (node (node (lf 1302559) (lf 9297996777246626889772) (lf 1302559) (lf 1302559)) (node (lf 141300197744829) (lf 891790796242812942) (lf 141300197744829) (lf 141300197744829)) (lf 69826572574823) (lf 3244383)) (node (node (lf 11745435815) (lf 16643981424) (lf 11745435815) (lf 11745435815)) (node (lf 7852499029) (lf 8707854079378573721626) (lf 7852499029) (lf 7852499029)) (lf 974951) (lf 864777999202385950))) (node (node (node (lf 1122313) (lf 9371657643955939688476) (lf 1122313) (lf 1122313)) (node (lf 1515699) (lf 17180917879) (lf 1515699) (lf 1515699)) (node (lf 2105567) (lf 8781641074365243818044) (lf 2105567) (lf 2105567)) (lf 70927023743041)) (node (node (lf 10671562903) (lf 136350046027806) (lf 10671562903) (lf 10671562903)) (node (lf 95509714830349899919622172) (lf 8559982881516640485388) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 62129454243881) (lf 3359031)) (node (node (lf 122608365592719) (lf 8412679162496524402732) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463387459588) (lf 127552879132686) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 70926084202605) (lf 3309935)) (node (node (lf 92919941079177) (lf 9372081032898448162936) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553951430) (lf 15570108448) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8523833403) (lf 13087653934))))) (node (node (node (node (node (lf 155653) (lf 13087752250) (lf 155653) (lf 155653)) (node (lf 128105521160329) (lf 1112519958971924488) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839167513) (lf 1044938474622779424) (lf 5839167513) (lf 5839167513)) (lf 17114816747)) (node (node (lf 1188972293469052934) (lf 756690506821730332) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1564851) (lf 1112510067527876678) (lf 1564851) (lf 1564851)) (node (lf 7181492323) (lf 8781641078763290329156) (lf 7181492323) (lf 7181492323)) (lf 141304359002361)) (node (node (lf 10671546503) (lf 9298194927933650157598) (lf 10671546503) (lf 10671546503)) (node (lf 103916399665325) (lf 1044912086343483404) (lf 103916399665325) (lf 103916399665325)) (lf 66528037642281) (lf 3359035)) (node (node (lf 999903581552427150) (lf 9298185928430976794668) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125357547602052) (lf 8117414147233648443406) (lf 125357547602052) (lf 125357547602052)) (lf 1657395039200723052) (lf 3391859))) (node (node (node (lf 1335431) (lf 1597552) (lf 1335431) (lf 1335431)) (node (lf 4094009357) (lf 1112479277443743758) (lf 4094009357) (lf 4094009357)) (node (lf 16846135515) (lf 130852890460196) (lf 16846135515) (lf 16846135515)) (lf 114852565098911132447113276)) (node (node (lf 10537246853) (lf 8412499009715336232988) (lf 10537246853) (lf 10537246853)) (node (lf 8120705081) (lf 639585916024897544) (lf 8120705081) (lf 8120705081)) (lf 107598678076773038304280612) (lf 3211529)) (node (node (lf 10404369013426501148690) (lf 7822257249148155150376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298023808194401632412) (lf 7305793435686459179020) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 909419) (lf 3293509)) (node (node (lf 88253503491431971867082756) (lf 117659824472116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 876635) (lf 1044919782924877850) (lf 876635) (lf 876635)) (lf 2056403) (lf 3473789))) (node (node (node (lf 1122437) (lf 86871619387416) (lf 1122437) (lf 1122437)) (node (lf 7449600047) (lf 974880) (lf 7449600047) (lf 7449600047)) (node (lf 14832853205) (lf 127556503011396) (lf 14832853205) (lf 14832853205)) (lf 139104127525053)) (node (node (lf 1155209) (lf 139648446742556) (lf 1155209) (lf 1155209)) (node (lf 8254890043) (lf 8781388844198808289288) (lf 8254890043) (lf 8254890043)) (lf 134705543946405) (lf 3391763)) (node (node (lf 51131384569869) (lf 8412499018511429255212) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 6051225688587089690638) (lf 12819325087) (lf 12819325087)) (lf 13429788191944845590572) (lf 3211609)) (node (node (lf 6641602578041397330052) (lf 14227996756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 102157552558725185994768402) (lf 7305793443383040573466) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712114405) (lf 10470121500))) (node (node (node (lf 4765048839) (lf 10201464856) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 16577691740) (lf 1482805) (lf 1482805)) (node (lf 14967070935) (lf 129757271130206) (lf 14967070935) (lf 14967070935)) (lf 9445881521099734106334)) (node (node (lf 810733705035399300) (lf 774706004842872862) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 68723570860085) (lf 9445723832432693313544) (lf 68723570860085) (lf 68723570860085)) (lf 131407143297191) (lf 3457321)) (node (node (lf 52231030448159) (lf 9371810775139363586092) (lf 52231030448159) (lf 52231030448159)) (node (lf 140750441906360) (lf 90169483231246) (lf 140750441906360) (lf 140750441906360)) (lf 110621361578709332567834702) (lf 3457381)) (node (node (lf 11745419399) (lf 139654889193596) (lf 11745419399) (lf 11745419399)) (node (lf 14295916741) (lf 9445804907121590779930) (lf 14295916741) (lf 14295916741)) (lf 2023639) (lf 86870747643934)))) (node (node (node (node (lf 548871) (lf 954868683447631936) (lf 548871) (lf 548871)) (node (lf 1044936279962468488) (lf 9395658764) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 189121772027928) (lf 1062957271447273504) (lf 189121772027928) (lf 189121772027928)) (lf 16846119099)) (node (node (lf 92919001325703) (lf 6641602571436743295004) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564823) (lf 1071977669606621276) (lf 1564823) (lf 1564823)) (node (lf 15772475619) (lf 8781641079862801956934) (lf 15772475619) (lf 15772475619)) (lf 17249067201)) (node (node (lf 1253401) (lf 6862963506918730334248) (lf 1253401) (lf 1253401)) (node (lf 106115557138589) (lf 103363488743436) (lf 106115557138589) (lf 106115557138589)) (lf 128108608659625) (lf 3522875)) (node (node (lf 1297071879269629980) (lf 9298276000423524368428) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12027736550504854511682) (lf 8117450176030667472910) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1007715) (lf 3375481))) (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 891811142040076302) (lf 59927477723173) (lf 59927477723173)) (node (lf 14967070875) (lf 8781650068370359042084) (lf 14967070875) (lf 14967070875)) (lf 141304224768189)) (node (node (lf 1171471) (lf 9371729701549977747484) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 693629111553441800) (lf 12953526453) (lf 12953526453)) (lf 130307497681093) (lf 3326217)) (node (node (lf 8043618171440365453450) (lf 126455112319016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 8117459182130410602508) (lf 4362592315) (lf 4362592315)) (lf 16846266603) (lf 3227975)) (node (node (lf 99517145063587) (lf 9150539925943575281722) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925339) (lf 107762474844186) (lf 1925339) (lf 1925339)) (lf 1728691) (lf 3408255))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (node (lf 104465350049934) (lf 16577232932) (lf 104465350049934) (lf 104465350049934)) (node (lf 16980353237) (lf 120959567364166) (lf 16980353237) (lf 16980353237)) (lf 9445872513899808129212)) (node (node (lf 1237139) (lf 9298194926834138529820) (lf 1237139) (lf 1237139)) (node (lf 138001394393243) (lf 120955406614536) (lf 138001394393243) (lf 138001394393243)) (lf 9003056068993060733092) (lf 3293467)) (node (node (lf 103914386186381) (lf 7084360466799689891884) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 8117261024846317568014) (lf 17114325151) (lf 17114325151)) (lf 139104127590573) (lf 3195229)) (node (node (lf 8412526040113556504708) (lf 136353804124246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430134419) (lf 8781532969282489057306) (lf 14430134419) (lf 14430134419)) (lf 16980549845) (lf 1134992877333479452))) (node (node (node (lf 13355786375) (lf 1116976278525575192) (lf 13355786375) (lf 13355786375)) (node (lf 12685090997) (lf 16577790056) (lf 12685090997) (lf 12685090997)) (node (lf 14967038111) (lf 130857453863016) (lf 14967038111) (lf 14967038111)) (lf 9408965512754617893054)) (node (node (lf 954862087519223940) (lf 9297942726354516951070) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 35738221977645) (lf 78074720927756) (lf 35738221977645) (lf 35738221977645)) (lf 9076870068535266164902) (lf 3309867)) (node (node (lf 86441664369572064459407374) (lf 138550008840236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 811075) (lf 8191093037137563779086) (lf 811075) (lf 811075)) (lf 140203773485231) (lf 3195245)) (node (node (lf 22542605918217) (lf 9372062998708729348180) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443416773) (lf 1062939679260966944) (lf 16443416773) (lf 16443416773)) (lf 1153058410315284712) (lf 11275427880)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135012668542779456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966160048162) (lf 1112497969007476748) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794139) (lf 1062977062656868384) (lf 1794139) (lf 1794139)) (lf 70926889492573)) (node (node (lf 1155211) (lf 8486276978811053899804) (lf 1155211) (lf 1155211)) (node (lf 2023575) (lf 1112519965414375528) (lf 2023575) (lf 2023575)) (node (lf 1876069) (lf 8707908159957497610334) (lf 1876069) (lf 1876069)) (lf 17249018049)) (node (node (lf 101165338640520) (lf 8486276985408123666472) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472861) (lf 122055186694156) (lf 139101174472861) (lf 139101174472861)) (lf 128108541542568) (lf 3408193)) (node (node (lf 303139) (lf 9298023799943902789678) (lf 303139) (lf 303139)) (node (lf 126458200121538) (lf 8191246159524894654478) (lf 126458200121538) (lf 126458200121538)) (lf 2007267) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 136348770959472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 1112511163281424398) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810525) (lf 122058407919676) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 1216014783430770703) (lf 102265050841116) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953526441) (lf 8117261021547782684680) (lf 12953526441) (lf 12953526441)) (lf 130307766132933) (lf 3260685)) (node (node (lf 33537319477275) (lf 9298113868637915480104) (lf 33537319477275) (lf 33537319477275)) (node (lf 8523341883) (lf 8191345237617185357836) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 3162443)) (node (node (lf 99517413531813) (lf 136352327729216) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989319) (lf 127553684439066) (lf 6375989319) (lf 6375989319)) (lf 8121131093) (lf 878297595049787416))) (node (node (node (lf 13221798021) (lf 7895981166252251250712) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 13154803780) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135028616763703452) (lf 130855172161606) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023726687)) (node (node (lf 14161240211) (lf 9298275991627431346204) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 130851011411976) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 61029942616135) (lf 3211553)) (node (node (lf 14832607389) (lf 7896044227642150830124) (lf 14832607389) (lf 14832607389)) (node (lf 35738222010401) (lf 9529720846) (lf 35738222010401) (lf 35738222010401)) (lf 1135037413930598572) (lf 3342685)) (node (node (lf 6912548903) (lf 136354743648356) (lf 6912548903) (lf 6912548903)) (node (lf 6241820755) (lf 9445624763136495632410) (lf 6241820755) (lf 6241820755)) (lf 16443416757) (lf 783713205909569566))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (node (lf 16443220149) (lf 16577839214) (lf 16443220149) (lf 16443220149)) (node (lf 1144036915530088606) (lf 140753461313646) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70927023841345)) (node (node (lf 5838659603) (lf 125354929586206) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311917) (lf 7305604284502109274124) (lf 68723839311917) (lf 68723839311917)) (lf 66527500755045) (lf 3391797)) (node (node (lf 122606218076303) (lf 9150539918246993887276) (lf 122606218076303) (lf 122606218076303)) (node (lf 1859779) (lf 108861181181966) (lf 1859779) (lf 1859779)) (lf 139654017663150) (lf 3342701)) (node (node (lf 57728185999369) (lf 1135043453861691504) (lf 57728185999369) (lf 57728185999369)) (node (lf 122609976631495) (lf 13288128544) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410315186360) (lf 1026927928967725100)))) (node (node (node (node (lf 1335429) (lf 15301959780) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 78068748386318) (lf 1417261) (lf 1417261)) (node (lf 8255168603) (lf 120957285662756) (lf 8255168603) (lf 8255168603)) (lf 68726792364093)) (node (node (lf 147336437276676) (lf 6862972507520915324956) (lf 147336437276676) (lf 147336437276676)) (node (lf 3825639449) (lf 7305541231908302716936) (lf 3825639449) (lf 3825639449)) (lf 59930430971941) (lf 3318163)) (node (node (lf 10404224882845128286226) (lf 8412499016312405999656) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100905906333) (lf 140746884644876) (lf 139100905906333) (lf 139100905906333)) (lf 7449976939) (lf 3178821)) (node (node (lf 1017911383462019235) (lf 9298276001523035996206) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 745551) (lf 10335027226) (lf 745551) (lf 745551)) (lf 2023651) (lf 3375485))) (node (node (node (lf 2483134469) (lf 1144050654123114616) (lf 2483134469) (lf 2483134469)) (node (lf 129754989961380) (lf 16577151002) (lf 129754989961380) (lf 129754989961380)) (node (lf 1567303803656110108) (lf 140750105870396) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 141304224522429)) (node (node (lf 11745353871) (lf 126454307012636) (lf 11745353871) (lf 11745353871)) (node (lf 16711622825) (lf 990866690986475528) (lf 16711622825) (lf 16711622825)) (lf 128108474179749) (lf 3211535)) (node (node (lf 51131384569883) (lf 1116985074618597416) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575599) (lf 8781650055176219508748) (lf 12953575599) (lf 12953575599)) (lf 68726792429613) (lf 3293515)) (node (node (lf 125906229469349) (lf 1144019866925006912) (lf 125906229469349) (lf 125906229469349)) (node (lf 6375989263) (lf 7305757414586021543962) (lf 6375989263) (lf 6375989263)) (lf 8389566517) (lf 1134990678310223896))) (node (node (node (lf 2617319431) (lf 98966247473176) (lf 2617319431) (lf 2617319431)) (node (lf 1482931) (lf 16577511494) (lf 1482931) (lf 1482931)) (node (lf 12913148743045081579550) (lf 129757136912476) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 141304358985967)) (node (node (lf 14295474329) (lf 6420223629252828135454) (lf 14295474329) (lf 14295474329)) (node (lf 35738222026781) (lf 8781541966586139164680) (lf 35738222026781) (lf 35738222026781)) (lf 131407277777095) (lf 3227941)) (node (node (lf 18144022454287) (lf 9371783753541599313964) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115624304824) (lf 990869989521358862) (lf 106115624304824) (lf 106115624304824)) (lf 62129856897071) (lf 3277151)) (node (node (lf 11342766215) (lf 16912449648) (lf 11342766215) (lf 11342766215)) (node (lf 7852433477) (lf 8781641055673546145818) (lf 7852433477) (lf 7852433477)) (lf 974935) (lf 10604339230))) (node (node (node (lf 9740061028098481635332) (lf 6346436651858344083484) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564857) (lf 17181892736) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 8191246189211708604484) (lf 2105565) (lf 2105565)) (lf 70926889590897)) (node (node (lf 10268893319) (lf 138549069316126) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187765) (lf 8781343810401557757964) (lf 106115557187765) (lf 106115557187765)) (lf 66527500754985) (lf 3408183)) (node (node (lf 855771350710796430) (lf 963864885774172204) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1459221259480481796) (lf 129751902421006) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 70926084202601) (lf 3408241)) (node (node (lf 128104447402121) (lf 1466487) (lf 128104447402121) (lf 128104447402121)) (node (lf 1108007568553951382) (lf 15838576672) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114833147) (lf 95666840666158))))) (node (node (node (node (node (lf 286725) (lf 1135009370007896122) (lf 286725) (lf 286725)) (node (lf 828755251310133384) (lf 1153019920025387016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120885273) (lf 1071960072789655584) (lf 8120885273) (lf 8120885273)) (lf 17114816731)) (node (node (lf 1188972293469052932) (lf 9150341751067296202780) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1466535) (lf 1112518863621029958) (lf 1466535) (lf 1466535)) (node (lf 15504023779) (lf 8560289157077627813956) (lf 15504023779) (lf 15504023779)) (lf 17249067261)) (node (node (lf 14429708439) (lf 1116979577060458526) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021045) (lf 1071933684510359564) (lf 139100906021045) (lf 139100906021045)) (lf 13282196226605860044900) (lf 3391803)) (node (node (lf 35736342749213) (lf 9150620983040286703660) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026937276495052932) (lf 8560136005003482988558) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1657395039200723048) (lf 3424627))) (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 7315365933) (lf 12013649934) (lf 7315365933) (lf 7315365933)) (node (lf 14832853147) (lf 140748495257636) (lf 14832853147) (lf 14832853147)) (lf 114852675792886373586534460)) (node (node (lf 11610988677) (lf 8486285986010308657180) (lf 11610988677) (lf 11610988677)) (node (lf 3825541145) (lf 78074452492296) (lf 3825541145) (lf 3825541145)) (lf 130307766132963) (lf 3227913)) (node (node (lf 6862900449933387776138) (lf 8412553059507934543912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298010295745849426076) (lf 8191237151226128269324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 876643) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 1135006070466281524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1486246157188972610) (lf 1062934181702795290) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056371) (lf 3539325))) (node (node (node (lf 11074084997) (lf 7822131139562495524888) (lf 11074084997) (lf 11074084997)) (node (lf 7449468943) (lf 2023456) (lf 7449468943) (lf 7449468943)) (node (lf 16980353243) (lf 129755526299716) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345131228)) (node (node (lf 9530605704) (lf 9150539909450900865052) (lf 9530605704) (lf 9530605704)) (node (lf 94905178124558541550665754) (lf 103363220307976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9003074085041039229124) (lf 3162395)) (node (node (lf 10537361549) (lf 9150368781461153497132) (lf 10537361549) (lf 10537361549)) (node (lf 17114325179) (lf 84671925010446) (lf 17114325179) (lf 17114325179)) (lf 139104127639781) (lf 3227993)) (node (node (lf 8412526040113757855906) (lf 125358687682646) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430150867) (lf 8117450182627737239578) (lf 14430150867) (lf 14430150867)) (lf 16712114389) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 136349643374616) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 14899634270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17114587355) (lf 130856782774366) (lf 17114587355) (lf 17114587355)) (lf 9445881521099734106302)) (node (node (lf 954848893111255172) (lf 9150359766565317345310) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 33539064438813) (lf 8781650052977196253192) (lf 33539064438813) (lf 33539064438813)) (lf 9076870068535266394310) (lf 3162411)) (node (node (lf 52228882915351) (lf 117659287601196) (lf 52228882915351) (lf 52228882915351)) (node (lf 565315) (lf 6936714440123032567822) (lf 565315) (lf 565315)) (lf 110620845065368920025317422) (lf 3359079)) (node (node (lf 15503581351) (lf 9150621005030519259220) (lf 15503581351) (lf 15503581351)) (node (lf 134705007206597) (lf 11006148640) (lf 134705007206597) (lf 134705007206597)) (lf 2039929) (lf 1116979578335592478)))) (node (node (node (node (lf 286739) (lf 963875882702389312) (lf 286739) (lf 286739)) (node (lf 1044936279962452104) (lf 12013633548) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1549304248285167640) (lf 1044956066809085984) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 9372081034554964132026)) (node (node (lf 92919001325701) (lf 6862963500321660567580) (lf 92919001325701) (lf 92919001325701)) (node (lf 2023615) (lf 1112519964609069148) (lf 2023615) (lf 2023615)) (node (lf 15504007331) (lf 8781650087062056714310) (lf 15504007331) (lf 15504007331)) (lf 17249050873)) (node (node (lf 2214797321) (lf 94569274638376) (lf 2214797321) (lf 2214797321)) (node (lf 139101174472885) (lf 107761535320076) (lf 139101174472885) (lf 139101174472885)) (lf 136904835915945) (lf 3309885)) (node (node (lf 1297071879269629976) (lf 9372062976718496792620) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12027664488512300269574) (lf 8191237152325639897102) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 111830139851395718072385586) (lf 3408249))) (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1112497969141694478) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569883) (lf 107764756545596) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 1215997190170861574) (lf 6862999529118679597084) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12416622761) (lf 84671522357256) (lf 12416622761) (lf 12416622761)) (lf 130307497681061) (lf 3178765)) (node (node (lf 8043618172539877081226) (lf 11275206696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592287) (lf 8191246158425383026700) (lf 4362592287) (lf 4362592287)) (lf 16040943843) (lf 3260743)) (node (node (lf 125905424130211) (lf 9298113878533520130106) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794187) (lf 108861986488346) (lf 1794187) (lf 1794187)) (lf 9224480056518695862450) (lf 3473791))) (node (node (node (lf 13221601413) (lf 6420241640352802766872) (lf 13221601413) (lf 13221601413)) (node (lf 130854635823270) (lf 12617932860) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832803997) (lf 122059079008326) (lf 14832803997) (lf 14832803997)) (lf 9335178535360133824700)) (node (node (lf 1269907) (lf 1116978477548830748) (lf 1269907) (lf 1269907)) (node (lf 855787295844221082) (lf 122054918258696) (lf 855787295844221082) (lf 855787295844221082)) (lf 9003074083391570215076) (lf 3326235)) (node (node (lf 121508719730843) (lf 98967589650476) (lf 121508719730843) (lf 121508719730843)) (node (lf 9371810785588751483038) (lf 8191048001141289992206) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 138554371817700) (lf 3244381)) (node (node (lf 8412526040113757855876) (lf 139652339056726) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698569875) (lf 8117459189826991996954) (lf 14698569875) (lf 14698569875)) (lf 16980549813) (lf 1144000076588236828))) (node (node (node (lf 10134610055) (lf 1134990677303492632) (lf 10134610055) (lf 10134610055)) (node (lf 12416622757) (lf 15839158380) (lf 12416622757) (lf 12416622757)) (node (lf 17114587295) (lf 140753058660456) (lf 17114587295) (lf 17114587295)) (lf 2105473)) (node (node (lf 954862087519273092) (lf 102265185058846) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 35738221977629) (lf 693631310576697356) (lf 35738221977629) (lf 35738221977629)) (lf 9076870067985174806694) (lf 3326251)) (node (node (lf 87421577519247) (lf 7896161321232462676012) (lf 87421577519247) (lf 87421577519247)) (node (lf 1614019) (lf 8781388847497343172622) (lf 1614019) (lf 1614019)) (lf 140203773452463) (lf 3244397)) (node (node (lf 57727112241161) (lf 9372081013107238862932) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269653364932) (lf 1071946878649925664) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445854497302812360888) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 1144019867797536832) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370924) (lf 1112511163147206668) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6376104027) (lf 103365099356196) (lf 6376104027) (lf 6376104027)) (lf 70926889492541)) (node (node (lf 1171595) (lf 9150359765465805717532) (lf 1171595) (lf 1171595)) (node (lf 9076653869361316282518) (lf 1153057310265835630) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 59930162520101) (lf 9445804944504986124382) (lf 59930162520101) (lf 59930162520101)) (lf 1157564759124410560)) (node (node (lf 1269787) (lf 774711502401011752) (lf 1269787) (lf 1269787)) (node (lf 103915996946589) (lf 127552744914956) (lf 103915996946589) (lf 103915996946589)) (lf 136355080093864) (lf 3440961)) (node (node (lf 11208532131) (lf 9150539919346505515054) (lf 11208532131) (lf 11208532131)) (node (lf 117661100425350) (lf 8191345238716696985614) (lf 117661100425350) (lf 117661100425350)) (lf 2007251) (lf 3539321))) (node (node (node (lf 872488965) (lf 138547794247792) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1071955127135223822) (lf 130303739076749) (lf 130303739076749)) (node (lf 68725718605853) (lf 127555966140476) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719037)) (node (node (lf 9961593105864873598982) (lf 837755300114546716) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12953526425) (lf 8781343808202534502408) (lf 12953526425) (lf 12953526425)) (lf 130307766132901) (lf 3293453)) (node (node (lf 51129505521691) (lf 9371900844932887904296) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341871) (lf 8560280119092047478796) (lf 8523341871) (lf 8523341871)) (lf 59930565189677) (lf 3195211)) (node (node (lf 95119098552453) (lf 139650862661696) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449731143) (lf 129752707727386) (lf 7449731143) (lf 7449731143)) (lf 8121131061) (lf 13087473688))) (node (node (node (lf 1105927) (lf 9150359763266782461976) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 13154312260) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 140750776959046) (lf 1826911) (lf 1826911)) (lf 115457138711704186634747998)) (node (node (lf 12147957907) (lf 9372062967922403770396) (lf 12147957907) (lf 12147957907)) (node (lf 1548349) (lf 140746616209416) (lf 1548349) (lf 1548349)) (lf 108203214782563847118798886) (lf 3244321)) (node (node (lf 121508719730829) (lf 837764096207568940) (lf 121508719730829) (lf 121508719730829)) (node (lf 70922862567457) (lf 846754799298019342) (lf 70922862567457) (lf 70922862567457)) (lf 138554371768492) (lf 3162463)) (node (node (lf 6912598055) (lf 15435956326) (lf 6912598055) (lf 6912598055)) (node (lf 5704933445) (lf 8191345245313766752282) (lf 5704933445) (lf 5704933445)) (lf 991351) (lf 810734803673841694))) (node (node (node (lf 13356032135) (lf 711654510547943452) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 17180917811) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 8781532987974186729532) (lf 1827037) (lf 1827037)) (lf 70927023808625)) (node (node (lf 5838725143) (lf 126454441230366) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311901) (lf 8117261023746805940236) (lf 68723839311901) (lf 68723839311901)) (lf 57731273498665) (lf 3424565)) (node (node (lf 122608365592731) (lf 9298113870836938735660) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 120955809267726) (lf 1613893) (lf 1613893)) (lf 139654017630382) (lf 3211631)) (node (node (lf 10920940896786378440740) (lf 1144050653250650224) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 118211661586583) (lf 14764703776) (lf 118211661586583) (lf 118211661586583)) (lf 8523849851) (lf 1135001673426501676)))) (node (node (node (node (lf 1597573) (lf 15302418532) (lf 1597573) (lf 1597573)) (node (lf 4094009381) (lf 98415820406798) (lf 4094009381) (lf 4094009381)) (node (lf 6376087579) (lf 122056797306916) (lf 6376087579) (lf 6376087579)) (lf 114852675792889672658419772)) (node (node (lf 147337511018500) (lf 7084333436405832597532) (lf 147337511018500) (lf 147337511018500)) (node (lf 8120639541) (lf 8117197971152999383048) (lf 8120639541) (lf 8120639541)) (lf 57731139018789) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 9297942731852075089960) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 7084401006900703232156) (lf 8117414146134136815628) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 893035) (lf 3195205)) (node (node (lf 1351717) (lf 9372080992216517935150) (lf 1351717) (lf 1351717)) (node (lf 876623) (lf 846761396367786010) (lf 876623) (lf 876623)) (lf 2023635) (lf 3391869))) (node (node (node (lf 4630618117) (lf 1144052853146370172) (lf 4630618117) (lf 4630618117)) (node (lf 129753983254668) (lf 1112519960179884058) (lf 129753983254668) (lf 129753983254668)) (node (lf 1567320846287716380) (lf 108864805060676) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 139104664527069)) (node (node (lf 783713206178758790) (lf 10469900316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622809) (lf 999873890375434248) (lf 16711622809) (lf 16711622809)) (lf 134706081079493) (lf 3244303)) (node (node (lf 33537319477261) (lf 1134999473396514856) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953575583) (lf 8707908114877520871436) (lf 12953575583) (lf 12953575583)) (lf 13429788193594314408036) (lf 3342667)) (node (node (lf 125905424130181) (lf 9298276011418640646208) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449731087) (lf 8117414153830718210074) (lf 7449731087) (lf 7449731087)) (lf 7852564565) (lf 1143997877564981272))) (node (node (node (lf 4764803079) (lf 9150395792063801491480) (lf 4764803079) (lf 4764803079)) (node (lf 1532083) (lf 14764703795) (lf 1532083) (lf 1532083)) (node (lf 12913288357382577635358) (lf 130856648556636) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 141304358887615)) (node (node (lf 12147957893) (lf 6862945487022662680606) (lf 12147957893) (lf 12147957893)) (node (lf 68723839311931) (lf 9445624753240890982408) (lf 68723839311931) (lf 68723839311931)) (lf 131407277777063) (lf 3309861)) (node (node (lf 52229017165851) (lf 105564659515436) (lf 52229017165851) (lf 52229017165851)) (node (lf 1153027620231151800) (lf 999877188910317582) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 69826572574767) (lf 3318163)) (node (node (lf 15503532199) (lf 17046683760) (lf 15503532199) (lf 15503532199)) (node (lf 12544308438262509879364) (lf 8781650062872800903194) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2040055) (lf 13087522846))) (node (node (node (lf 1188963496369373188) (lf 6420223628153316507676) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515687) (lf 1044938479656304700) (lf 1515687) (lf 1515687)) (node (lf 17181688028) (lf 8560181070686570725444) (lf 17181688028) (lf 17181688028)) (lf 70926889590849)) (node (node (lf 14429659287) (lf 139648580960286) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187757) (lf 9395503116) (lf 106115557187757) (lf 106115557187757)) (lf 66528037642341) (lf 3424567)) (node (node (lf 999886538786652302) (lf 9150548925446248644652) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565910645915652) (lf 130851414065166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 70926084186217) (lf 3441009)) (node (node (lf 101716168319113) (lf 12013600776) (lf 101716168319113) (lf 101716168319113)) (node (lf 1108003719927611542) (lf 15972810784) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980599019) (lf 1135002772938129454))))) (node (node (node (node (node (lf 155655) (lf 12886040640) (lf 155655) (lf 155655)) (node (lf 1044936279962468516) (lf 1153057303420731400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8120868889) (lf 999906875724562464) (lf 8120868889) (lf 8120868889)) (lf 17114816699)) (node (node (lf 10268778631) (lf 9297915703657241051164) (lf 10268778631) (lf 10268778631)) (node (lf 1466519) (lf 1112519963132674118) (lf 1466519) (lf 1466519)) (node (lf 15772459235) (lf 8781650085962545086532) (lf 15772459235) (lf 15772459235)) (lf 17249067257)) (node (node (lf 14429642887) (lf 1134993975838375966) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021037) (lf 90169349013516) (lf 139100906021037) (lf 139100906021037)) (lf 13282196226605860028456) (lf 3440955)) (node (node (lf 35736342749209) (lf 1116987273641852972) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026937276495052932) (lf 8781496933888400261134) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1657395039200706664) (lf 3539315))) (node (node (node (lf 1204363) (lf 16644595832) (lf 1204363) (lf 1204363)) (node (lf 7315234829) (lf 16577052686) (lf 7315234829) (lf 7315234829)) (node (lf 14967070931) (lf 8781532974780047196196) (lf 14967070931) (lf 14967070931)) (lf 141304224768237)) (node (node (lf 11611119757) (lf 783712104586002460) (lf 11611119757) (lf 11611119757)) (node (lf 8120639529) (lf 8117206978352254140424) (lf 8120639529) (lf 8120639529)) (lf 128108474425541) (lf 3260681)) (node (node (lf 8043492070650799079562) (lf 117659019165736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808193998979228) (lf 8560172032700990390284) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16040960235) (lf 3162439)) (node (node (lf 88255274414894044026257412) (lf 12483166266) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1794243) (lf 90170288537626) (lf 1794243) (lf 1794243)) (lf 1859795) (lf 3359103))) (node (node (node (lf 13221568645) (lf 7895918115857467949080) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 140749501890592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832853149) (lf 130855037943876) (lf 14832853149) (lf 14832853149)) (lf 9445872513900345131196)) (node (node (lf 1204243) (lf 9298113862040845713436) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 107761266884616) (lf 105016045559963) (lf 105016045559963)) (lf 9003074085041039229092) (lf 3195163)) (node (node (lf 12684861595) (lf 9297942734051098345516) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 6936669404126758780942) (lf 12819226783) (lf 12819226783)) (lf 130307900350637) (lf 3277145)) (node (node (lf 8412490009117514285188) (lf 126458199326806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698586323) (lf 8191237158922709663770) (lf 14698586323) (lf 14698586323)) (lf 16712114357) (lf 85771236016156))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (node (lf 11363716799950966136882) (lf 16577708126) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070879) (lf 140752387571806) (lf 14967070879) (lf 14967070879)) (lf 9445881521099733975230)) (node (node (lf 954862087519273106) (lf 9297933719155262193694) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 68723570860077) (lf 8781695088973470040072) (lf 68723570860077) (lf 68723570860077)) (lf 9076870068535266394278) (lf 3195179)) (node (node (lf 52228882915343) (lf 125355869110316) (lf 52228882915343) (lf 52228882915343)) (node (lf 581699) (lf 7231862345302922264590) (lf 581699) (lf 581699)) (lf 140203773485287) (lf 3309929)) (node (node (lf 15503515783) (lf 9298194957620464107604) (lf 15503515783) (lf 15503515783)) (node (lf 14832804037) (lf 882795691481792544) (lf 14832804037) (lf 14832804037)) (lf 8658034793) (lf 1134993976845107230)))) (node (node (node (node (lf 548883) (lf 105562445316160) (lf 548883) (lf 548883)) (node (lf 3959808045) (lf 9396215820) (lf 3959808045) (lf 3959808045)) (node (lf 189124053745688) (lf 1062970465587003424) (lf 189124053745688) (lf 189124053745688)) (lf 2072701)) (node (node (lf 11342651529) (lf 7084324429206577840156) (lf 11342651529) (lf 11342651529)) (node (lf 1368215) (lf 1071978769118249054) (lf 1368215) (lf 1368215)) (node (lf 15772442787) (lf 8781650099156684619868) (lf 15772442787) (lf 15772442787)) (lf 141304224751809)) (node (node (lf 10268893321) (lf 7822194198753371848744) (lf 10268893321) (lf 10268893321)) (node (lf 106115557073053) (lf 108861046964236) (lf 106115557073053) (lf 106115557073053)) (lf 136904835899561) (lf 3350935)) (node (node (lf 1297071879269613592) (lf 9372080991117006307372) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12027736546106338197510) (lf 8560172033800502018062) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023669) (lf 3424633))) (node (node (node (lf 1597587) (lf 1135023663659057236) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 990890333842407438) (lf 59927477723149) (lf 59927477723149)) (node (lf 16846119067) (lf 108864268189756) (lf 16846119067) (lf 16846119067)) (lf 139105067180221)) (node (node (lf 1216014782356905990) (lf 7084360458003596869660) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416622745) (lf 7231817306008113594376) (lf 12416622745) (lf 12416622745)) (lf 125909316706469) (lf 3195149)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 8707754992490189996044) (lf 8523358271) (lf 8523358271)) (lf 16846282987) (lf 3293511)) (node (node (lf 99517413499043) (lf 1135009369001164858) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925259) (lf 120956614574106) (lf 1925259) (lf 1925259)) (lf 8389599349) (lf 3539327))) (node (node (node (lf 1351813) (lf 94568200896536) (lf 1351813) (lf 1351813)) (node (lf 130853629116558) (lf 16577429564) (lf 130853629116558) (lf 130853629116558)) (node (lf 16980353181) (lf 127556637229126) (lf 16980353181) (lf 16980353181)) (lf 9445872510601273245884)) (node (node (lf 1728659) (lf 1134992876326748188) (lf 1728659) (lf 1728659)) (node (lf 1126004373065261234) (lf 127552476479496) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9003074085041038983332) (lf 3490079)) (node (node (lf 12684861581) (lf 7084387488397454164012) (lf 12684861581) (lf 12684861581)) (node (lf 1581121) (lf 8559982882616152113166) (lf 1581121) (lf 1581121)) (lf 130307833233580) (lf 3277149)) (node (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 8191246166121964421146) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547861) (lf 756691608145297438))) (node (node (node (lf 11208351879) (lf 6420178592157042720796) (lf 11208351879) (lf 11208351879)) (node (lf 12685058213) (lf 16577822828) (lf 12685058213) (lf 12685058213)) (node (lf 140202699612375) (lf 130857722298476) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841401)) (node (node (lf 1237015) (lf 105563719991326) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 84671790792716) (lf 68723839311925) (lf 68723839311925)) (lf 1908841) (lf 3440943)) (node (node (lf 122606218076311) (lf 8412670155297269645356) (lf 122606218076311) (lf 122606218076311)) (node (lf 1630403) (lf 103363622961166) (lf 1630403) (lf 1630403)) (lf 139654017663206) (lf 3260781)) (node (node (lf 31338833158153) (lf 9372081014206750490710) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761367) (lf 12616957984) (lf 1761367) (lf 1761367)) (lf 1153058410315284664) (lf 11543863340)))) (node (node (node (node (lf 1138821) (lf 14228676692) (lf 1138821) (lf 1138821)) (node (lf 1342130966965354530) (lf 1071955127001006092) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8255152219) (lf 107763145932836) (lf 8255152219) (lf 8255152219)) (lf 70926889361469)) (node (node (lf 1269899) (lf 9297933718055750565916) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 5682227753418909384712) (lf 4362543157) (lf 4362543157)) (node (lf 55531981545509) (lf 8781713156148537688168) (lf 55531981545509) (lf 55531981545509)) (lf 3162371)) (node (node (lf 32437673631771) (lf 9297933724652820332584) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971885) (lf 129751768203276) (lf 139100905971885) (lf 139100905971885)) (lf 136355080077480) (lf 3522881)) (node (node (lf 15235063971) (lf 1035923579323858990) (lf 15235063971) (lf 15235063971)) (node (lf 126457193447558) (lf 8560280120191559106574) (lf 126457193447558) (lf 126457193447558)) (lf 2007219) (lf 3187075))) (node (node (node (lf 2483101701) (lf 139647305891952) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 1112519959374577678) (lf 130304812884109) (lf 130304812884109)) (node (lf 68725718556701) (lf 129754989428796) (lf 68725718556701) (lf 68725718556701)) (lf 141304224653533)) (node (node (lf 10671480967) (lf 105563585773596) (lf 10671480967) (lf 10671480967)) (node (lf 16711688377) (lf 9127067656) (lf 16711688377) (lf 16711688377)) (lf 134705812644037) (lf 3326221)) (node (node (lf 33537051025421) (lf 1026913081534218280) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 8781641047976964751372) (lf 8523341855) (lf 8523341855)) (lf 68727060930661) (lf 3244363)) (node (node (lf 125905692598437) (lf 1116998268758130752) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181903) (lf 130852219371546) (lf 5302181903) (lf 5302181903)) (lf 8389566565) (lf 83572212760600))) (node (node (node (lf 1006706695) (lf 9297933715856727310360) (lf 1006706695) (lf 1006706695)) (node (lf 434227) (lf 16577495108) (lf 434227) (lf 434227)) (node (lf 69825364418591) (lf 122060555403356) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634747966)) (node (node (lf 14295441555) (lf 9372080982320913285148) (lf 14295441555) (lf 14295441555)) (node (lf 35738222026805) (lf 8781532959386884407304) (lf 35738222026805) (lf 35738222026805)) (lf 131407277777123) (lf 3277089)) (node (node (lf 990895282651873420) (lf 9150422824656682041388) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705601592) (lf 882783596853854222) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1957999) (lf 3211615)) (node (node (lf 11342766243) (lf 136354877866086) (lf 11342766243) (lf 11342766243)) (node (lf 6241820741) (lf 8560280126788628873242) (lf 6241820741) (lf 6241820741)) (lf 1040503) (lf 837756401438113822))) (node (node (node (lf 7305658333200028598407) (lf 9297870667660967264284) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123072213014) (lf 17181335680) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17248805085) (lf 8191345264005464424508) (lf 17248805085) (lf 17248805085)) (lf 70927023808577)) (node (node (lf 10268893331) (lf 10604118046) (lf 10268893331) (lf 10268893331)) (node (lf 33538661785629) (lf 8191048000041778364428) (lf 33538661785629) (lf 33538661785629)) (lf 66528037642343) (lf 3522869)) (node (node (lf 122606218043535) (lf 9371900847131911159852) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459221260487139394) (lf 122055320911886) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 62129856946281) (lf 3285391)) (node (node (lf 10920940896786378440712) (lf 1144052852273938544) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 122609976533143) (lf 14898937888) (lf 122609976533143) (lf 122609976533143)) (lf 8389615675) (lf 11678081070)))) (node (node (node (node (lf 1138823) (lf 15436636262) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 78073311789070) (lf 3020201997) (lf 3020201997)) (node (lf 14967087323) (lf 127554355527716) (lf 14967087323) (lf 14967087323)) (lf 114852675792889672658288700)) (node (node (lf 147337511141389) (lf 7822203199355556839452) (lf 147337511141389) (lf 147337511141389)) (node (lf 4362543145) (lf 8190984947447971807240) (lf 4362543145) (lf 4362543145)) (lf 64328745918501) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 98967321215016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298023808194401697964) (lf 8560136003903971360780) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7449960547) (lf 3227973)) (node (node (lf 55528357437477) (lf 7084387492795500675124) (lf 55528357437477) (lf 55528357437477)) (node (lf 745539) (lf 882790193923620890) (lf 745539) (lf 745539)) (lf 2023603) (lf 3416479))) (node (node (node (lf 4630814725) (lf 1144052856904466556) (lf 4630814725) (lf 4630814725)) (node (lf 129754989961356) (lf 417824) (lf 129754989961356) (lf 129754989961356)) (node (lf 12839492372788973043740) (lf 120959433146436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527037)) (node (node (lf 1171597) (lf 136349911810076) (lf 1171597) (lf 1171597)) (node (lf 1531963) (lf 1044909887320227848) (lf 1531963) (lf 1531963)) (lf 134706081079461) (lf 3260687)) (node (node (lf 51129505521677) (lf 1144006672785473576) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114341567) (lf 8781695091172493295628) (lf 17114341567) (lf 17114341567)) (lf 13429734148749317144620) (lf 3162451)) (node (node (lf 125906229502117) (lf 9372062987713613070400) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839167571) (lf 8560136011600552755226) (lf 5839167571) (lf 5839167571)) (lf 7852433461) (lf 711654512359882780))) (node (node (node (lf 4764852231) (lf 105563317338136) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 14765416540) (lf 1466531) (lf 1466531)) (node (lf 12913288357382577569822) (lf 140752253354076) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 140204578824415)) (node (node (lf 14295441541) (lf 92369580261406) (lf 14295441541) (lf 14295441541)) (node (lf 33539064504365) (lf 8191345235418162102280) (lf 33539064504365) (lf 33539064504365)) (lf 128108608413863) (lf 3326245)) (node (node (lf 52229017165847) (lf 864785693971841068) (lf 52229017165847) (lf 52229017165847)) (node (lf 140750441922748) (lf 1044913185855111182) (lf 140750441922748) (lf 140750441922748)) (lf 62129856700463) (lf 3342687)) (node (node (lf 11745419427) (lf 138555109113976) (lf 11745419427) (lf 11745419427)) (node (lf 121510330785989) (lf 9445732849527552720922) (lf 121510330785989) (lf 121510330785989)) (lf 2089207) (lf 954849991749959710))) (node (node (node (lf 1188972292462395396) (lf 92369446043676) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1515671) (lf 1071964475467087940) (lf 1515671) (lf 1515671)) (node (lf 1859683) (lf 8781541999571487998020) (lf 1859683) (lf 1859683)) (lf 70926889525313)) (node (node (lf 10671546515) (lf 9298113863140357341214) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187741) (lf 846753699786391564) (lf 106115557187741) (lf 106115557187741)) (lf 62129454227497) (lf 3506487)) (node (node (lf 999903581552459926) (lf 9298122878036193493036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 140747018862606) (lf 125908377182341) (lf 125908377182341)) (lf 13577380161132323242088) (lf 3457393)) (node (node (lf 128105521160357) (lf 16577003528) (lf 128105521160357) (lf 128105521160357)) (node (lf 1108007568553853078) (lf 17180917792) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599003) (lf 1144009972192886830))))))
set_option maxRecDepth 524288 in
private def p26349 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbd638a82f5100d1c563e780ad0c1e0ebc049809506be35841b0828d067e0ce438a80c5002e358c3e685ef19de35742e185c7040234242a6823d0649358e337867b106d1f3641d867110651c5638a8d650f9a11d43d447cd9ac21c546b287cf06c20cfc085835f015a0bd404b818f0da61e6435784750f9a056c5d78093012e2bbc30783af0c262ed404d809f007a00ec10d8bab174e13042a947cd815a183c04a8b750c262dec6b187cd0ce21f1a6b1c3af061e15426b0c2b3056a005e0498017003e025404880c48e2b1f3c056871505ea1f643f186710cf61fa43f2833f056e0d826a8c7d90fc311e46b247cf8e2a11e46b287da8f53025c04987a79ad22bbc3c7c13f175d0b1612c811705891c5e12c82c48e2b025c04a817d08f2348417a860f015a19cc683880e8def025c04a827f04f605ea339c097012a354217ac2f5015a19fc33986f71a4220da37bc2f5015a19fc6b187e285eb358c6b0809701260254336847902fa35ac37b87e90e2a0a841ab82d505ea055c3df42a1812e025423c817d01260a7c15087cf0f62023c06247158bea175c04b809508f205f46b5866d0e221ea43d386570aae093c3e9855d0fc51bde6b5866d01261bdc34387d70fc61f942fb82dd0baa0a8c2d783570e2a1c5c3c887190f1e1e942f4861d0a0613f429985390f9e1f843e881b7047935ae195832f0fae1bdc3f44d69826204d45884d678f521e9a6b1cd6508f206140c38d61069e183c1d78097012600a400b8095015a19fc339867d018a1f1c3db8833106e055c04785dd057a1bdc06c85ef063e170c2a681c90479358623a8d611aca11ec6b14d65812e02546b28bb102b62dda6b2c097012a05740b08b449ac702b433f87e29ac3025c04a847502f9357e2ee82bb0bd9357600b801f0b8a17bc15d80909ab710740b3811c9ab30a2c1b04d3d9a860272056c097177202545bf80ad18be34f423a8d4f82fa1f6a69ec15b17fd02b604b8bb90832024c58d8139012a2dfc5ff815b1ab21e6435d80ad0002001c6a740ad812a2dfc015801f015e02b41db83bb048231546338d3d08d20e526acc41902721abc363809b000604726abc6bb0e3b1e6438e4d558e4e1da26a9c35f061e0bfc3e887d7041e1f4c691c33b1a45354619e836104fe05ea6a7c09b023a353665386ac9a970d946a2c03d1a8a026a6a4c3c507f9351e1b2809d1a8b0de46a1c6b70e1e1c926a0c34704960a3c0bd4d3f8e561e2435e4d3d812a2dfc1d783bd0ae631ca69dccab016534e61db805f013e32ac05746f58f221bd2381c7a90e0534de0ec824b04f6081a555c139155534d62e680ea9a67077427447c98f9219d43e64d31894a16b2697c18104cd34b619e83609a3f0d242b846f7868a347a34ec69d0ded099e12b82669a57177c2fd86628627113c04b809306250c6604b8093004e005c07280e90632055a694c7d90d021f8a693cd270cfa19ec4074d27906a1a044094d25830e34843f34d199a3207da371c7810dc5348e04a836104fa092a690c097012a11b40be4d1f812e097430382d29a3b1e443c74d1b8b92192268cc6e30f021e4a0c0c6f10f1905f60be828b0301345e0c48d158d5e1e643694d138b421912688c5cd0c91303634e871697af0cfc1b04b3597ae2cd40988c0c9a1f17742e186f904fa17b2389c5dd0b8e0ac42f646f9890a13a2379c7130de31e7c37942998c0e199a134c29904ae07c40f686f104d11a7e34f86f904ed1d963d487648eff1e043bf43138626055a686c5a50529342e2fd85ac9a13009c00b830b01d1341e683867f0ce22052683c8130cf220f2682c25d0bbe181c2d64d0384b609d2680c21f04422c5a67fcc21044e2c1a67ec7650f521b82128c5fb0cc9093e127828904a1193e21281268c97193c2c8864a99f7097430082d099f3178c07e83c507f533962ee85c319c933de12e82cc93eb17744fa4ce18b961932658c27719621c42267c5dd19c113262f081e1091a139a1b1c4c90b26133a1afc36304f60d7a4fac2bb0b8a17c24dbc9b713e619cc4fa4cf58b9e1312679c68b067e199a3b3c2b904151a6e34d876699e3335c66c876d8eda1c7e3c4871e99df0adc2f94ced8e3a1e643a146ef809a0e0a123c24704ee1bbc3c886fc872f0dbc1cb44eb89d60a2c3344ceb8b22168c1f64ce98bc2007400b856707621814232866699cf03f408944eb8bbe0fec2d18662841b07742754209841209f41064ce5857617c2671c2bd0be5338615e85f099bf079424284e699bb170c2f54cdb8f2e1b9266cc365093200e41bd4699813a1ac434c871f06f5335e24c853e86bb0aac1ae4cd58d66334e3bb874e99a30d94250837a999f0d94250803f06f533362e485ac999700dc0f8807e8dd71a6c3754cc98a4e0ec2663c03f06ca0dec0d38cc58e461b763ae86dc9987109c2d64cc18a4e153a373c7990dcd32fe0588ca399461b9a65ec42b07611b6e01d86db013932ee02e807e99730aec65bc5c10bdd32d615a83608e4f1e5c3934cb38db21e6435146f184ee1bc4658c7a90df132be37287970d5932b602f80b099571ab4654c7970d71329e3cb86c4994b1b1c651c7990d7532863b8875d0d691b6e0d286b10f121b6a0dec5e103ba0a520d6c1ad037a00ca64fc2b5022532760f284ec99370774273448189e212042514c9981fa0fea26ac48109a9) (q (ReplayFast.packedGroup 6 0x2032385c7190e151cd63c887348d871e44361470f8f221d02376c70f0dd91b7e38786de8d9b1c3c36646c18e1e1b0237fc7990dfd1b663cc86d88e8f1e043b147458f3e1e0a064c79f01911cfe3cf879c8e0b1e7c382470d8eba1c3239dc7770e8d1ce63c487448e571e2439543c38f2e0f0a37dc7970df5004e3cb80128e6f1e5c3aa458d8f0e163239ac7850b190f0e39f83c2874b1ce41d247338e6e0e9237fc73507491bf639d83a48df71ccc1d242778dfe09da361c6fd04ed1a5e37d827681931b0c06440138d2e004a656c3b7195935de02383828f9b17743e647c7866a1f1a699c5e11a650b361e582cc84a3177c1284d0f8a12343a37cc5e10df133ce2ef8cf28c9f025c3274ce38bba338a66ec5dd19b9337e2f08cde841b17841064129812e04a2092c097024904ae04b812a825b025c096439986de0e621c9c36f072502f604a80bc8cc7177c33142d384ba0b4a168c25d05a119ae2ef866a8ccb177c3324127812e049a1e7c371079d02a604980a88be317742f845ed8bba17b22f5c5dd0bd519a62ef866889d317842744c9d8bc23272276c5e109d913962f084e49937178464d44e78bc2139a1cac36f072912461b98490870b0db41c2438386da0e0a0cdc25f033532662f18c9887f3178c1fc43fb8bc60fea1ffc5e307fd1f862cf87e099cb143c67246ef86da1bba3adc7770eb535d638e86a29aa7108c6a94d7387e20e941c687350f321ca23bcc75d0ef135c625384b70b5935be02781c68d3300f411684a10d3135ae0338d6a9adb089c04e4d6b80d20a52282c4d30a0935a611380a099fb33f40fa4d658eda14fa355c70f0d55358e30d843c8d93017436441cd80ba2bd20e2c1cd003607126b0c5c90c9935761e384309aa710842d64d51801a0482600c03d0d312ef63ea854290e31bac365470184ee1c6438046c78f321b1a36bc8710dad2c7601680e895ff145c28a848509d90e061b6838095e32e7457f8af1026a2c725cecb9d026204fc5de4b9d980204e45ce4d4f8d461abe3cc86ae9a930dc41d84d4186da014c1c14d299742026a3fac0970fe91d3e3a787770e41349e30282749a4b186c2a04ba18d5e1e64580c6a315eb043403e4aed95da04f4099814115e92bb6580814302762bb2580cb01026e2e82691c5ad10260dcc1d84d2184fa0932684c26d0385341e1e285ac8f071e0c2c64cb7996e0482677c6e7042932e60248145019a03aa3b0c023038d1b3e3b086ce996f003410b48718eee1a9a41dc03d09321a6241cc10d010520de0ae8085821a0622041c0850002020a41ac3d71a950e1e1b6838690671acc402818e870f01441c342cf84ba0b3a362c6c50f2e1b42414c2c110e1209640983b0902b178c6a448138a5e14b42d6481184820852407c26d0529203630082ce90170dcc2d647b1821a063a372c7b10dc91f3e1b687ce8d6f1c3c35b48058eee1b5a3a5c7990e950ff62f183fc8fff334c21e47fd828210f23fdc097019a193a3fac0cd0856049a3f4c03501391f9e2f185df08e51f8614285a909cd1b2601a807e8c6b1ddc364462b8c5618d42d647d18fa202723efc61b045e050c2a08ca1013d1f5e2a087d58ee21d423e9c26104be00ca3e8cca10a81080e101811101211f3e02883e707011f2e0e984d48f93328429f47718eba1dc2333c2b902250b3608083fa8533177c1a2829884eb177c33341af84ba0c0c13a82cd009e06bc06680328f8f17d42eb86710aba195a3decd27102220e433f88328f77064c36d47b9815e1ede03e86b98d721ec63cb86a08f532bf409c8bf48ed7015c39ec09d0d5e1e64351807c8def1cf41d246a58562038a2f7c5dd0bdd19ce03f85f38f121a92189c5dd0be50c0612581e50add0bd617a833f0d1635841b042f5812a005c5a9809717360ebc17a816717ee11e40568d230ae62ff412287ff0ffa19c43fd42f58126005c04b8b9b15fa0bd423a847917ea19cc6a981390f7d0bd604a80971a9d005e00b82f506261a4405683011aca11d46b087a906c20c643e3833f0f910c0617a80170d220d7c18083111a4619cc3e987d1041e1f5a17ac2f50dee005c1d784791a4635845eb857285eb1bdc04a801705ea093c3fe847908ea0d7c3d487cb061e0bfc3fa820f10091bde17a8097012a05f440541878f321daa00bc1870dee025c04a817d002e0bd44038479015a1ec418c87b7106e19dc41947b78cf21ee23d8cd0710690c662ee8cb68543025c04a8d40830f005c17a83ad054202b40c388130fb220546b2847308ea178c0498095018a203c33a88110f9a0c620c3c0ad05ea0eb43d881871aca11cc2f187b7107a1ef43e688370f731a0441d47b78bc619dc33c87b7106a1f3441947b18fd219e43f142a19aa20a843d881870fb50a8633682f5012e024c23c847b1aca1ea415087e71ad61efc34681570fca036c06c82d50fbe1f541ab85b30de71bcc13347b18fc21ec200bc2f50f9e005c34287b91025005e69087cf05ea201c00b87b99a4a1eea00bc7cf100e005c0498095018a02b42ef87b91a5232e43f247b9815a061c6b287b708ea1a043dc83199aba0c623e7cd2105ea1f3c3428479101735943f347cf85ea20a405685df0f9a1f3c412868110411f3e69085df05ea204c3ec86851aca11a43e6880d08ea204420087a91016036c3e047cd857a32da38ac24518d5) (ReplayFast.packedGroup 6 0x140427d89ce9e17275c27a89d29e13149c2a84f078bf609d2782c167083a3b2c05742a58d621abc38f8cd1054a0dea781c41f07613c0601d8eff845a027277ec001013519ae1a5866a99fb0f3c70442a580ba1a8c394807d00fe09941528cfc9df7149c2a64e939d26203277cc3ab0a9d3bde0248151015136261f58d889deb10ac779c14510193bc601a8eef827e026a776c5f303993bae212812a9b5336a43504ee98272106421d4e078aaa153c2fe8e069dcf12cc6604e899b8210547444ee58b4e14c2771c15b015d1b7e36f87728193032434b47bb843e1eea770c1f1043e1b6a0d2c19303493b7e29f8ca101393b7620c86fe9db712141cb4ed986de209276bc4df05293b5638d8ca91d613b4e01080909da310ac0c14ecf80723632766c5270ae53b2e36086f6960300e458047f582e61fd2753c5d11d4d3b060f88ec09d930dec39187250dba1aac0d2800900fd396e1208e5a9d8f0b3c30483b09d8b37dc22d4ec387ae3a72760c0370936389c659ccb303493afe01b8d98998b33140d24ebd80720f5c75dce7d0e9e0de275cc429084e3a2a6cbcd970a7d3ade21483b09d6b00fc250837c9d67106473e4eb180be0edc0574eaf8e561cca756ccd31cf93aae73e87490e9a329c38f811d00060de2754c6c11c6d3a9e0df8d029cff043473f4ea58a3a1bfa751c45b07de0e52750c51d04253a7e0958e29024d3a761bc874f1b813a6e30984409d330a742f44e97848a32b274ac28f04993a4e1a1812a9d2332fc6c84e8f8e761cb2658ccb106ad3a36217842d1d1712ac25e85ac9d13334c1d24e879b8238dc742c6c10ea53a0e6c88ca319593a060ad87889cff015c71e4e7d87ae10ea73dc1e1091a066a3cfc04307ce1e7c07280eb0ba204446814e7989261b6a73bc10507fd33b61bc8ced081539d62e484c69ce71074738c3b90df51d66098841d02ba116c3ab87590d8e1cac08e8007071939be70680a09a8b04fc6a24e6d87c23822735c403031139a60bb817905290f2e1e583fc9ccf0524732c0cd0255397e72f81cc9b33073402e83b307e23662731c3b10256398630482ce9cbf1a8c35787ca9cbb089c35b809c9cb7056405e4e59819e0fcc1e741b1836200ca72bc27b02fd39560ae841d0239394e29182129ca301b403782949c9f014c217842d1b0a0e126bec3b51af9393670483b099fb074c67e85d89c971ddc23946c58832056c08e86c50311392602b8ba09c8f0f8c6c24da78832056c6d3811c9a8b0d9c6a24e45902632f2721cd4f0399390665180b29c7f0dbc6644e3d82c238dc35fc189100a1afa71dc6a1195238da71cc10f052938de1dd8161015d38d61a182ce9c67017c1db815b026232ae0578cab013538c612280b29c5f18f41f484529c5b149c65ec097197938ae229812b1c530d0c38c4e2783e232ea712c2af022535e60868d789c4700f424c8e219c1a026a70fc2270cb1387602480a89c37136c2894e19846a012c0544df18b8e37c270bc4b31aed35161eb8d449c2b0eec0b380b29c2706ac0194e1181c6174c0724e0f813a38366a1837a9c171aec357809c9c1314ac703c5290b59381607180e50ba6340a701c5510762183c209843e9c03099412084d10ae137fe3738d909bfb0fc41c64dfb843e364629181931b2137e66a985ad0a560ec23c3c0950a4e12d43c34df78dfe1d5a6fac36d076137ce02883828f23149c3c84ddd877637726f8c2b10bdd37be06783ce9bdb00b40e34ddf8982350269fcddf0d9103b61328d3f1959039e076801901cd1e1e3c38de29bd7087c04e4de98a8a0ec26f3c42d0b5937966a7809c9bc715346a4c63d0c5a354c6a485ac9bc30d0438c4ddf9a9e1fa26eec167015d376e10f87e90d5a1e1665487849bb313043cf4dd78d5e02826eac6330b59374e31b854c8e831ad435686eb19521d026e8c0090161373e1e4846f07f5373635680a09b97014c2608384868b0d14303866a9a6312c46984dc9890a139a3c2c3bd0f09371e65782129b8b0f141fd4dc39afe1d226e0c415087536fe3928dbd8d6e026a6ddc3790e4e1c6a6dcc49d06f536de22d8db58eb61cb26d9c6af013536c62e586489b5f1c9c3504dad81fe36ae08180329b5332a40574da78c6a1afc05740b5816a328c1094da58326084a6d1c4db072536861c08d9f8b9e131a6cec06b0065366e35d80b09b331a84393838c9b2f1bec3b44d939b26084a6cac7490875364e37686f68f0f065c3c34d91848a084a6c7c03d1b1b0f5c1bc4d8b832a00ca6c4c3e30b591ebe38587ae9b0f0e8c21e4d85895e130c2d64d838b86142424284c69aff329c20c8d7f023936066538419024235fe00786fa9afb134c1324d7b8aca1de63bc872e9af3015c03e483b857e085a406c0cd024d1f2e01a809a8f3f01441f383848f3b00f41bc479987e21d523cbc51d0df51e4626d85708f13015c05747878952135c248478580ae1e0e12280b08f0301c405e47778c0e0d14167476382ce356c00380ae8ebb136c1cb475580be0e323a0c0b10012084a34cc0f9022519661b2883a8caf0d9434c42038086080a2ecc5d90f9513ae2ef84ea89ab176426a437986ca0de21bec36506f90dde1b2837686f70d941bd45e98baa17a22ebc5d70cb119562eb8654871f175c32b438b86ce0e2a132c367071d095e12b8264871b0d9c1c6471984ba))) (q (q (ReplayFast.packedGroup 6 0x4827e7c67b1f9d0e7e008839e8f330edc3cc4f2380863c8a4d3c285134d36e601f8db8a05700dc6dc43c386d20f0a80bc48f202d3f662788fd89eff010c7bf4f81808a3e02793c3b71e4d3f061998fc09e270ccc78945d989ea17626b2cd6506f540a60bc834901791f3634687cca04f01341c042cd8bc60b32812c26f0389408e2918216a043190c2aa4caf995e085a80fc0f9030540760228201096a024428b847508f6326415e85950bdd406e3219010a033105422d50178c1214c2756cead1e493e6607e83f51f31405638d8d8e9a3f347c2b74c9b890a142c64d4f87809e3e1a809c04d01511fee0a487fa9e9701747a55011884a0534229500f893a3882806c3f10766116a805c5930b8640262768512a00f0af42f7500587ae3702801c0d50065400622283b09b170f446a3480f9b16203a7ffc0571c6d3ff66f885169ff7015457a4ff9882a10f27fbc13f10693b860c9849d1dc1202e1b8880a9f433e843584e3b80ae38ec57a4e2b82a203342128e2b1de53fd62e285ea904b0db41ef8443104912ee25d8d409fe70d9c20a83b30df53fc602e8dfc9fdf12cc1c14fed80ba1ab43938dfc9fd704e47944fe9808e0e02662ccc506f53e360b083bb082a3e327f3c0cd02593f9601a8d789fc70f141fc4fe1882a39c27efc51b0aee14fa7eec0510701095e1838de08303095c0c08e989fb703340924d8b86de01d46c54dfd876637f22b5c56b0761187e2fb861e95e3025c0498aed95da2bc27ecc1d50ab613527ebc2f30a7618722d8c5b10a023f5615385e886030ebc04a8301049d3f4e13781ca9fa3089c61b4fcf8b5e140c2f44fcd8b76099a12bc5b504ad3f2e2e68d028d1f1a3c15b83189f9317042f54fc79ace3c3a2ebc5f50bad3f161a082d29f870d042b94d5199b6329c10a82110746354277fc73f0f1939061de8e411b21353601e8eff1a863ad208ec419023a353404f4fc18bf2175a7dfc4ff1c410ac62e382b10be13ef615885c71a0533461db8cd09f770c5c229407b8be601ea7dcc13102b61efa7dbc6430aa11cce38f87329e9b0dbc1b88f4c9f6b1a0c18c4f8d9f1a116a7d9c6c10ebd3ec6187835e9f5f04fc04f415582aa3e927d6c6410b593eae163824c9eb701647ad4fa980e200ca7d3c193042d3e96025823101513e8e15c82049f4317cc41c4f9f833600ca7cec05f1af9360616085231b013e6e1d480329f3338441f680e49f2f1cc43608e968ec300543b04f95804613241cb4e27806e389a6bdc3b51af609927c9c05f1afa1cc436083bd01613e4603583969f1f12142724f8d8ebe1b040574f8b848a250265dcdaf01011e0e01d8dea8d971a8465487828743017465d8daf1af90e7e1cf800f0742048416086cb1f131bac10b4121858204ec0904f8784de070a7c2c0710eb93e0e0a387f49f0307e40ca81c29eff032c08780e8823b04e408e4f7d99aa027a7bdc4bf095a16b27bcc16112913dde2348da29c0312d411a8cc099a3017c65487271c0202c2138c1c7038a065c13885ac874b147411282c1074a1bf431a86eb024200347904263807e334439186eb0ee212840c982210a3a331c790854304c60afc30783249d531e6402f8ea90e613dd602e83f11b6e0e327b9c419026a04727b8c141082a358a751c4150e6e32a471b816100aa3a8a132c05d04c93dbe01a8e5f827e397a7b6c10507f53dae25a85549ed304fc7b3c43d1b7b36f43a94861821a21827b2c74d0e3e0dda7b1cd4d01353d8609f8f299e52027a32ac5f50ca93d7e09b87629ebb01341c24f5b80b61a7a58ec04f163a072a7acc0391af13d5e167812a9eab0dbc1d84f5382623c6a7a8c07107293d3e099815d10e53d3607e83fc9b530a2c13d81128e7b015c01a873c93af013c074899f805a07224a5c04707091d561db8754911f054c073488d8896172c3224669869619a2445c28906c1037e1cb83fc81af037c06b803285ef3614178c05307090b9617882f705ca267a170c88d05b6222c16b888e85b7223416d82e11295253e4eb892f09ee24aa4a4c0571b5201fa476c167058223b2446c88d12920bb44a74f2d844e089458540fb9e5a2c3a07bc0fb01ee00ca7a5c03900f93d2601e809c8f6f015c3db80b08ec7329c65483bb0ec5375e2528d52994b385465286bb0006375a6abcd5719b1388601e8e209e8f04040194f4589c20e627a1c5f51e1e187c39f87aa9e8309e42f84f3f8756153274cc5b51d313cf668e877c9e771c0c3cd49d78a0613e44eb4d47807a351a79cc3ab1e6f17842ef856e9e6b017c02b8ac89e67015c03f4f3180e60e5a6adc04f01c5269e1d383ad050e01dc3e94117934e22f408b88f6994b38546528d5a9e5f35ac04849d39e5e274c4e8850113b1274e27f850313a53cbe496892f09fa24a2796c3f116253ab675686b29e571ab46b64f2999aa10ea793c05f04c93c9601e8eee8e9f334c220443f8e9e10fa3acc3b307e21d62791c11104d6038a790c51d042d3c7e18280e69e3b01741c64f1b807a026a78cc42b025133ce2348cf30b46326278bc0330fa6077c14a45fd8bfa17fc1d84f15802a008c0e54ce580d61d724facce513ea0e1276fc03b09363b7a600c36518013c4e2fc87169e2316e421b861e9e1f17d41c74f0d85de099a785c5910b2a11a41fd828b04e913ce785892f125613cc4944f0b9e16) (ReplayFast.packedGroup 6 0x3b961fd85a31dc945266e28452a28f122c27351458ba216b28a1ccd50881405637d90149baf12c46eb51418f92027a89fc031202e0ec289ec173017944ee3758ea0a27318dc2aa513782ba3dd289ac2bf025944ce396875b08b144a60d0837a81e7087489440c981e60322898c42b02e6049a897c1731fcd0e8601b83a0a25b0334833512b8326146c3b886dd0dd6150c0d382e3204544a61609022a19b106409a90b6874307c41d04eaf86ce10547578ff09bcb00dc6f24d7d8c26433265dc05d03e232ec6be4d559afa355429f51278c3611026cacd7f1b2937960e6822d1bc944962ca83faa247382455d51218d6e1d7a88fc36d008e1f4a88ec4870a621644263511b8926252a88cc0fd07fd408e0c99022a22f0bf409550d984420692438c22521b1046e438811aa22b166c26551138a4639ca58fcb1f02662c0a5ecc13f17b144460988bda9c0b03e4702510f87e20e2a5cec13f17393eb64e18863080e2762318c6311f5934362cc8d0ca21b164c298510b87c2033c0724a2d84de28b2555caab027e04c4559494f929e27644ea84fb125928b60278a2ca213173c1f685a70995047e08d811f001a0e8c10b5107917a13fc43f51059da204aa881c31501d144061db87b8a1030ef43dc4a2d86f60de424983d1210125360358394921b24340d0894c873b0b041cd839d196d28ae5158a2d0b5943fe1d58452a1d3148c87450fd9c92026a87dc3bd021a09143db4c0f87761ee25ecc13117b12e966078139174935d66ba8ecea1f30c1407550f78e4a1aac57a50f58c4e16b255dc6430aa516762ce83ec95572aac55d50f382c23ac2878c33f0ae508566518214a1df0d0c0c14f278e4e3c9a876c147101943ae2f085dd0a2943a601e90bea1cf096c12f81c2a1cb056c86c50e3877a1d02870c1f10349437e18c85ef0b8a114a86ec7fb1cce38a482e50b184b642c286dc1931e4143661608f21001a046a86bc68d1be141fe2c785990bbe41fa86ac51b093215dc6b250d388620ec26bdc5771af535466a88ece8edb12843b650d187761bea844c6132111433e2d1864499af15f466b50cd8a3615e429e47b980ae1ee2865c5df0ae94326016801b01d542262bc9088a18f1ca47f850c58942418e2bc90629c1f124c70750c3844e1fa2678c51b0aee33c2860c227180110d621a80a0a17f0ef485ec2450e831d0404e50bb9bce04b285cc6bd0e561e62793c51309a23c9a850cdcd0b92145a6e6c5170a2a12142664d51a1421c6a25cc2c1026e35446e644a9897212a42d650b78c2610f282bc26f20ad41760a4905c9507304454150a9a1520fea85ac1310311412e215904aa0870ecc8214f6382623d8c859452186e6065c019441b8a42106c37d50b382623952858c2ab052942b61eb90aca15f0f5c20c813b0c3642b621f8ecea157033c1f650a9878a0392853c71b199d42961f781592031428e0ec82068edb0dec3b68542a1431c9c7f8509f8a363f8284ec3c51932038a84dc6c71ca9426628d83b50df5425e09a909588323af203fc07d00fe042c0f489d6901f013c407509382a2339a752c4151d491d3e3a78720a1231824168503f82660b0481f508f8e4a1aac41c4ce7859a03ac07282af19cd42360cb84908a4b086c77b42c3858204cc45842138422084c16185250e89422e26d8398a113146c2a050878cbe1832842c1c9005a03aa841c56d07314206075802d039539960a28e64a0ff193434a43a5883a0e92136c41520190446088826ca0fb10746fb845aa0f7334c7594f738006329c7b9507987ae106409a8eba9d2b0a2c74a430f867a0c3c1ad4be9894212645f4418185de060283bc6e71d4141d612d825f039141ce13f8206a0e3000c7b9506f84b6097c2cb85a9098a0722065c043021e032c07241fd851205fa0fcc1fd03f20a52836c2bf043141ae3fd8aeea0d30fa42d65067828e04aa6adc3f108b509b61368d5a8213043c0658108a0cb14741108da4a0c7146c6b24eab87ae106409a8eaaa0c3106409d83a49daf080c76b839686830d041264d09808a07f4684505f84de223a7ddc2490f01203e04a81490ff60334075816d02e2203a715c41920bd32e665c8145084a3bdc7dd8e2aa0bf04d421d44dd83f6137428a4f8784623e1a82ec42508a5416e3b8854288b7057420e845a8faf3dc430d87d6a0b31c1434b5057819a051c6ad4129884a04a2762c4151d893f9e2158fe6a0ab05147ed418b827a062a733c4251ccd414e1aa818aa0a3025403280450fa506c60e081b09bdb00646f6504fa07604ac0698e08a09b106409c843ca09705cc05e8021025931de1d58550982317842f1807107312e76097813d173a1fd463b4c05980a050c6085049878a0fb26a1c0a11a860de2729c1931ca5411e09f8dc0a08b05642305043883a1bea738c4150a4639c2820c05d1af940fe20e815d023d40f612d825d064940ee130825d025540e62498de2a06f0f5c6a35035819a051c027826f01d5379e2178de6a06705cc3fd4d7b89a635ea681c5d11a0540c62c885a1099540be31c8f069faf04fc7104f9982023e62662c03f1989360609d8d809e0b0eec7824da7826a369a362c1350d893de62db8fd69c830914720411d827204727bac3b31ee93aa61db8ea885cb0eec7bc42db85ca0b6a76fc22d1dbd40b601c8af483030a740c041218832)) (q (ReplayFast.packedGroup 6 0x4d46ca437f86da29dc0568a7b072a3d441c9807516fe12142d6842907623b643018e0918e6139c2398c710976056461282211c81045e1b68a77015a29ec1e2837f00a6350425d811709862b547c8806b1a5e118c76c8f951936035c048437f86da29dc0568a7b06fe118c1e583b115aa45f48c78d771f2201ac02384a709be142c048819b01ad0dfe1b680ad234e0b346e28391051e37cc1bf8efc8797045c1e583c507de0db4231847517fe37cc0868c5f015a0ec4612803707a229dc53d84930b9e121c70485ad1db231c4263860918e613bc7f3819304422ee420c813508761d443a686dd22561ce486c81a7081a07bc4fb411787960f141b68a77015a29ec6ef8d41097631c42618d8518da3a642318bff07623b64086860918e63f9c2bb8bb910c6036c08b4e9994f629dc261805306da02b48d382cd072200cc264882508f934be02983811a820db4035839519f20b340d691c89a0334bc61281f11a0134be01c81451c3231c405f8cd90e4a1aac5bf8d7917fd340601c8d011a5e1c943558f331b7302fc5bf4d2f9b7230940a28e189a0300e463880bf19b22dfc8ae872499ff3cf42c246258bee187479d8716830314040d081808c430ab47e545898c42162431249a387e2268a4fbc5b51a5e3a624ddcd0119fd26de4dc89b713ee26ea8e5c27d051e044a8e4c047236b01ac04851a58942307a7e8c2231fa126e632889b8a2cf014c8b3504386ce410a749c4ad236939660668e928213109c72c406780ce04227e7c2a71f9d0f2e08291a4820304041e542a580720a92731c0971cc509c683a8270a38f180c1d851c58d361aa27b9c15b07ae106473e8ebb1ee61d228e1c0cd1d2607e268acd151e3532ee01b8cba9c9339247784f9f87c635c277ec4851f3d3a8e7518f8d0d5a3bf28e0cca9223546fe06681450856056409351bd82b23bca076c5730ade090426880eca3770eec65486fb001638da76bc06b1dad42661b39098a37304e41de815b1afe1ab477780010006369a8dbc2351ded449e2529126a36b065c27084909c8f391c1c051878a46461a659c03719663cca8d9c5a7098d46c611a854ea35f347c12551ad8ade347c69351ab809a3fba8d4c0511fdd45e62098f289bf71ad43758dfaa17b08b42bc851b22f13e7666e8ff5070d1dae01a82270ed53e5e11390bc81a73e5c7ce40d1884a034c068812a81a701cc01080d307f60e52068c07301a238a2327c02100e2193a714c0731ea20e54010864fa1de193a068c4251b8a0b342298e290c9d01ce03980d1072a041432751a787263cc46e251a588d637128d1c28b049546866228c430afa31228cfc5e70afa27623bcc65108b115967ce87790aee134c28d83b50ac946762e48d130999466e4fb89b7137b27dc8cd49b9937a26dc4fb89b8937b19d433c86711379466e33f89f893ef1a0433b89f6937319d433789b893ef19f44fb5199850e16ac1fd49618cea19e44b05197845a305a6dfc03d1b7e0df265cc3e719714656358871f1b1d464e03c80c48ad315a40f29146a323411c09f8e870ea60004833c6b71ddd403621790669b6b37f46da900c8f3f011c066814907ce1e7c6dbcdb720213d762498f5c831f0d540c7518f808e35dc1c085cf231b121c263517d8a5601ac7f4917d078a0e52651c42b012e3d5210ccca30431387611b8e1ca31709f48a35187807a0d9420c9186a31316b41f183cea30f1bec3569176a30b005403a8dc90705460e2e285f0a3033b3c87bc03900ae43da841cd771b3e3fa2237c46f2105052e0a58fa4a2ff078424684e8a237056c75850f9813e1ad4359877119a6361e6c385429eaf186c117809f0d6a1acc3b88cd3087a39741d183d12236150a6dbc153019a43e473348b187760fc46db8754915f0adc2e188ad8d2617ba0c0c67d03010b866168229182d07e60668111012e16741708ceb008a35ac45680e1021e0a540fc8195039200cc2e7880a915b03346758e1120ae0fb41e38f568b3b163c2ce42e18b56165c1f642df898235da16dc2e105b60b7c45682d9115d0b7e17582df11613f4e0278fd2892314a42485077a0ee1aea8bece8b1aed45ee11390e8a2f3184c3e8446588ca0ec28bbc139013532de02b815b1b4e000c3dc46ed8b8a17ba366c6cd0dda32da8b7c071072d028e142827922de028c25a820aa2eb165c2d5825b04c20fb407540a384be096c11a8e190146072a8b9c25f04b6013c0e4517183e227f28b7c25f04b6012c11a81c2a2db0a0c1254fa9812a097c130836f1f5145ae2938f02a2d33d6c3885167850a09e4105825f04b613040e45165843e29228acc09522b10c7e119831ea2bf014c119915ea2a709e4143825b04c2454a8b1cca320c9268617782dd134101060498040a07b024c1b6804d0fa501060208d9ca077054c81e4ed185060a1c12e8261024a3b4481d5161844643a28afc25f04b613040e5515d8d563cca81ec643207934a67b18131000e34a26cec25f04c20dbc6ce515b9fee294a8acc065223d455e215812ca2a305348a85155a2a228e28a9c11301c54546212903aa29f039415780eaa29b381c31e8554a29701c41b780951ea20e5c16684df1f3d449e2588df8801f04c40074e558d5a3c926c0c6d10311003e6538e73001e39521cecca7044a0e746c05067819a0b2c8334e5d8282449a3b9ce5d0ee5) (ReplayFast.packedGroup 6 0x2132436c6130af221b280bc0bf16de2fbc56280d1186204347548cb718662ea42158f89182a00dc8de87b89f13024c1b6837e9e670fac17b4ef381a230c405f8bef23022dba706c49d03e23312407c23b202503460688b0b01862fbc56287cf101e30b2068c0d10f9e3832068c0d10f9e30b2068cac501a22fba706cc2d01822fbc5b78475186638347548c2e9c1b2fbc5b784751866383461b8ef30d5a3cca79ec0571f19398601c8d98981f05846074e0b807a382c71b480f81a22c2c23a8c33007202fc71d8b6e81a3005c04c8f3d185e203c61a8ff7186204348c98f8501a22ea46dc8f8881a340cc068480f9e7a30bc01c8a4f149a3fdc6188e610d6217cc38f8af51af21e74815800716de0f4460a880f17523d8c7c4c4751865398679e8c2f1fee30c400b8f1b1ea604bc5d484251cce3d5472c8e609e7b00e477e81cd18661a8c23a86af1de230c2782cd1f1e0d3bce6538ca9002e05841dd8e371d6202cc0038c2f21662ea42128e3f048a30e2706c03d06ca30cc7798c311e0a30d424c8e0d1e793d962128f549e7b30cc7798c3117de0304799c0731ea62ea2782cbef002e30cc035839507de339461c83b90a3641f40688ba89de72fbc01e813f1d853b1e01e8d8f0e4a1adc7778bee9d6f030c58540ed80be0edc0764eaf8bd633742e0854c90673bc409f88329c9b06cc3104e2983ae00ca244c4890065387630186629c0f14747c44db586ca39c26d5c47900f5332604a8cc89b0f2f945fd8e1915f903fe14c834b02fa060c69380ff025533fe15b90de98e731cc704863309621552639c54f0aa212c425290f498e3306c62c81f115951596122856498db10740ae83b31ab636d43ab80072135319e244819a98bf169c2d0843098ab1d2c0c38d8697d300dc8704be786ea2fa45f38c1298930f5c7b284408fff333c3b6872107461ffa3b6c03f0ed924261d98eae91d7241c475855d1211123e018819b0b4e168424790d2984b169c2c983ec97d70a8c3408cff0bd12f9e5f38beb093a302a5f3c49909362f9a5ffc50d1a652b5627c855915a92ee616680330722041c1ff4b7f8aba2b561c785850f5b1dfc3d64a7b80f2044a36bc1a1183d122e0a78e1c886b0a2413d8204822f0db475c8e4c80f7045c03d80c315a902b6366875280f710d4624811717fe04346d58c5f06da122c63380ad017e2dfc03d8c2506fe2ee4353c1350d8a056c00181890dae35e21bfc42b1de639940ba814b1d8d01ee08b80bf16fe2ffc01b8d790d4e1cec21a8c49022e2ffc0868dab18be122c63390270dde0f441f183eb08160fbc03d837f18a929de11a84c11b960f8c1f58e06886b36ac62f811717fe030c05f8ad523022dfa0b5ceb90a8e37d208bc1171b56317a08bcb1b022e31248ca8b1b02d6045c78d8c4882d704fc5ff41179636122c6338a77015a29ec1b680511b56317c0b5811718aa0d9c6368b7f076e12ec7f783810706309463883e307d600ec1168d71085217f41d8823d0a32204c0c98c73049e364412286eb1b26251c35a843498db315402880c109763fbc56a8c2518e237945ff411780a231b45bf8f51022e0e02636c16b163646a4638848b18ce01441b68a77015a29ec25d8381070630941f183eb007608b46b8842907623b6428c90bf18e505ae0b58bfe94f301441b6838107060f8c1f588131d6e361213bc5271be905ae6368dab1636122c6338a77015a29ec0b58c7104ee29d6028836d1aee0e042e78eb907c6393213bcb1b1b56317c56a8ef10d6217cc41c81f11bbe30920b5cc6d18be122c53c8a751c522b5477886b319a6201435885f3006a04fc0868d7915ea20e43d8818900b601640f9832d0d3e09dc38886cf06ae05ac30d904c9c5314cc62f813f00a20db40568e29184a08b41c0918f07a245e41d84ea38ae615bc0f284e89c53317c09f805106da122c6338a77015a29ec0608d7707022dfc2e784af07c616b47ab842918760ec480685190a5e2ee48dc8c729b57122c23a8c669a5f04d441b4d01877604fc751448b88aa122c23e474d80a23a2c1c1448b97fe1d3462a8455091631cc6808c6d19ca368c26d875d1f0a469c00a9093018934063a68c550f9e31240568d2f15aa36ac5dc84251a0238fc58d8e1f18e136ae3e78c491a5e2b5401c815d021a36e458d80bf181e2dfa697c74d18aa1f3c624845500d603041ca83ef00e634bc5dc40738ff6399c0a4807321dd34be0608b7f0776116c3ab86af01863d4c58d464f8262193a245c5570e9a315422a80ad0f9e31241b280d1177205742458b1b00923bdc0a880bf0186086c5bf8ad51a5e015c7ff86c11b55193e3b186ad1ea5122e05684550e9a31542ab80d117721f3c62483651ea6444c35640d186de399c212814900e60ec471480d10c9e18248a483970c86122a6dcc15d0262345c7a94dab98e2146c5bf874d18aa0ee42ab836f08aa02b437b8f0508262ee472c880d076203347338183202e36aa3a6c74d163636e47548bfe8e9b2ffc77e8ad51d521d3277ec0351b313a6602f8e3c9b2b08846c84d2f9c323904612474d81822dfa245c48b0a610f2e12480bc80f70174086836d14ee29ec01b83cb082610ac2148bb91ae204d4636843b03e201ec3a643cb94ee02b453d83b10a323824409848718e231cc2d68de5076a180c3048b1b08e639940ac8bb90832)))) (q (q (ReplayFast.packedGroup 6 0x43fc23b81131f6e09c42cd87cf099909c6046830d06160ca487f826f01aa03740e885d1055e096c0cc8d5304e2131a043c08d04de035406e868b06b2038443f81d10ba20c341578113011e021c17a84350a2a253c544819911070e0426546899e9a1a2243fc6931be11f1610f8c1a8dc7122c80984cc8d3f0cec6018f168d130db41b988bb0999187e05480c48b7b0cfc3448360879f2c6c3098b1683a30384046830906160374054808d03a20abc12d8ec70b7a37c41e78ec713a62c522dec3590d26274c19e8b14879f39247fe426381b23c442fa895a83a3187c2de826303a20234184830b05f60abc06e80d504de3b1c34f851711221b8c7ed912d10fe02dc1e78e7b09e6304c09f8c908dc72f645d2469f81ba0e14046826f0c3e16f413181d106120c2c17d830d055e096c448869f0dc6145c62c46e38b7a274a34fc9d3027204fc34f803d013a1ac438f8517183e2f9c75a843713051a7e6048b9f1b020cf230fc1d1011a09bc04c89ba8b8f17dc0b28f3b01b116f664f85c7011a0abc15885ef06b21a240478087086a144a246c945185e261221ac08d04e6035406e82fb061a096c2f090b103c20f3c1d7860d10160bd449543af875e3e6a1e7c3ad074e00ca19ec517037a1442131c2af1c4a023413988ad04c60ba6047851685cf23a433788e684e3023413980d501ba0bec18682af04b6066476b9119079d098e06a808d06160c34131847519320f248a44263855e098c146847b06c1098e070808d06160c34131833f0d1611d4693845284c70234139808d061a0c2c07083291c4a252c87f81d106120bec157810b04b60ba41b9827101ba399c77b88ad05ce066419e833b0762107c0438373006602f4246839909e6307c13184351812321463e8bc9171e04c474c4435983e10d45f08c931b72304a21ac227094225bc4c0840112f1098e59e8263164d06661b9825b216235ac0cc803285cf076c10342718b420dcc2d3804504e20b9c194c3ad08a50ba66a983ce85cf01140458e12858b09bc0cd8ac483672cd40d98af9027e2e8a0d9c1b316690746046830d061215520d9c13502722c0a0d5ca99162a07c4583408d855e0234144835a82cb0cc416240d985d2187a046c16509de0ac40b280d901aa30ec0d984ef055e081c3b3808d011606ac0e0c7c30f8a00ca0d9c1b302ca13bc06c8c3b01c20abc27d81d10ba2340c75381c1090a37247848381098907464e9816582ca06ce348835e82cb0abc1738ea71c52036461d8c39067a0ca461b8c31182a03841af866d0d2623040b2889f10de22ac45488a3114e16f40d9887d1faa1e2c6b385d71e1e115422b85570ab222844528c990b4e145c2734165855e3a9c45c8329118216dc21a88cd116a21d446881650366220a0b2c2590baa07441538fd50f16359c34f85d702be05945cd4435918216dc1578f8911aa06cc44481d1054e3f543c986e314f607da0d9c1b3011e10d27c4c55d0f8e3bce29b87ad8f5a1602763c08f02250b9e0688c15187603641734eb78b6616e44694e5f8a063f52724c6930a2d38a606c8c151872360619e8fda987704bc61c833d182a3f6c61d80d11b022bbc09e8b9a9b0304cc09b8afc99fb065c2d64c3b855e030c0894c39855e0d6a61bc2af06760d6a25cc223097130d619e817e98070cec0f190b0977f04d45a348c3877a146c7cb48bf918619bc45f4b1f977e2c7c57c4bbf98062efc09e8ba2980704dc0988c02985b12d428b488595e21f0a173c8c111660b9c44844fb89f6221446684f9119122ee2a88c7719f921fe19e8c2c89f721fc27d88ba879f0f3c30685ac9863177c19f90b0985f0cec2f081e5216130b60bd89cfa20a0492495c1e103ce2b123ffc1410456186c3ff44f5925a13d44ea44ff89fe24ac27c89ce925724a427fc4f109fe24aa60ac2af06720d6a5f7c22f0c3643e25b7c339059d2c2e0d88d02958b037480141db83b638a253cc5e713bd293e0ad87631b01213601a8e488ea7058420a88b0873714bc1d840dba0ce1d4a068c0db1d6e0344618839b1d8e30b21cdcbef01b603446188ac5161604fc4268d7705be12ec2498c37186a0e6c61c851b0aee3f448a0439b81a230c41cd8b6f01b6011c1c083d1232230cc4268017149e293453c4ac58186036a426cc15002e0e6c5b780db008e03446188a4f149a04fc01d8eef0d660e0466983d1232230cc53a80d1186230dc74d8c3a8737030406dcac501b62c2c01a80d118620e6c6168bef1dde04fc06286b10d661ce44028cd3109a30bc7a883ef021a1ec4651904708821034619867d187711e461d4ca387a23f725d4c0530701213656280db161600d40688c311cbe2fba3a1c61320990e6e5f780db161603447fb8c3081b72b1406d8ef31859036e37790270b9e0f4456280d1186202fc5f78b6f109a0e6c1db83bb185e30cc23c80db18760d7c2f58c350bce043420889b30e861d2c4ec867f0871213681383e301a230c45f78ac5017e405c617810d16de036c65b8ba90dde409c2e78093149e293440783ef1e7a30cc6518f89022e4632407c393072a12140f385ad1b9210bc2978f5481b72b145f780bf021a2dbc02b86ef204e173c1e880d11862293c52684bb23560f8c6b880db18663a1c097880e81b70f8c61b8c1516de024c5278a4d08523b64127823b18720914110901301b6) (q (ReplayFast.packedGroup 6 0x73c87142f580a20e041e8825d19ca29645208e33027e464451c8f5714ca10ac89680d085cf026406242c5858a29b2138ca6d04e20b1632b8a5284e329b411081930076027435a86eb1d42090435680950b5216941b6827114e214c41d8841321320abe52c8f510f0211ac8cc4271818227f45208a6d1f0a379452c42638186028a0e1c5a90b2e097c12d81c3038a014c26242598a7e1da466d8d9083ef00f486a41d3944a0a0c143825d04c2029c52089cf1d0228e20e8ca7109a629620e7ca71048a28920deca2514a643a45064199892645ca0b2c29d13ed045e25e811681b3089c58640d5807a34f41be4087855e3b1c043408d885644b2043c08d04de037407081d10ba20364242808707021332043c1d1055e021c046830d05f60c2c18485d110fe03840b2826f03320d8419d80d9090a0cfc14480d501ba096c7668c670aa222ec2768391075d06662f0859b21d6253c37181bd098d0366046826f01b221fc0cc8515129e087c60f419982ca0364070887f03a20234184830b05f60c3428a894f04de307c0cc81bd04422cf20decc77225a06cc0ddd0ff1f6d0666809848b06c50596043887f011a0c2c18682af06c20cfc03d8115917e230206cc08d06120c2c06c889081eb0cec1b040d9811a0c24186896b022a21fc0468309130e0454046830905f625540cc8115011a0c2448a85f704b217542dc8437011a0c2416a82a703760cc40b287070e161e9406c866f037a30c467981cf0d8603d44bd41bd811a0c244c441bb810e0234184830d05aa0abc0de8d2d0bee0b9c4748f111e7606ea0dec087055e2f5a0ddc5f70cde3c443cd8d670652238a0ccc08701c221fc046830905f60b54157890f12e6254415385f7037a25dc33781bb0866066438287ab1f82115423e41bd81c2023417d830912a2096443f89730baa021c16a8c3119e607dc0e7896d11c20cc40b280f520b106ee070808d05f60c244a885f710fe25cc2d7808705aa0abc06c81bb0f35045604380e110fe023418482fb05aa0abc08a81bd03a6243c4b989511f9e16bc33d8eff01b1074e157808d05aa0bec184887f01c2021c08a81bd0b72074c67981f704c619ec1388fcf0f1a1cfc06c840112a509c648585c711b1098e2dc887f03a2023418482fb05aa255c4be82590bee176c1df88e502ca1c1c385870f0e6a1e9423f86230a66174413783dd06ea13320fbc33f08da09d48068c3483a716e443f808d06120bec16a81d312ae263433883331e8615742ac848c83a719ec13187a10f3634743818d671f9e246448585f50652059446c411581c221fc046830905f60c3448b898b12ea256415385030b66074c4c78675022a1e2c2f441d3811a0c34070830912ea21fc4c58cf3080225fa0dec437121e25cc4a88fcf0bee1e2c0ddc7030333059469688e0810f038443f808d06120bec336868b010e1e8c43d8199086e22840dd85e1037a243c4bb897312a225c47e783330ab23f1c3c541bd86120bec186853914de07dc63b912d147506ee45080870f46066421b887b0d1602341ac866d01c221fc18482fb05aa42c40e78e2500f2074c29c81f70376248c0de89aa837709c42d789eb03763c4c4f28705185e1eac3e3899484e317dc30e86250f420ccc68e89eb1f9e24d20fbc13502722bf42458bfa83a7243c4b981bd9f9e0a9c2818d1883770ccc2ac8f130f5e3c3a0ccc08d06b203840e8830d055e06644178831037a24cc0dd80dd01aa076c85882050b36022c16241bd811a0b5418680e10cda1e8c0cc82fb135a1a2c4f682710dc221fc4f4887b06b20abc1538503022601e40fb81cf03a642c42f089e68333023418682fb13521a2c046835910fe0c340cc89f9037a42c42f1840113dd06f6148808d061a20f441f8309131e0abc06e80d50d3e227a0ccc87b0f46021c345808d06b219b40e8830906160b5419985f9022a1e2c0de838f0f561c147898135027210d417a819921610bd62e8859b141209bc3714199811a0c3417a82af0522044c046826f01aa0374345835901c207442e8830906160c34157825b03321a24371869f0aea2c1221ac68b011a0d642f08434837b21fc046830d0aba15640de8477133630bc4f841bd83a2023418682af037a266449c81bb03b2023c10241bd84b630bc0de891c822b1c0c6b3811490f71e8c043808d01c20c344ed843713851e8e046830b117a0234185830911221e8c04682d5061a0bec185887f01c219b445988c10bee14e430e8eb70b5e23123d1c08d061a0bec185830910fe19b434588b30f421e8c68e877f10f607a443e88871f9e083c4548c2f09f62202443c08d0cda038443f830b061a234c23b88c691033f3c29c88c911aa15642c0487d912a3f3c44b487b8f36359c12d82af011a0c3417d830b061219b41ac868b1166220443e889910f60ccc78781bd0ab2224a440c88711ae06f419985f9071e1564465487d8f36359c04682fb061619b434588b31142222443e83331e1e30bc2ac888091430abc763487d841e21f221ad0b103ce10d244fc20f13390456046830d05aa0ccc2fc81651e263f041c7811508aa30d44758907185e15644814477811a0c342d98e5f13b509c62fc87031ace05947898fc104e223fa194cf131f8209c608a84551869098e2dc8262810f021c046826f0d160d6407081d10ba20c24185830d055e) (ReplayFast.packedGroup 6 0x3d720ccc0e501d209bc0ab417b8c1e3d9a08cc44b07d9032629183b50ded028e112819309421474667876d198e1c8c1718e068113087c874407f99a21ab2025c22d1e51010602589fd008229240228a41002e367452c808914a60a0c143825d04c2030c0608a0d144a00f4719805f147209c44e786bb025e36ca025ca4100f20104524804b14da028c506808914a6097403f8a5f1cce28e40988f530d6217cc0648a590d9238840f48198819301e40208a49009629b40518a0d0112294c03f8a5f04ba399c51c8f530d6217cc027801700720dbc7fd87d280ff01e40208a49009629b40518a0d0112456a025c0411492013c0208a49011201e4299817b09de012c5068a5304ba032452c8a4100fe297c23a8e6714ca28e41d98f53083a1ab484c82a480ff017401c80411492096c792813f0d6238846a585f309260f4403f40c980f2012c7d480c4809714cc03c8089008229241428283009603240bd811909b6368c7c2824b0aea3ddc8cc41198082292403c804b01920a1412f828704c202fc03b83af023105ee1428279041641ba08cc041149202245298a59009600e4142828304be096c512824b076e15c426882650e521cc438e86c106f6124c0e981ca81930104524804b012601e4142828304f20a1c06480bf04a6073c03b87d31482044c08687b2819329c428d80411492012c049808914a614cc1b285a90b4a0dbc7d487d3144a073c02a83bd0a623d5420986ff1b3502260208a49097602248b38279050a082c0e1821b13fa014c1b680c9012a1f4c02a8119141a00d404e8ba11481046605f80c98082292425d808922ce09e4142820b03860a0c143825d144a032411880a7149a29047688a3902f6056c099882881930314044c04114920b7c536836d20a212ec53480530b52165c142828304f2092c0648a41002e367488f84e9011215d44a786870bd903261428283049629a453887e1039e15dc7c881d1132d01060ce80c90232090c12a80411f221f840de8e17047906f6121811904aa010453880c9043603040de425584aa1aec1218a59023203045388e971449095608c82550182289212ac6e7048629c4064821b1b21090e08c80c90436090c506803b04aa45640238a251482005c88f8d9d00aa296413886bb0d5e3bbc0508a5f025e04c48aa4271876e09741308e37015e446c138425584862834529803b0232032410d819d04ba0984060809d144a29043568ca904aa339452c805f1c663ac47058271947205648ab8a6484ab16a42cb828504f229a410384cb03d6274a121c0c3023106864dc919b1381046608c8a6913fa032410d81a114b2090c8cc8f511b460b1406242438342296408c8a69050a067413c8205048627f4529859704f216ac143847514be0fb4520811307ae2182121c9fd0b4a165c13c828708ea11e452f807b0bde290408985170a2a043425984db14da19144368a70834304645348285033a09e410289fd0b2e0a0c2cf828704b60e240d08a6508f217bc1b08a4102262bfc086855710c6216c432885f0b6a2faa0d0c24314a60a1c2d5838907fa27f41b3811914d20a140ce8279040a096c7f889a307660fc43948927034227142598a6d0f9e3a9452f4243850e16ac1c483fd13fa00dc142819d04f2081412d824314ca3fc44d183f10e52249c38e91288487090c23a8a5e848727f402e80371d9e1c943558af5148104660ce80c90b52165c27791710232131c2a584ef0b2e16a42638533050a09e4102825d04b607ac4a787e10aae247c490892d126224bc2dd85f705c619ec2c1861d041f1cfc3bd41eb8b2e3d0208cc4ef050a067413c82050b2e17c44e940c9833a16a42cb828504f203245348207023229b4263849b03d645c4110891083d70324534811914da126c0ce85970b52131c0618a0d045a259a08cc279033a0a140648207023207ac534859704f217c44a741eb8b52165c14287e109d2149c035854f0996290400b911e8233067408c8a0d22ca064c13c82850192081c53491711cf22454142854f1222149c8a384f11225046613c819d050a03241038a69018645c408c8a39050a0a0c143825d017e2904512824b02f6056c46d88d9041e237208cc0c3019229a48b8811914a605148094119832609e40ce8285040e16a42cb828304ba0dd424e84cb124a33142a7820f0a4e093448d40c9833a09c40649165043a283424580d081930bd4506803b04e203240608e17144a06f4538809d0a4e33943568cd114b1032617a8a0d007609c40ce8285050609e44fe820505f629c41268ddb144a0abc53885230076064c4fd85a9050a09541c4836700ba0ed4276830b14a6351c69f809d03d607bc35a86ad0dd61c9c37d80131ca6408c1c683c10232090c064430b8966144a17dcee71982383c52942f584e20a1414182870126030c4fe82f5017e0b1412585270f2215c42b980770fe21a1467487d285eb09c406189fd1e120b1653880bf144a073c02b83bd1d2109c6536819d0b52165c1108271141a0b1426680bf0442294c25087f3050a067413c80c3040a024c14182870496250c0e78e1b00ee01243e942c5818627f453685a50b2e09e4143804d207a404c1c080bf00aa04bc1e88a41144a113452f8e8714ca11e403d86450226184c086885684e329b413882c5144a00ec28e82210f9e297c17382f514e2))) (q (q (ReplayFast.packedGroup 6 0x16020c0c07b0d0220241598bd6822304444168687056e225c415411180560aec088882b0d1a0c62088c02b089a208c40f85590c1e0adc338832b0d262074404853709e20cbc3d68f0e8057208c3f6802b104e044441582b70cda1a4c3438809105a17d4197818111162b5440f41818056209c088882b056e1a4c4048687105a0cbc2fa87ed10460a7c33681810e6a1c446b387c7071e1fe42ac8881103d060641187ed022220ac0158827056e1a4c4048687105a17d41978181100213bc33682d505e63ef43f881bf0a26220419a87f883030a7c2dd82ef0de61cd2088c02b104e007401787cd0d1a070c86b80e880571fb44118031003a179428181110a2e2074015882b030201ec3408675101220b419f835d1002072436b4181904619b434285b1105a222c3c585d9103d00ae40e88230a060ea430782b70cf63f3c29b854d0f2a3034015868b101206040cf82dd10021fc440183030eed00ae411882d111600ac40f8559192d04463f6882304ce044412988090efa1a4468e8fcf1055099e411807b056e19d4415882d0b920104405425390461fb428183a706e200bc1b7866d02222024348868b105620b47e7878b1ace1f1c3fc833b08f20fe440c82670fe20a9c3ee80bb04a605f41ad830f222d0a9e19b84570bad099e29c8586822319b43f682a71046140c1b983710082099c41585c90d0a20b419781190f2a30341ab85b3091a16b431482d50b92143c40084cd02221fc416c88028b67208c1d485e11e6e43ac5498559103d143e16a85c905ae0bac40187f10a96044208cc5e90b66046440b4267869e0a9c2f2882306e60dc43078fcf0a1e1a543c687950de2303416e88030c0e341444385cf1002205c1778266912f170440582791f69225609b8b9a91270a04146835a82330db41b8811891170dcc1b7802b09c9222611180d08bb31d942ac85d8899b06fc2664705807a39ba015c3a9003a00ac012802f06de1c24382856e899b0dcc1b684cc910f0dcc1b8825b2289143e2ee85df0d290cae287832a8b7f0dcc1b787a2898b09fc147820a86570ea41b9836d0b7e170c0db855109890b8e15b866d104e200c40082e302c90b7614f832b05ba1cd2440c4ef056e19b41b9836f193a14242ab881d1de60e3a412c32b05ba0d5a2dfc37306da209219ac33516fd0e7609d839c84cf16fc133433386e20cca064c367019121861a7886090ff19e44de487d8766356a43dc03d06f50cc61e48330856f183c15b4871844a4392436c27d11150e7666d839c90cb43ac57f48619372466a42dc1351ee520be2ee907e88370ee420d46a58756413a2e2c14120a511361b9836f17fd0ade15b882700f619ec41142b78b8a20b415b844d1011191e0b38b9a8b8b20ac03d8671104511362e2882a8387007401781c30dda113435245c5905e01ea226c36d06e211342e243058b9a1804182864690af172c69a44cd8ba213322e2c5c507d920fe2e085fb0c890d76186835c907b0cec878483181b23112417c67f104504662e581188b7b311c1228b70856f0adc2de480b8bbe17ec40548258b86132a3f9c16119551d563aa83ef1c951f2636386e710e11ede160811e8f670acc07a47af9aea07323d5cd310a991e9601a87b68f47077427646e1896a08e20fac6e103e91e8628d86fb1ac91e6e1eb825487370254214839a8f2309fc6ac47859d522caa333ce8f0815188e0a986228cab039c85580e28b6f1c2437c856e8b1733744a7453b84ee0e0a244c373091113d627a89d0881b1ce420644a3811e199a228c4511b61094e13d827d0176167c12984550aae19520cfc19f0a7616dc28085b10f261e343a3873f0946162c7bc41118c021932016cd09005a04423a7c3c707d91cd633f83568e1f0ae438747178a963582184c3171c990aae155830906b51c3e07c8ec68e17394405e429b85363f3237ac6f51f991c262b781e50ae51c1e260854e8e0b45fc274837300651c0e293856e87c30f841f48d228df712648d241a5807e069237bc7c91e011b8e11280d08d9f0eb466445ed874e17b2364c2330aa906ee32181ba8d8708cc891469f861643fa344c75d1b4600546734625884617f422941bb9f6e0c2c0dd462384de43242b045ff8c5e18fc6e584c107c633f42b045f984de08cc19345f79f1e271a2f6c3ad0a99176e2f185e107251756745854c8b8f3a541fd45b589c242322d5cd5307be204c6fa45a58c7215522cfc27f04f6060a2cdd10301c9160e02883e71b6d0eb621083ad224d09de75c82768ac308cc7e944d5829e3e92246c6270c66202a23fc4150c2610e223bc0391d9110de10f8e40886b00f43218fb70a9a086c70741a5893a0692198c4711ed907560ea856109a905a6198871702d21b3c38443dd8a4e3aba1e0c41521a10efe28e90d0876b10ac0934397848a088474142618a3609821c8c149084a1fec72c818286fb05347754359819e013c0a9826f07c203aa199c4270761074625881d10aa10ca61f9847c86170eac7178e6c85f701d4271839685eb186c76783d70e9d0b1626d91a6855f14741128d24854b146c2bb8d5484e30f9441242659aee121484142618aee3b7a12fcecf0f0a1c6a12ac03d0272106475d424380a20e14084811683a717fc74f41d18c5e16b20e7c33f1a4d072e137804f2109070e2e29006820f041c7a341bd87a2) (ReplayFast.packedGroup 6 0x209601f9078903f1acc66988050d5a1cdc09f81610776207c823482380861f4a247c043104500a6014848e904739ec3e9481f9cd6406240ec2390aa9081e17d8cf92392081c13f83fa9033163c88a4817a0621ed413a85b68e0b127438241db83b6081a405c42509e1188631080e68a17142c2b7464782c2191a3c3c05f101505a63c381688b031a2c2c0480ba17237723c1c03b1c6501fe03f8782901345dc7778b9a90071344400c3b3221d1fe681887f88ffb0f241bb47f998be10c42ca84ca8fe70a1437c87ac8fe3197c32d847c819f033c06684308fdb025c0ab88848fbb17ec34286488fa7025c066803289d313a43d6d1af0ae113fe11a87ac89eb13fc27a47cd812e3a341bb47c784f20a1410590e68f6b0a2437c8d1e8f5b130466047078a4e08cc38347a9846633023caccf5219113b60f384ec8f2740346c4903486e3372c1f583e31c1213041b8478f827e04f463c478d82b241aa364c6430d911e2e1f48e6c8eff0d6481a900d20d1160e1f3858321b90c9e3218153046609bc192832706720b4a3b2c65f01d91d1e00c899e861714ac185473f87b20f4c3a2473586960f2a29cc53903051c661eb8b748e231c442a647178c4e1a52388c64304711bce2138d711aed1bc640983768daf0f8c1d34623832632ca2ecc5d917690d7624c835c861710a41bb40c982760322015c6430466188c55d81530d3e09bc89c8327061607fc01546cf9f0644bc21581731c951a7e11990248d1710a429783768b4b08cc2d24211832241b20b4c52709e23cdc1088dd702d118a60a9830b08a5047e36386e7023d18962938dd285db149c79b82ec8bd317a45d3461d80f60d5406846078a921a7a300c22b0c36050462a45ffa2c632b22fec51d044a16fa2a0c3a30a8117a677a8c1c8bb303341da8c628baf0f8c8068d708ba7038c80945bf8c360134813838307a2124c5de8e5c8b770d9c20a8ecb21e516ce30d87fc8b6305142cfc0cd1cb20ea22c3c0191da5160679b8cc306ed15ae0a08bbe82d3190c2a640f181e205a21cdc3b10861007600e839a8ab700746f44559803a18922a9c01d200114e600e8dac820f0074083437f803a0dfa0edc01d03b503de00e80f68a1f007458544f1803a3322266c01d1771123600e8e2c88cb00742324481803a45aa0d8c01d0361115e00e8df8889b00742b540d7803a035a1fcc01d0fa50ec600e85fc875b007478143a9803a398a1d3c01d1c890e7e00e8e02871f007465e41ad803a06b21bbc01d076100ce00e803286e704e45cd4371846617fc2a9436f857e0b047338b9a86db08cc7b5435d87ae0dda179c21d1b21084600e8cc9075a0bca0b3c2bf0119048e160841d02ce385435d86c70dce048c006821086b7182c1684335873e4182197c09504e20e02176c01d0a4e3324049916b05da0eb426b854d1ba63c1438140c98a46106416086cd01910cae2f090ca861f086c5f443038d56389a17ece690e150bce11c8ef885df050c6b142ed803a149c04a86cf1bc5071e0e381c5032e174c2d642eb85a20b6a171c1dd0a161be216ecda11aed0b662948df518490ade04b842f1db10aae2e78d06854f25347c88d771fd2326c67c91c88547054477b8093084a038a14fce5d01a106be09988708207440462640e3803a03340248e65024e39640c1859f01f2040c70881af01c5000e02f83b71b4e000c719429d87de253214dc01d029210940668e591cc5099e2cf8e050305095e80d90dc83cf00740f081e70065094e28486f883ab007469391c704e9070e4e986f9129d07061f883b308b106fe1b384151ae5067e0bf870a830f061c098878e830f1ea45cd4181830e3f7a08cc395230a0e4a088c1f11839038611580d0810f04fc3f940319c723cba017cc5b18b215dc62e402b851a0d82012c08f1f4500760158111104e060400e82a305520a7440487b510020384043881701fa100440c401d904e208c416867500f606fc00e88090d220acc41585af0bea17a43c5878d1ace1cfc3e387f906760d6c16a861d0a721fc415582fd05c500764138823105a19d403d81bf06e60dc41a7869502321e2c3ca8765181a067c16a81c310060974300801d100217342d6828d0e3100760e188030c020b5441683a900620074012802f05da0bac0e087f1089e095c38b85730ff220742df81d5103d070e16b82d910020c243f8419f865e19d41ab4181904600ac0888827037e060433686850d1620ac40485af054617a43c686f1033e0ab415c88010f6a0bbc14d41bf86e60dbc27784f71a66207a0cfc8230056044441383a906e60dbc0df808f033e34cc3b3881f03b213dc2b887f90ab631aa0cfc8230056044441381810d0a20ac34588090b5e0a8c33684ef0bd21e34378819f03861e4c3bf8586838714cc29c87f1099a3c34400419f904e16bc15184ef0bd21e4c3bf819f104506fe0888827104600ac0c0868b10120a8c342882b0b5e19b40df8817038613bc2f487930efe094c0cfc81d0a6e067a129c111104e208c01581810d0a20ac2d7868b10120a8c33684ef0bd21e54606837306e2173c68288251005070e41585af10460ea41b9836d06de34cc40f84f70bd21e2c3c987650e8e070c40e85cf19ea132c0db855083870dbc1b98d33103e14dc7ec84810ff2067485141bf8f6a101c413419f904613bc28885bf0aae)) (q (ReplayFast.packedGroup 6 0x11d44cacc191d5230723d0c577007e1e824c7c15b0f71262e291811a92f725347c88f9512f51ae602b86b92059261e1de86ca88c3118458846cb80ae1b2a3c2c785166526161228cbf1b29260e01f822121892086410866313b9260604b84250a7244fc73343c59a82014c08c8381095e0f144bfc3fb12eb0a3c2738f30822703dc08947f78fee25d24bdc01709991d7e0b0875e92eb13244ba446188c203123afc15b15ed1b2e365902c823704cc08d46c1a1ee3362040c037010111860918aeb08ea0ef4589816112f6253423d83ef00f6194c230875f0d8238c24bdc475162625e67548b0e92ef25347c88f9512eb11d426645ed8e461bac6ca45058af61412091cbf515fa048c5a942158bb6024c30385ed1ea9048e0618ef704361f3c23d8ab700f62fc402b803902462fec8628be502aa034414d821482473bdc10d848b053611d40688b9b02462fda4b8cb9b12df2fcc3c38bf6842b08545cd48ff91fe2c3a10ac51b077a091411282c1042a02c23e2c093009a04641c08f9507be041c23a83fa8acb15945f945f7999637fc35140818bce0202283cfe91aee3f8c2fb408183e2126c04091c50a0d15965fc8bfb0aca2d4a2d2c4b50b4915762918c1b0f8a25147a491210ab925ae1008c2c8abb09042ae90450f01259e5bb80d1054605445a2817d1e9d257e7fb8c5c92b7304450949599f2a208a2eccbb5028a1762489c097122523364668c4c8c2b034430a807a910b0a8c5d8435d86ba2c52408c0ad01a1102e1eb840a829b051c4424129a27a05340b988110251255e3458d8892ab024c499479582b642d23a0cfaf0f2a1d024a9c21f11b11e560028dc6832f08c47c3814f04de065c3ca81c48d9b0b04366495188560dda4a7c4a7229511be237844c842f136c6d18f3107f5047e0988aac82370b040ad811f0d763b8c00480070236085a303c1510c0e3bda056c51d0159252e0f8908e928b087c0c98dc71e91250e02787d290230afc408493982b63902091c245024524d683b80b092671a2c08482f68f9304cc0ad8ee30f921aea434c1331cfd199e7f883f10ccd07f614781fc90b321a442c855d10c524c62ed914c925f00dc71d45b587a2372a056c1350832089405642f785ee36141f585b51b1124b60868bfa9257050409d8b9a9247164c68948c98d5e1b1c8388eee866b0cd45cd40b58a36091411081931b26002c05a460980a20e1c8a788c901d50b1e30482c6914712f44914699859e182445142d981ca453c34c42438616090c16c8d88924b0f8c1fd410987c60422491ce090f9916ce02d8059065a32c2177c2271e5108be11782ee815b02b42d949218dde129c81380931b460b1434582aa8b6310ac2d8491f9afe1b4248ec415237502b616080ac866b089419a460b807637ec6f542c78c160dda0fcc26f046640d40a3888503f230946f382c70c7e0c92442c26f110910fe30d84a11d6a10fc39183a320b510fe21f8eb4891f3e44035848e8fbf089c3ef83a305dd185630a861718b5246e32989b48e9f38443a780e4921f45840684045808a243a44fc3d7113d174e04985d2923300e471d49178f2e1c6a46ac22d11aa0472472c22711c9245662c8ce518b9244e06685210efd14e629c87fa815f191c0574911884a05343fd8e59203e415a29cc425012e013c0a48e590a71243e10091b49217203472c80cb0305241e143828500ee0fe2481c3d7232123fe6dd879891a30e4c79888d091d70afc82a482787761dd601a88268ac71bfc3ba856291d33d44852878091cf008407545d3828a379c2e948e59fda1fa2471c07700652386166909d01d50bbe0a18f7d05dd23762ca91b28e7b043439e48db821a102a46cc4151ec11e8e28887a30a2d235e102851491ab003436d45b5902616d20c0c4930301234e73d84cc91a30b3485448cd99ca3192354c6dd0d52020a326c64d19c2130c1c248cb97da30a409f8b089193130468148c78bb62a1a3dbc2230f6d231635988050f6123066da8e54867700f47b440f581ea0cec69046639c3a198c30283768f9704f43e548bf843606ea389c82d027a34522f6c5530bd907fe2e081ff0e2519de4c3867712bd22f61d5842308423dec2a648bb93b2277433789da9147220467b809706ed0bb684888a282d30bb40b446f388521bca3bfd1510efd070e27781c2830f02640c348b98262293a0ddd03b03751e3e3c78c04910f177c44347a9896a1ea21b8d15f06e10aae2f182aa901f025c40741d1894a07420ccc04f033106ee0a981ba84cb09947c8437f812e0dfa195c291051a092c19541ff9be20c640ff81c49167023c32a48ada20e22e2324c5930b421922455c27d0f59225e41e88969133149c31782c9113122a64548b8d180e056c5e348a98c8e2d5c0ae8b488e271c4c6af81c4914f09ec2f848a5868e3eea451c7771f8633da450c34b03a9227e01e8d42913310a484343cb82e20f2a095c0cd1bce04aa43fc0cd10fd1c5e38b8dd50d29225e384824b0ae50b5e4d089a505ae26ba445cc9907290d1e1a583470ae5221e2e58d0a90ff379c09341a1937206844db887f0cf626fa442c0cd009e470c07546b98d7202c2440c60b059d21c629384db235917163bb8fc3059d01d603a87ac86ab01240a280a885f3185c2e2835502b244d417c482d82c204f4829482b9f423bba413c057010d) (ReplayFast.packedGroup 6 0x2ac1728371158e295c2de85230e8246e41118bab03f203421b8c3bd05be27fc1b888890a4609143a042e585ca182c60b42e5802e01041728fe907a2464419a8a750c16292a19ac60b18390bce00b804105e629d451d85db0006296a179cfe907a246445d882a700063132172c0b10c162b02130c6af0dc9021e055808708c226b400280d38f9e316a043c017008202c41de85570156021c58b8a11161a2a6428d8d771fd2173c1e883e313462bbc069842b06ee093c12284870b5a09843c983b101a208fc796861b128d098658b8b07072e123c58740d381622a641de855716260a9c2dd8b0e810f005c02080b10aae021c13080d30b2e00145688a6f176a35dc7f48003237212bc1f18c510a3216b415384291ea9098604389ad008202c42ab80ab000a2b445378d77095e1e4c127823f1fa23e2a043c08701a601441c089bb07a23d8420c80051769034e6228bab0a3646e2043c13f0866005c0588557010e01441c1838113760f447d791911ec21acc069841319a60ddc22084870a6211e48068614810f2b1c622808700be123c61e4087982e10fc03d803b077a021c23c8c4084bf2fbc06840d38926010460e8c6314ce09845f7898518c102c606980b10156271404c825f0245034e4c380b181622fc44e280b10082291406982e514ee2f92172c04d1fde2fe452280410aae1b040c0c04d1fde024c377838102323e541f18107022e0fea069c0b117f61f145f289c501561e9409183bd01a6135419a80d081a712ec2ab80ab13821592058c9c501621e9405580d3187e14940a88e1902aa3bdc10d829b0e29034e4e280b1021a015c1de8cb701a62eac1aa8181046a305a0c0c3bd0aae02ac1aa821b0b7a3a42069c0b1188a034c08683bd196e2eac0a580d1028239fc3c491bf1881034e05880570f42305a058c0b11bbe010405880d32356024c3d28079077a26f40c08c591836298c63883a1006e25241728c4b02b6315c121842b175d060608683bd196e46ac02b848b01a2050473f878902b217a4179818081a702c43d290fb006e377c58340b1938a02c43e785d918b6146c25d87cf18b20ef42ab84d501a2034c112811b078a0dfc5d745d9821a0ef465b84d501a2050473f878902b217642fbc4d5037b17f40684127828a0334093888120a906065d98ef518c102c64e287a5137a26dc0588057137102c6026810d00ae01e41de80ab196e06f4068814f0c3e086c0588c210bee31a2058c3bd00ae1f1460f824501621aec0c086ee837b04341de81411cfe1e240ac85e9037a17624dbc057137204341de8cb7009a0e041c1804100f202ac4db8ba7149608ea4dbc10d077a32dc0268381136e0e0a4e2c079138702ac06249c186fe0f124dfccb7176526f605584330a4926e662d87a1183526de020805700f202ac4db823b0f422ed211dc04d028a175c11d861e936f1e8453747a58f4a2fc404c89391bbe26be0028bfa935b0014622453992220a6a108c5390422399a4d5c3f313491e9608683bd0f4926a60868832926b027c6508fde91870f5c6df4005877a09144618227000a000449a474b9bce3d5221bc161086d1b9601d8eee8c03050c30d91431ad10bce17986e5199503c620c841701e106f630d8141006e35e4351874b0c0206f422049a59b0a350203bc09700ee1f4a3c4c6bf0f111d4672e822522761d4210cc08d076a0afc10c45ed8bda3ad24d1c13502b6370c71549a19dba1aec771499f9b7a37024ced17b18b51ede8bd8ad084b3126c2bb82588abb0ee42ae41f986e207e205ac3bd01691936029864c81c70514071443f807642f2057c3bb015d08ae115843e8b4704dc3db42b78b460ada4c7c3ab2359165e2cb898e901f122c14d42f982820be22d5c5db101d0f961f285aa837f0ecc0df40e3812e038a0e3d075038d07460e8854e856f166415b432f80a60cba069c0d31895266e0698ac8932f0ec4322498f8b1e16542c88f3285e33fd466e82f080ef03dc03b47a5848a1e924c5c0510706175c1c0473386ca0ef428d873292b301ac4ac49858bae034249ccafd0c162f9237bc51b045a15e437b4925820e24923eac7d51af924b625e83eb070d22161e883808f8b015c3d0c3bd13091cce3998eb48433056410c46cb97f22f94360c3a117e51ae601a87b88a4b048c23087cf0a4a11d4151452581860ef429286b9006e04344c783bd0d962eaa35cc0c30a4a3bdc10d893915591496560810d182e2e9c01c87a084330ef429182450326086405941a5834a1ae45bc86b90f9e030c5528b710a4a46dc5bd45258072149486a46b98f9e030c36086b88f43056c84046c181861f3c0aa829b236e055477b821b0e2a03443608aad19e22ed2360c15b0d822b44496803921011b061de86c08e2b0ef40688c4517561b0628d811a834b1b045bc8b630f9e030c5528b71021a07c477b821b01061a8c36c81a48d831f1406186c10d730ef42ab8acf18861c5435c46c18f8a1b043d083bd132e00fc4c581f1123225240ad84751109262e24583bd01a23bdc14d821b13162ab24cbcac7021a00dc607893788ea31023d0c3bd15821b2c60b46c18d820d8c10483bd126e14943d086cb15a124de5638c4503e215dc24d89368d83308456086c1182d1f1606185570f8a265c60f8acf189e3afc4ccc47518c1265e4cb80d308ea2b244978c4c932f))))) (q (q (q (ReplayFast.packedGroup 6 0x27a05ac005109a2b92045c09704aa097c05a808b14ae091404580cd05ba0344113822f1f5e104c20a86b50d663104386880505cb0be46d542dd8866026481a814d10620f442098f60811701046bb8fe90f9e086425d859707c6022c5318c4b074e3aa462b408b895e124c02080cd012e04fc5f780d120ae051c3c984cf0bc229ac27d808b035902d612f8255012e0b748cb8c171e021ad437580b5187e399c2128377057e14647d340b5982e465c02180cd012e04fc05a83631886126c5f780d1028e3c8c0ed88ac816b04fc78086b319a62014356873719521ad43868a5114aa033400284ef19ca30f405a8eb11882056421590ed01a208bc3ef8bef05f2397420b8585092a1cfc3bd42dd8086010406680971aee3fa43e783eb07c60b7460d8a631e020e9c40986ad18ae0ddc6548de71c6e015424442dd9fd20fac1e88d770926010c02080cd012e02ac09f8bef232203440a38f23053a0b748c781db0be212144a884fb18c10a7619585d684bf0954002829d04be311a164c3b7019a001409f8faf0b7634e435a86b3190e05643868805085643b463a82b788f20be4644425f808235dc3e78493095e29cc62e8793027e097a14ec255000a311c0208097000a35dc7f487cf09260f445398c5d027e2fbc8c880d118ca175c88e8950848b091461f42558132270a122c42505361dfc29683768433165c7ee82b70bb60f8c17b4077812e01dc1c7868b024f14b46c44077870e0144066838f0a5a131c2e880e92396319c03b411b8bb6262a058c47500e5021e1c6872d0e76103a016c15b11921b4c3ca402b821a1daa002c0ab016200ac0028123013224e40168557156e093c5fa8245010e2fcc08d8f9317f1046e0158557015600140918099127200b4058824f156e2fd4122808717e6148c25a84750d922fdc068879904460dbc6778728810f013c7c8806b129a40743fb402d805602ac00289af0245001601580b1156e030c01580b1156e0ef449c8afd0a4600b45cd8419000a2fec16f8bf106ca4052016c02b15fa24e40588ab7148a0104219802d05be07e44878bf0805b00ac4d78afc8057046c058802d0056074c04c80ab010d00ae01680b1024e00ac1eb80c3077a0e5c5564127823600b4015837501ff02ac044c355101e122c061818100cf03340a2804901c61d3c6d4901f024d00b608d802b0156270c021821908c2095404480ff0c86054c23a817d053a08cc1378327005a3e0447083250592019c686429d853a193c19a40ff877a2ebc122815b1a763d4a044c041015603340a38f2301fe298c0fc808881ff051c21287fb0c86396423d847500f603fc1b090df034102260448c1a84ab02ac10c8461121e00aa10cc02b07ae08647fb83bd0749086610c84331386010408d802b06ea09540fc859d206909562ab80ab0236093c01583d7002e0ef4068814105ca091421b8b13061611e403d835f0c3a185c4c8889d08a2264a10cc02b07ae0ef410c8255074b2bbc1cbc5231345095601583d704aa0a760448ba6843303341d28147072e2c1c10c89c31626148c14e43a5823600ac1eb8557015603441d28b07048a093c11c821d128110de0b090051d0a02ca1d2c0d102823c946df86b30926334c220860f10390b960a08d4a823702c4172811b01862b4208dc51b05ca026405883bd01560e9421b84330a4a3bdc0aa821b01a20dfc061811b155910de172802b016210fc17280c305ca0e94024802b0a36005c1ba80b1077a155c56589a3155a051477a80cd08560b641bb8ceb184a14c21d2c099016202ac1d284370866149415184d501a204cc0618aac886f04bc01580b101862b34565841507ae050439980d11f4a2b021d2c02b01320d9405883bd015610dc21985250546135406880c3159a0e945564437805602c421b843f87ae074a21bc3bd0056146c1b280b101862b347448aca85cb10dc23a843f015610dc219846105ca00ac631864f176a10943fd81491cb2060c082894d1d52314221fc0ab086e10cc230917b005510de172802b06ea02ac21b8461162e0f5c28d829d162610fc2f68b06887f0ef405584610a36268c577842b029a034472e8749195209146e88750853b00ac055846106ca0ef40b085bb1d8a0a745874437805626741cbcff700550b9601580b10f6e2a6212cc5a91b3d08465668ea91591060624585b0816b05841364087a36e1492015c0b10056021c05a80c300923fbc02080b10aae27fc56781811335021e01580b1010e02d405887cf03a7030c5654087805602c404380b581862b1a043c0c3016a12ec02480b1077a2b44567851b0aee021c55688851345021e26a80d115a2186c0a08433010d02d606180b115a22b040e98aad02b6106405a41d38a3602c44ff80490156051430f821b03a6096456741d3809201041c190270b7e2612043c4d5028a033446781d30c9900ae00b80b1077a155c055808705ca11841cb8ac7187e010c21b85bd0a4600ac6218f93087d00ae02080ab096a11d40158c4101a2058409e82230166329435d8bab0dce084221bc08705ca02ac2308397086e30fa21fc977187910de60b8475086e31021cbc397002e01042ab87cf14c629d462b82a7078b3aa4625439781620dc63e78aca85cb021c00b80410162155c1728a11161a2a6453a8b13054e25e2172c433010e010405883bd0aae) (q (ReplayFast.packedGroup 6 0x86c66787ff0e461c6c06886eb0a3a064c48e8f2102ce2b3203bc37506ca2c4458b918107ae2a6442d8aef01160d7438d872119a63974068814700ee0534209842b077e2c4a03bcb1110b62bbc06691811532010c1eb8375160e01dc01f842d08561d3c5898c99129a23fa045cb1123022a6442d8aef06ea2c5c1eb8ce5161e1d4c589842b00ee053410080d10282186c72e8c49023a1d2203bcb17160e333c3ff872301a21bac89682bf1376436a016c02b005a2c44061802b005a2c4461f804d000a317402080ab1596043403b8c5702c23ffc35e85f30e561ce47f88c4b12420e0462c83d10822020c6388503043205f447b4077805a2b2c086805700562c4461f8c5b000a31745318017008202ac345833518b201dc4aa84791836020403d40778156010400b868b066a2b2c02b8c5b18960edc03b837f09aa2ebc3e480d080ef312c1db8acb14c601040558c1b18e201dc01b894902b62eba016c26501860994055808b188a2b1c0868049005a31041dd8e7f1ffe32dc09781410d762eac05480d10dce033410d80e302961d3c60b8da90326407c4758f20805b2b1c62280d3182e00b46218363041207c424d892881a70dfc26a8811175500b60028c47006e00b461e8f7709b6368c23c857508d601ec1208ef520ca2eac1d286e8805b04341db802d196e2eaa045c017008200140458c6f15a204340698c6302c20eec20a8f75196e31445da89210432094a069cad1021a00146378a6f009a005c020868b0d4e2ed40668951028a3bd409382d881170104002810901a62b4c632810d02c20eec73f84151e7a3dd465b814107de314c5db808b01a1034e084823b0bee005c020825301a60a7a129c04d0dde176c1c088dd0b9e367c76c8c5f090a05142d58c9911a1034e02b825301a62652040c57d0101094e6308c1f1d7e313a11dc041015624848138f3508fa0f4411d825301a2050472e8e870e9231348e08bb084a7409c1f1804d0706129c25b892106560954409862b0fe2225c2b7870904a61a5211dd027009a0e0c25384b7053a174c449882e8213013400280ab02122b4c086823b18d61a9c5db837f028a308c05481f10936086c311423b94e6013402084bb08f20e0c611902700f6124c309851d044208ec2a18bb70ede0e9666990cc821317dc084436f821a1a9a084c0ab0082013400b868b066a042408689ff074a02ac02080170d160cd44ff8f35159201dc1b383b7155a14744d041098156010400b868b066a04241b783a68213013402086ef0bb604221b7c0570156010400b868b066a0dbc35380d300822e9c5258076874f27fc02080ab00ee2b24556815b026a097a1d2c6ef02130e0408485cf1b3e3b64270839788c60e4a1b7ca6b008202ac6278077076e26fa19ac32b04a90bbe1d8864c853f2b343a98ac884cb005c020802b000a2c3458c89c304ca2c4c3a98b0f035b06b417b4265808228446bb8fe90b9e0f8c40983770d1611e437983cf00f63e743228a791629097e35f8eb084ab01441c18f9f07010366297876481a700dc66581f109361a8c36c90d88163001459d8aa102c20eec73f84151e7a043465b81411eea0fbc57d8b211662022e08d8118805b10ac1db810d039a1ee435081590e4e43b43aa8fe6805700ac0168c5b01163144754847518c5022e015808b188a00b462d84750156318c039864f1769022e01580d3005b00ac0168ff7188900b6015800518de29bc00b8041005a35dc7f485cf07a24644631868b011602c462880030dae2ed2058c94d13560992045c00518de005c7f483d12322318c3458d7714de01047cf402d80562134568402b805600f412a802d011604c43278e331c46266400284751199022e0158255005a02ac04580b11c3e313c7548998816302c470f8bb2811700ac12a802d0156022c06c847b19ca01ec23a825f1d5214e45d8425f800a02ac5d688cd0e26244406840d9811600145db802b04aa00b423a802b04aa00b4055898081170954015802d000a022c67284750cae2652045c657184500b601e8005005a04c47a98e331c461acc6698eb3122a312a016c02d1fee387c62c402d81163394016820101b2089c7a48c010d5a04762498f2681b3022c672802d06ea00145d68c4b1e4a0f5c40f86b3119a334c215814d053d00b601686571a8a306a016cc4b005a3062045c00512bd012e5d88919155900b61eb8d4c8057026402582ef00560364098809f0d5a1d8c49b402b8096022c12f802b05de056c0988099187e000c20c802d187a042c0358ce50086024462181e9066a305c418811c866b126c46a42ef8096022c5d5402b8096022c0158335158d00ae0158aae8097097c045825500960bba138c32b04e1012e00b8fe91aee01043e7804b095e06b41b78a6318963624754868b18ad0dbe00b83d10082000c8c88c4d14b6255a0d6cfe907c635dc023894d00d6176c4998c99059a06b4048404b9fd20f4417b804b18361e0c625404b8262000c20c804b18310bde672826485df28ec00b8fe907a235dc2e780410f9e0f8c5d78187102646441bb8bb1082610a47948d85045a2e9a08ec11d05ee3ca212fc08b000a311c12f8fe907a200143e78bb70262317420c82ee84bf1f3c0028bb715a6097c62e433582620be601a90fc85ef031c1e8819885bb00147f28ab484bf043401642459a2e) (ReplayFast.packedGroup 6 0x2b846458035039a1a8c35780a1043e377c61440b1800a02cc04d808d0056052405882f9016a3aa41dd8adb0eea322a05ac00501690d1e56d83a919190be602891a91fba176c08c838307c6466445140b1800a285c0588b368293160c046409b805602340598097000a385c04d842b1aee11e42ad8cdd008229d414085df0fce2a5469681a081370524046802b0166001416f8d771fd20a9c25584bd07a20b2406682f9076e017c7548a91151e323c6158d89027e00ec806809b195630cc35a815904521bac85d8f61057e0e8c7d342f9991a464464542c9800a2cdc59d875316610526015808d1bb21e7a046c0b3000a02340a482c919062ca44268ad685930014164803d068e3d6439e86a305f2086c10f871d025e1e3c51688ca868f3fdc57042c9800a2cdc8c08aa084af00140ed82571906321c4138ad684af001412b9181056f24646474257800a2b944818ae08447001456d8919191907e6212809706ee1e2c12b41db800a2a845948919167505360028346811b0524059802b000a03340ed842b011a05346418b2904463ebc35a86b30e1a201415b414d829a3fdc059816f800a31720a6c00501662c62046c09712a214642158043019a00141d3808d190631d45408a7f028e05348768f231cb2309c0b78295043e079c1648f9118fd023604b89510a323fdc5458a8d18f207e40468c29057e087c0c98caf1e910e9e2158043019a025c0028a19142e2cdc5948b2103f2051c8768b091e4639640ac816f007e0a540f38f9116623b546c641db829202cc00281db04ce311c1c8c13d000a00f462e83d7133e3192133c0051631076e0a480b3005600141338391190631d453f81db06690e460598005072204fc62e4391805602cc01e800501560e440a38ed103b631741eb8d45133e32320edc043012e0e244a68f91118e076a1c8c03d18f230cc1eb899e868f323c7548c8a84cf010c04b80051432285c0d78b21129a3e440edc1f911a50526212802b012e02ac1bb814904ae3b443c5829308ea0e42059c02b0156076c16a80b3068e013427f81458a4e025c1bb842f091a03340a285c504cd0d1e05980ff81fe00aa059c0b30056149c04b8377085a10bc1de802a816700ac2468527012e0ddc20981db068e02cc0a083a71d5a31021d3c02b162602ce0a083a702c2464440f80b31dde1b440008e6b1f190e9e0a08b0d02c239f40598748868f00ac2468527012e0ddc209842503b6315c0158161162204f405986ad1e3630fa059c3bb19521cdc059845f0482194476641db8056149c04b8377085e123405580cd03b6122c0448049028a171427f8267a0aa0d1c13341db805602ac1da80c500a246a4066809705be0e9c13c828503d63b446ce81db028e070c53e43b593860ed4015848d077e2c4c7fb8c40877f0ed43a980d10056149c04b8377084a02ac0ba8c3d12062c3a1dac02b0a4e025c1bb842d085e0ed41dec5271e6e01043a643b5938600ac293809706ee10942468c5701a200ac293809706ee1094055817507890ea601a8c0e874f149c79b87cd1aed0e965e08c330c9e31d21b1c00515f62cec3a9876316621d241538afb1d662ca21aec35d026a04fc57d435da2222cda19ac005190e1d4c63f40b5816a323a0d7c005035e2cea182cbe3192a193c64442cb82b605845ee42c581261a2c02484bb066a09e448382fb09b6235a14fcf9d0dda09e419a429d88f20d7a132c46508d2159c1c94259812e2bc40ab87c084a701240a291530431049e7ee86ef058a0964093406785360514033861e824f024c3e7892104a5000e09f8127000631ea11dc1d30ebe3aac5928753164505d617d85db129a03340a38ed11e46032c11d829502ea0ed20dbc26517a906b67f48d7705ee25348cc8cf9035a47240db87ee84e3193c132cea9179908ee0218f91129a17842718f9907f60a542168e5884632f4c7548bde8423056c43941d395ee3aa45794127815622a469c8bc2823b454423a81268197010c08780cb1c224122084c06b019a010c216888b0e9d040e04b8f648097207c7d7402d8262388a015c005005a00ac02580c315a6040c3e78c468207001448c847518c9012e0168475005600b405582a30096042408180d10f9e2b1c62088691755040e0558017008205540818ac7188224bc60b410384e2409a025c02b021200b4055811d02a20a8c0be804b02b6074c0b38211021a246401c810283a7074c26a80d1026621ca0e9c37506c61bec479411d95a224646314109818600ae05580c5005a11d4016802b000a2c6458b804101562c4c0b081d3161a0424577817d083a22c45878ce508f62c5408e807a83a7001458c8a11002e01046bb8fe907ca12bc17b8978835f3aa45984183807244020b3c2c50d1104762f3811c824f025c2128149019a1fec7338e590752060c165901f05260f84073905d08f60c1208ec4990afa241466e89008213025c2128149019a1fec733890b1cb20ea40c182cb05260f82069c849108a1004423408b87e2021a03bc49b04422fa2016c02b000a00b403b8c5d163246040618ad280ef00b401580770116074c62d8057205a24643518c570d8e1b9c38e8ccf183613541bf80d1035e2eba045c02b005a01dc061802d230200ac03b8ad1009246041ba80ab10b62ab40a280a901162b04118837f00cd022e02481450152))) (q (q (ReplayFast.packedGroup 6 0x149c3e7847d125a46ac04983771fba0bec1f184310fe2189c766824b114e056a014c02b0a4e032c04983770916012400180870156043c23e80d30166380408986850c4e3b3438480cf049600a414588e282273804087847d0a4e024c1bb80491e12153405381490a1239ec0ad87f10862033c1e3874f229e044a0adc8970d2905262b785710f5a1fc40f181df019e00ca059c52701260ddc62f80b31d4608d48d884bf0fba3c22069c02b0a4e032c049837701a6085c1e48da281a700ac00180cb021e11f4293809306ee012405582fb01a633042a680a70d0a189c76680cf049636a43a740d3810e00ac29380cb01260ddc001810f18be11f402480ab1e6e124c3fc8e19046a1f1c0978f090c1e1a4434686851d9a1c5c12583c7079236a4055808702fa034c0ad8161115231245ea40d391f2034c20288f0821f149c049837700923cdc0a8847b0aa6108421184431c32454c673898f0a9a34c424280b511060e542e888e6819702ac06280038186000a059c52701260ddc62f87f908fa3a8c342854c800700ac05580b30006032c70b8d771fd224b4255847907c606040a480d5021d060625585271e6e16dc32f874d050a13a2087c94d05f611a40c283011d9903562938f370506226474540cb800602cc015808708f2032c06a818119ca02ac0878261094a12c412e84dd002e061629384650b0245b4766410f8086149c0878cc10a9a18fc18b8655200e0ba2087c04322ea33942938f3701561294258825d0b021374013801f0f5a3c8c1718091021e0a5441e87c30fb6061440340cb810e02cc0018479019606060ab8aed053a187445b4149929a118c14e861d04b238fa076cfb11e11032e01585270006032c076814904c103b604380b30056000c23c80cb00860f7429380d5030233042a682330c1e18fc18b80ed02b606dc40d87bf0fc61f9427e81b2836f1954085852701560ccc23283ed1d9a03ac69b80c70d8a274c62c40ed802e11941bb80ed08262bcc5e1833b1799060601580030196149c0a4c5b7002e119206ac52708ce11b41bb82a11d99032e4a68463002e38fa001c0b30056149c06a847d0006385c6bb82df1fd20f8c10385b70d0a08e47844003805602cc055808702fa0354576815708fa010c29380cb19ca000c660854d0d1a18cc28b83091165000e043815715da02ac0be802b092612d4108808703a606040018fd705c1032e29380cb008645d479b81b702b61efc1bb8c5f1d46196c32e8431019e0f1c8a780eb047635ac287854c8197253416680cb07f61f0c3fe40d5816600ac2938f37015603543838e171aee3fa41f182070b6e1fc43f9874c81ab00ac05980ab010e05f42938149025e0984249820f19ca11f431c85510436000c3c2818102b60914085823107a2035461f423180861f6c1bb859b019e161c302850a841f00ac0a482610166083c118824284c3149c660831b0a99090e2938243102e08cc78441b783a606dc7fb8260846300ac29380870c7215442a682330ff2005c1bb420f8a4e25347c884e108fa18e42a8854d062a08cc8848f7f224a132a0a4c2d50156021c0be80b30056149c2998005029213bc672847d0cda18e42a8854d0436124c00187850302056c098887510ee15fc107858883032f141388bd4829300ac059814908fa02ac043817d0056149c31c85510a9a086c11984930ff2000c1bb81b71f721e120a4c0430a4e25347c882cd11c2032c6e284e108fa09cc137863911061532059c4750056149c05981530292113c0c0414980561f3c055808702fa02cc0a98275025e149c118815b08f605241af861d0fb20dda118c52703a609847108f1b09261ab4359862519a220141188bcf105a2eea13ac47b06be111c30e88071c7d02ce043802b015605f405980ab02fa11ec1af861d116e23bc0b0875f027a30ca059c7cf0a4e3cdc05581bb016608cc13a815b0c86149c2a68f3708f6205c25284b101fe354c15bc7db06ed09d605587cf0166149c0e9843504c32f1c7548bc284bf00145ed8bcb23022ad212ec5270962343c45585ee84b70e6c1bb423b8c4e149c62f8431079225343428ea2809725342668f908007021c11d804b1fae000a121c5b70f6a3c1a103cfe9040e25320c0cf090dc215320a4c4230a4e02d4222854c816b02d42db40ff84b6097413c828306c20c8205ac275131e0a2437c40b38a4e3edc11986430a9a33944a68f9105f611ec27084cb0b2a3c2c1fd91a31d99021e01580b3010e02d465c818105f2001462e8c650ea6314a05ac0ff010d02c600282b71905026e0028ae51d522b6a046c005181e3192043c0b3012e00ac00280ab011a026c058842b02920334496805112a246a4185852904860c0c4838087021a280c56d8ae1231236241db805f07de372c1c68ac304c21ca2043c02b0166023404d80b10292025c4a8830b0a520c0c21580cd2352090c05a813f00a202ac04b89070a5210ac185892d019a00144268a0315ce2b6c8c48d89076e017c12f83ef070e0564043855b21da3f9c2f285e70eee2dbc34a8ae8816b023402880ab012e026c01580b3029202c418589510a520c0c4838005085603348d48243125a2a3405a8d89025e0b6443f43039fba176c0208d8884870c2c49680051432285c5508b3f048646246c48b3107de372c1db8f1d16120c0c39840b5800a) (ReplayFast.packedGroup 6 0x4c00180ab010e049c23c868b053e0b145fc4087801a01d4001807f89762fe203ac00d0bb613bc02f80930dde409c2e7807511ba367c09385a9090a0e5c76c4075801a017c377809309de176c009802b0006135412982ef05da01d423c826512aa0a7466e81a1148d01d60018b9b015605f45fb88ed01a1017e00989c2808f2594427840512d1004e015800d0026149c001804701860b7c57e8be500fe2fca023c2df008e3fbc0618fe91aee25341f1820708c611a471f8ecd060203543f64013818600347f483d10056000c03a89bb05ee2bf45fa8bfb17ca2fcc28e819300763c041b383b700be180435a86ad0dd632a47f9879700263c840788eb080eb00ac0018bf515fa0034055832b1aee12bc7f4800300822fec28e822700ea2fcc02f81bf17ee03646c440759aee12bc7f483d1129a0aac10c81ad0a5e2e6c20c80d280af136c1c9856f1e62373a006c00317e2003402b80cb010e3b3c38d8527000602ac5fc807501fd021e001809b010d01d626d80750eb9015e0658087001a030c02b800317f6000c0028ab71d9e1c8c3b886dd007214745f284a10326028c110876d198a14fc05881a680af015c0018bfa80af032c04380c30006039c55b8ecf0e4a147400184d506fe03445cd892b00ad039e28e836500062adc767871b07822fda006c0870056000c073810917ea0f5c049852706ee104c04c8ab71d9e1c6c3908ca719a6044c5fb848d1736122c068892b02420e7c006821b046a38345f241139d9e1c8466987230dba0f5c2999005087204bc3078d871e121274187410981ce032c1b28003156e2fec76784990a3a1c8c38d83c10ee22fdc0578daa81cf030c043c003010e2fc2069c38f1fd62e6a043c0d30156021c06285270056000c05580cb07ae1e7438d80e701ff33445f940e787ae1e7439286b7007a20d4404812f091a05d4084859e81a7021c001802b17ea0f5c01e80030f3a1c9435b8d6d17f5032e015800317e902c60f786130b0a1bd43be40af8c2615f429e4057844a1064366402b800a000c5fe84750f9e02bc03c802b000602ac0a882a31736015c0b3896e80af000c02b8bf8815f015c01580030156054415180c317362af455f878702ce2ae202bc02b000602ac05880790546043c02b8bf117ee2fec6ab80ae816300ac001809b81862ada015c00500062ff405580c50f9e00aa046c097084a0dda015c02b01360234015847508f60f74055817d00062fe45fb807b0c8e179c47c408d8056023404dc47519ca000c4b8408d88ea000c5f8808700560d940018b9b17f62fe45fb84990776107448b887a810f000c57e402b815600a604b842506ee149c08e829a800700140438003005202345db816f06de0014569402981860234014802b0006021c002826705e63172046c7cf0053000c002808d00522b4c623918102dd02360618087000600140148c47000a257c046402988ea00a2046c00515f6216c59b4029800600a4061809b000a0234569409b800a311a046c10d00720232014c09b0826021c00180ab02fa00144e1802906ba03fc0588bcb190e044c64188b92322100c68040b1800a3c6c75686ad191e1d8c5ed402988f600a2025cf950095026e01580870006001416580cb01a6030c058809b022604340c18222816300145698c47000a460448c80b1151e0852069c9c3000a000c04380ab02fa034c0d78113005211ec1ae8835029900a600282cb01ce00a2089c00505962f2c63f8c871d623ecc43e40e78fb623dc33188fd0cea19c433c88f911f61a3c47740d3819600ac04380030086001406982cb015605f47c8806b129a093c16680e706ba11f407f8113074a055c1c885bd10dd044e31c836d0a9a39ec1d740ff800a0d741b18b3681cf407473d83af0e22153a069c02b0196021c00180ab018a12d402180050926034c0d78c47000a0b2c01e837b1c421c6c0988ca91d622f42069cf911cf6005c02540cb819600ac0438003000a0b2c055817d01862b4c08680d304be1a9c05840d3891611ec07f40cb815603140028003010e02ac0be82cb0086034c065894d1f223e543ed84cc81a7010c00280030056021c055817d01a60b2c23d897b035e039c07fc35f0c3a23ba073c47b02a6190c22980ff0a9a21cc3c581311479032e16480cb0299034e0028003010e0b2c055817d0056034c073811301363e3c086884311ea23dc8e5876711be13e46354113800a01240498f5515a6151c02b810d1dee02a4058812f1c7a460464340e781a600140018087059602ac0be802b03b6095c23d802901ce076c002809b021a1ae41db834681cf11ec00282cb0bb60adc66e80050596151c2a28e1d037621841d2813d03161b4c36886d50d5e17cc78d82dd1ebe321a069c0c3008600140018087059602ac0be802b12f606bc065814d08f6337401482b70a56151c2a28e1d03420d7c0dd83271031032e7fb833480530c145a04003805200ac23c84750006149c05580d30196024c024848b06ee1a2c1998465134e3b3438480e70a4e3cdc69885b681a700a4015847908ea000c29380ab0196024c245868b08ca0a7476687090ade136c06980e7998215341258db11a2236a405380e681a70f7468d80cf834201ea014c0030056021c05580cb005202ce293809306ee3cdc3e78c5f2356012405989071d461fc46c490268167)) (q (ReplayFast.packedGroup 6 0xdc53b8258806f0134184808905b23864097803701860c141aa909505e5018e03d835f0c3a15ec4d8404d80c600dc02680a99dee0c22026c08905b200dc7b5860f23560964061830509160d54068804d05e502262458088814b3afc129408981a200dc044835505e5022614f803706060104049813301e61ba477b863519a60c2481f841904a60c2c0788e7d04b1018e2198099029900de061829f060a018c8d58259006e088c044826d061102260208214806f00dc14f80a7046e022418480a50b4214a46e9861d06be203c06882f305a20b0a044c063235608dc068821b0192022417940a5860601040498607060601046f1403780c646ac12c823701a20c0c020829f006e029c049854709621294052822301520c246eb837681530c0c020821b0126032417989511bce038a052c4a509620d9429180d1060601042ab824f1eaa0484209835b05e604cc16080f3116a226c375855f0df9018e1818041060a00dc052855701260b8c1d082230152018c12c40a98326086c70640638dde04641c084ab02d6041c6e24037846a0b62001c123053e000c28d803704b2038401b825901860c14091814f2026086c03182e309363f7c36f8be880c700dc12c806304a601241818041053e000c1c1825508f2409c249900d00f60f441b682f2806f012409180c3060a00dc14f80030866128408d82d5029e02a410d819319e20d1c0868ecf0e42418c663873b02ca104208dc43301a205041a3822a80c7048c0318259000636d485340638772115409180c3060a00dc020829f0006146c2ab80930296018c6cc82f30446046c043414b80060a7c091851b01c3034407085be8247052c061830502460a7c0018259212e0bca0a5c0c3060a048c14f800305b2052c12c80d102ab050417a41238246135416c412385b2034425d82e30aee0a7c001851b044a0abc3eb876904a60e741bf82f280070264091830906de0b640aa847500050e3623a825286df0dbc1c5c30906e71f3c12c436f8612260c0b7426d807209b21b6c13502750d8e1d8888c866f172c4cb408b8766022a154c5e7136509b676783d7021a1c9467686ab07de40b402a839480c734bc09a815d123d01861f883b307ae105438d87210e4e1cdc39d8cd31bfa0e2c13684590812102c21c800700c2018c19b85f50b5e0aa47f983c30e02120c2c643619b82094a06dc0db208d0526119814920420d6425f845686bb11ac1ca40038006259a1a3c0030e310cd6001856a8657000c51542478006091a190c00314610c5e0018aa8862b000c5a5430f80062dea184c00316e90c160018aa48607000c5134301800628a217dc003170d0be60018b4685ef000c5a442f380062d12178c00316850bbe0018b4e85d3000c5a642e380062de2170c00317050b760018b9085b3000c5b142cb80062a9a164c00316cd0b160018a20856f000c5b242ab8006288a150c00315450a7e0018b52853b000c5ab429580062baa141c003172d09d60018b9884e7000c5be427180062d82133c003170909960018b8084bf000c5aa425d80062d6a12cc00316e1095e0018b9284a7000c5bb424b80062d7211dc003171908c60018b948447000c5b9422180062e2210cc00316b1085e0018b8e8423000c5af420f80062db20f1c00316a1077e0018b6883b7000c5c541d380062daa0dfc003143d06ee0018a36836f000c51941af800628ba0d6c003143506960018a348317000c50e41858972396c2d1418389861bc20bdc17b10a625f4203896c82f705ec428840512e505ee201840110a9037e77886b3100a0212011c0231cf6037a083cf3112ea041c25d8e7a82eb0584060807388ea01cc0b7c47b00f501ce0018b770ca619b41dc855702de030c4a682a715d60fbc2758b7106ca01cc0018b53002e2ddc0be8b450262057483e88790a32111c1bb416f80062ddc329866d0aae2dcc0b787fb168a2d4c0018b7707e2057447884eb11f905be0018b7716e60fc4329866d0aae19a473b89cc82c3000c56580c116e9056e1f891331bf905360d281228293169c2c984ad0d8505164cb83b1221904ee3ea8e9a824f10a4301837680cf052c1bf806681e30144078874c8243025c3a5411d82ba3c6c35686b30e6e201422d8e6b1a95044e20c8eac8213104c0bd8c76804b472c01240ff801219ca078c3e30701039e28e8d9681b3149c79b87cc81ab025c71f842d085e03342938f37009e3a4c7bd8de710ae1532033c0490186019a057d0b7074602ba069c61321f1032e09f837281633dec8d840ab962e336458a40a3891601241aa82350289026e8d480511fba377c1c183e304123a2c3f5830b010f01447ee81191f2a249203fc6430892372c11c40758a4e12cc2db87b503a9017e88c8dee809b106409d90ac80571654867400da33e01ea002c51d044e1f42001c003000a00345fe40139b123f72006c02b001a017c00980ab0082149c049804d1e6e1bbc29d87cd016500ae0018bfb00060034009807500be026c026807f00562fcc0558093120e2fe45228be5010e17fa03fc003001a01fc04dc00317f6026c001807517e6028c5f2819304423b02051c003005601d404d805f17ea00345f984ef012614744848bf708f20bc403d85e70c2615f426a82ef13e5026e0018013156d021e12082550a5e1fc42b94075801a017c813809300ea) (ReplayFast.packedGroup 6 0x3fc3584061835a06fc10c829d00c2092a06bc1a10f7a0752063c06904fa07ec06385130a2a12c423d85ee818f0c3c11381fb00d23004249851280d301a40f0882301ae07ac06381e704ba032c41a41e781ae07ac0638ff70611044e04c821105de0a0c0d98112818f035c0f5803d008601a40f08823053e005c17981e7018e3d8c1c64215826204f417c41eb81860a5206bc0d71fd2096206bc1dd00d20784021809101ae005c14f41a3806a41046d781cc82fb186424f854282d700240b581ef052e068a0b5d16906ad059609f80de82af3dbc04f411f818a039e01b827300060c3a04fc16502ae027c55b8fdd043e2b1a04fc11f0f9e2b1c073809f02a605f40b3816b0a3a2adc0b2815703d62b3410a8aad20ba40d4307876d1581047e0b5851d08f6055c0f5807b159e1f3c56381070ee6335a04fcab702ca43740ab81eb023e2ab404f86ad194e05f4566903f01a1039e0008ad115a605947ee851d158e0d9411a815703d605940be8acd077208dc073853f083a1da45568cdb0536399c81a82bf20462b0211bc57902dd08d6563836502ae041c28e816502fa12845668ac1009e08ac5568e731e5508ae6db829a838307041c342158eb22b22092cfab024905961e8815702ca0f9c55b81eb042908961408291040a43aa10fc1eb02fe2b2a0b2c15703d60f440b2421582fa2b3446c8aca83d700041138ad082af055c54c417d82ae05f454c41c199be45ba0bec16b044e05f20bfc13f113d05f623c8157018a2adc23a817d02c23ebc35a877100f605ac8448ad282fb00740bf8f85156e11d40b581c103d62b1c7a486b319a605f409f83d71d3507ae0bf89ff008209520e0c01d02fe2adc5718a07140a2b746a28255158d05fe0b58ab702fa04fc7d786b50d661dc46698479159e01ec309857d0a8242da0bec475159505ae0008ad0802714ac00941659a8e2b1a0adc3b11999047604a846508c63d442db40f39f0a3d447aa83310792171c3c04013812a0dda000c15715322adc0008ac700262ab408f8f530d66334c08e8001158e0c1455b81571532004c5568f530d5a025407983770a3213c4569800f08ea2b32079c001158e2adc0ab8a9900262ab47a986b319a6047c0798acd083e04767598aca81e70eac0008ac7156e055c54c8013155a3d4c3568ca7023e40fc068815b1596108c19380f3158204743ac870507722b24567805715a5056e0008ac7156e055c54c8013155a3d4c3598cd3023e3aca009c001158e2adc0ab8a9902b62b2c09f8f250d66334c00984131cf9004e1828ab702ae2a640008ac702b62b2c79286b3100a1ad438684f115a6230456680cd1f06034444482e480030c1404a8001061601044ff80f080030dc4182801315920d9c0008ad3159a2adc0ab8a99027e39c43568749013e37042da80f282b701044ff81f882af02fc182414f89de11e42c584f4829b02544a885692279052e5f8883515f904d60f88be4824707c460c410f821e046c090c259060a0a7c0208303002e29d208dc037052a04667fb829e821f01e40704107807a00d456340b98b821912054c33905fe1a6203fc60f067500661bb8333085235c2009d1a90002304404a80191bea14a4295916f0fc2004a00cc00122de0eac6f98c11095612cc66f897509ce1f843c082890f9a05fa000c0950a4e13c479b8019000245bc6ef84e31ea20f24003825b0a9a319c02884cc800f3d441e480950846154c8cc85d48003000423d84f10a4e02540448075198201fc2a6400180322adc0448001152e2a7454d8a9f026a31b2000c095003213c48d48c5f0a4e3a8c3028d5d08620f34000808919823c2403a863902ae1822000c21b00322aac2788c5f0826149c55b8acd23523a8c32880a90002001c05086ad194e1cdc85981c1156102a67518651023202a456c8c6d156502a67d786ad0d661cdc40280a915620574735845c803313c42098527156e02244058019002a0154038806f01723fbc76685710ca21be4660838504360f440878107023323640548ad8821f2a6c0548a9e8033006406c84c109660a140f59199140208247a881c28033149c79b8019070a02541fc85270a9a33041e584f1085e02246c480cd0a42043a00cc5270a9a33041e580890032014c087c23919820984183902f024a02ec76641079ec22b7a079c21f1581038e19987aa81c300dc062406180c2363a064cdf708b102ce7d78cd51ff102c62a68509034102a61d9815a814f0d240ea40a39f8a0b4c1a180bc812724fc49d866f1279022605f80378186028c01b80930a4e02241d683088113028c01b8089021e08c2051c08904a60a7c01b80930866028c245892d0082149c199830b1e6e09dc2d6854d08f21922051c0370a4e024c199848d0616028c12c82f3104a0b62051c5271e6e098c0584089806e022412c80a308aa030c059408988aa022401b80a704ba030c08740a7811200dc05380c308aa043c16540a78916115403c80a9014e032403c80a302660382053c07908aa122c05380c9821e0b82053c0a70916028c176807908aa05f406480e1821e0c52064c15d105100de01b8272811300dc064848b05f609c40a0808901860c5a064c0c90146030c15080390916097c4958ec28193032404480c30609032624580a30669022620a8ebc809b024c04a8294806f0104181808905b2)))) (q (q (ReplayFast.packedGroup 6 0x16443354067800609fc145816d0e1501866a790c280af01740454013800610bc009404d898212cc104404b826a2fe2024c14b17e9010e7e886e3162d00560218014808b043404f4043800645bc00180710eba053200ac003002a09242158173008604040968f830d31010e00b8003002a10ac0b9844d08e500560018173017a0084898806d002a412c3c08475018211e424680a9006e1a643bb864b0d9e36a440a80e91be2033a01bcf83000500c65fd802d844e2bf2014d0330005007e00f8002804f02fc57e4023817e000a00fc0c1013d00660608002802f0254001c29f004e000c00b80232352006401b8295003e00a4246823b1a8a08c200fc02d061200b41c580270006012c00b80230a4e3cdc01b829508ea11ec063843506421eb400f835f0c3a135c7108807207100b600180172352006401b82951a8a0962013c4550006005c8d48019071200dc14a802700c2351401682f7115221f44648756805b000c00b91a9004e006401b8295004611541c480611a8a0c0409f802d08fa149c79b809706ee10b42178c731a62086c79f860f0165009e016801907e20ecc00180170046149c8d48037052a076c12e8759004e0c543948757012e20041bb84d108261de4381402d802e000c8d48259002e012c01180030a4e006401b8295018e009c3d687291005008e0258023086605d2011c04b00f20584011811b0005009e0018037052a1abc38e8f4910f6086c2498cc08047000c02680178046005c0018037052a0464184402380320e2423d82e3004609cc03d84d30af6275410684e51f1e164c2f589d28047005c1718003006e0a5423d85270091007e0018037052a085444a825e802f0dcc00b82590096000c49685271e6e00641c48037052a35dc7f482df0b6e12ac1e883e303021fc407881b7035e459446c818a802f0b8c12c805100320e2400b8f8f0705005e00c80510712047c7f4801708aa0fc47f18507139213e427b892713ea272a00bc003023e007c0dd81a504ea29d400b8270803f006426989d50af601ec23c82528033006401382e28033088c00180190a4e015c3ae801f1c7d00661118019004e000c01b802d00460314033807902c2093c034829f1f22136426f806b0406000c23c894d2332176c01b8295027e3c9435a86b30dd620140218191033625ac10080450d261a1c346803102163dac2a68189043614640ac883b0699010e4a682cd00d6000c0218037052a0ebc0f0807f0a9901a67c884df00d6000c01b8295092612d463388230196230a033c003009b46a412c402d823e3e440338069005a085a011c019004e000c01b829508fa047c03c894d02c20fdc23583f308c6013403383d70f360bcc001894d07de01ac01b829510462034011812f12d6011478d85e5021610343584067800600dc14a89590225013608f80790242000a016cdc91aed006600c8272804f00b41b98026805b00b400180270a4e13bc01b829508f601261ee843506be0a7c03d861d0551009e0138273009209641848003006e0a541eb879d0e42334c14f813f02fe110410d860f1e110126001802d09de0124070404b81c2000a024c00306ea01e409080031aee12ac7f483e305be149c496820708fa16dc32d832a805b09cc013c003006e0a542ab8019004e00b408f810f1fd20b7c15383d103be08644a98256804f0064013802d82c201e4016403f929640aa013c03f0032155c2778003023e043c021804b129a01ac7c88959004e01a40218003006e139c2d38c2519320fec048819920e500fe00c8003006e0a5416e8219044204fc08783d7007a3a7412b402d8aae047a00cc003006e464c039809e8007006418487cf005a00fc12c8049052a054406182e3061e0a7c04f8003007209cc23a816704a636641114049807e00b400c82e705c60a7c0ba802908ea339417982530eb2088a018c043006100fe00c8308805b0a7c00c8259007e0a54184830f005a0bcc014822703ee09ca01fc259007e13bc00c8309061e094c15180c305e6027c0868cd90e421c9440286ab106e020c09981e903e203440cb82d8807f006423a83088033012412c830f003200fc04f81bf052a0a7c66c87230dba055406884d500ee0b62024c1bf052a030c14f8019013e0c3c0df8295021a012426a82d900ee07c43544049861e06fc0de829480330064187403f837e07aa00cc29f0032019c0df829500060964171827307ae00fc0618eb5013e1c9408686ab19da0fbc7a58da30445006603381bf052a013417180e7053e06740618225013e3f741f583e300920e0c020892110260064052822280cf06fc14a804d03a6084460f84d504ce02b417785fd00cd074e00180490866079c25d8fdd0706078c155820f058a0f8c1f584a70186248412a881302b6027c0ef87f10d160b1c306842f03c2074c89b82f083cf039c061809f03ce0a740f184d500ce097c8578b9a83cf030c04f810d03ce07ec26a82c907ae3b3c01c8ced0e4a0fbc3558039205a073402a908b03bd07ee13282b71d9e019c390833520f60be20f3c155015a0b2403382f6837f0a7c0df8ff7061e096402881e709260e0a0f3cfaf0d66334c09f90f90c2601ec7ee847907a20d820f0c413082a10641bb809705d106fe113830e836f0c840db85ac835b0f7c5d488dc82eb01e40ba827281ff08b401a8f010db6) (q (ReplayFast.packedGroup 6 0x17407d810d1bfa1cb43ad887d15de005c58c8cbb160e130458b851b0aee35ec120806707fe272200bc04d001a2c4c0018b0f0022006404f805d00962c546fe872d0eb621f457787310d56043433383d100ae28440208df31c4e020c58385031c9e218c02f8182801b006404f804d0006008c587804b162a003458c90410e5e1a6c6f98493018e36aa006c0230022006404f804d021a37cc0208a1102ce2c5c0018b0f00ba012c58a801d08f201ec0408b0700a6391a001c041009a012c6f985db00462c5400b800302ce11e466e800d162d000e0958003020a37147ee40039be6008c0268003162e13040194003825605046f9811b009615a407383c91932176c020848502b6008c026807100222c4c0018b11141e2c5400c809f059a0fec077827f098a0434425886310ce210c0d58fdd0a0618640b1812104d2460c42e4003802e012c0268df300462c540a084850bb6010400c817908f605cc03d82090356018408d8003014e2c5c6c18e750afa024a030cdf3002e11ec025812b017604140db8ecd00e5005e0258061002d01ce0d683fa80c337cc0a0804b19be014608d846b0255011600c8044806704ac0a08071059a39ec0288032809b013402580110032027c6f980411fba0f441f183e700c201c42ed8edb01be021c6388d9f00e6045c08840df9fba0f9c02580df18b1021e00c80111fba0f9c6f984c1010e1ac439c806102560fbc1e888db013d01867ee83e71be601340088019013e00d402580611fba0f9c1f18df307a2010402681e90096004400c809f189e296c6258123134a036c00e8f8f029d031623a8c4c80c301842608e43010d018604f8f6f18e101360088019013e00d441580191be605f402687cf00c201440208011013e298c08680c518960e04078812b10960f8c0d78c98818b298c02080c51dfa059c62b417d8f9e004400c809f1f42021e04f80351dde35b462d40618022006404f804b010e31a4030883881bf012c02880410022006404f8df3027e3dbc06f8c4f02b201c40a083811db602f41e885cf0ad2337c039817d18c1021e0258df3092613043dd8c1e8007012c2ed8141023606c42b4814b0276000a00bc017010d06de00b88a0800f005c1634003800e000a079c003002e03ca053c017014d06c60e080028147028c00140e3802e038a0adc01702b5047608e8002835f005c1854127802e049a0a2c0170289060e00b8182830b061400141a7802e265a0d2c01709d901d600b8074825304a400141a392b6000a0cfc55d0005066e00b846e8333005c331419791d2000a0c5c73500050606452800282d305a4001417f9016000a0bec0170b0105e600b83e482ef005c0ea417585fa000a0b9c32f000505c600b8d48803b0074001416d802e156a0b3c01704ed058600b855882ab1c2c0014151802e154a0a6c0170665045e00b811681ef005c07b414b89e2000a0a4c01708c905068b780028277005c240412b9ea2000a092ca830005048600b81b0823f2e74001411b8f02000a08cd0290005044e7c28002821f005c1d841018fea000a07fc171000502f605e800280df01bc001406d80da000a073c01706ed019603280028067005c01940e182e6000a06cc1790005034e0b68002818705dc00140b7816e000a05dc0bb000501c603880028097030c025807b08f211ec01184bb0022006404f8fdd07a2034c06c80db160e2c4c75f8b0e81b701cc7b78c4c81b32c4460d8de51895034e00184bb009601ec0288479129e37ca061c04b00f611e423d80231be612cc0088019013e2c5c62d8c63006a04fc070404b8006008c6f984b30022006404f804b0f9e030c58b8c5b18de00d47778f850d623bb462840c38f9e19b423e8003097600646f984930022008c02587cf0182089402080da8183308c58c8c5d045a04fc069404b804637cc25984bb0926012c3e7809b9622316c37b8c1a809719b46f980110032027c249804b006a3bbc35a87711afa328c0018df30966004400c809f006a3bbc3598cd3027e10cc03984411dd2318c30a8f831769012e0018011004637cc2598493162e35f43b78cd3219a2bbc7ee83d1027611fc09787f51625009e2be8b148023000c00c809f004e000c04c8df3092600445fc80c117fa012c5fd80e700a6026c0388f950f9e1f4c0c3802d1269026e5fe8bf300ba089c152404b948a010403c8df30982012c04d80c28183000c00b8a45008200d46f980c117f613c425584bd04ee03646a98bf7030e2fd4070cca3133d03060018011148a010401a8df3092603845fb80e700a612bc197838117ea0f4420a822f018203443c9818681cf2f9402580fe81c300445fc8df308f2337400640118006291402080351be6124c25d84b317ca2fec78080ff0d5a07bc393801117fa3e145f98ff117ee036e00e8254802337cc2598bfb09762f9478086b50dba1dc4356822d147e290c249851b0a7e150c2bc807b08f211ec5fb8bf5213e186c0be861100220dac1b4858d034e1a747e640c78bce1412062cf6f03463172061c6cb17f903065fa899f17ed02fe00b8336815b2c44068814115f902a600b8362814b3a540334097800602ec0f28124812b005c0a44091a08639cc598408b833e000a03fc27f1cad01de45d807713c619d44ef40778ce219ec4f04073806a036a035cd15031101a61a28fdb0256) (ReplayFast.packedGroup 6 0x9e0298013002e04f40688009007e04c408684ef0016176c038804108f601ec2f380570afa009c02681f91841009e5d380271769014e0098017027a0344004803f027e04bc2778023001601c402087a70052306c81a894320ae0f4467c8d470732089c26480d518b5005e004802300162bf402e802315fa0434009800909de01e400b86d30daa1c742f980ab010606ac013c0230016176c02081f9012a014c068401780462bf423a8b13021a13bc00585db008211ec03d85e700ae009c2bd8b1716320f740a5852702fe06044c78aef02ee13840ae817110c20632009c00909de008c00b801300b202ac390880500be2c440088023106e1e34042405f802e04340048023002613bc02c80ab0e4a1aac04181f3205a1c8466988050e461dc458b84991416283c17a80af0f6216cc0c440598026005c00480230016016402ec26d162101660098017021a13bc011800b0bb6010423d807b0bce015c2bd8b1907ba052c293813b131e0604270817702e2045407680448027005c086800909de00fc7fb8f1b1c421ac42f988390a023efc02b801308f6306a009c4ef0012005c0868e211e361ac42f988390a023efc02b8e231fee004c23d8c5a802713bc0048017021a388478d86b10be620e42808fbf00ae07a43568ca70d6a1bac2498d4b07a23fdc0058071007211ec027869f01a206145d78013019a016407482b110d5016600480171e36034435885f310723efc71085010d66201427780791b520b3c3d889d90562133c2e082d680af27646718862802f008c00585db00e2002401c837500822bf40248e231e36403c5fd86b50d5a2f943758ca703f2025400b8b9a80a704cc09e8aee809b013c489404b827e316a022c695019d00ee0048bfd18de308c25080c0806f02b40688143027a2fd2019d0c1001100a60978101030d00761d58def1c1100366f3808a8017002c0118009007200345888b0f0f5e2bf2006c00d08aa00240058023001e3fdc0868c4b1e961a8c3578f531e362ebc01b811e801f00241ba8bf5009204bc08080ca801b002c004800d001e2fd46a88bf6801f002401c8ff71b32315a006c00b0012312c5f983d701b5002e01180090016003452d8b0f021a003c62886571832013c23a8c4d1b722eb43fd8e67016e03fc0038913059d005e0c280d0801f04340048a5b008207e45d68db901890036005800900ba2c0438e86af0012002c01c800d001e3d4c78d8f4910f604bc09e821b092603448108a2d176a195c5d3400f8016008c007801188ea2c4a007ce61001100360048023007200a40068d991625003638e86af0046002478d8f490f3a21ec09e821b07a2124c0689021206a26ea005c02300822fcc57e8a4508ea2fdc0058b9b03f223945fd400b88ea2fdc1d9841d218e00240118afd06ca1abc38e86ff1e363d2443d81370436124c29a80d120422fea004c003003200240118b0d020e027c5f8800b187a073435186af10621fa2004cbf101122c340048c3f126e002c61e8efd003d002e0048c3f14ae01040058c410032008c04f8b0d006a2fc400681f9001d00365f88023161a006404f803500163104006800f9a522eaa006cc45001230fc0118b0d0032027c01a80711cce023406682bf106235b435a86eb1e4206440c983af009e305a005c00908ea30fa004c023161a2fc400c809f001a002c004851b0aae008c5868bf10032027c77886b319a6005c39b8141025600446208f710772003c068819717560b340a38096802311e45f88023161a04fc00c809f1de21acc40287b10016334c03d861d0e8600dc5d54009988e00240088113187900460118b0d17e200640ab40099886002c2998023161a2fc400c809f1de21acc40286b10be600d409f801719b6295452887b102ca20e41968af503da07cc0048059048e20c4750400b80462c345f88019013e3bc43598cd3100a1ac42f98035027e005c66d8a5514a231143d88f6f02ca30f40ac832d00e2046c120800b188e052c3ae84130212310c21e843b043620e42dc83d315ea07c40f681f30012016460b86970466084c068400b97e2008c586813f0032027c77886b3100a1ec40b2832d02b23dbc61e8cd30d6217cc01a801714aa29442ab8011188220dc823815f17560f641e980cd003a310c41c8af503da07cc00587011fc2106c28f858c803b046c0a081e501e60eac1a0812c80232fc40118b0d0032027c0b281591ede30f409f8ef10d6620143d88c450866295c02081af003a11e40a0812b08c6187426c83f321da00442d68d310c7e155200ec55717e2008c5868019013e05940ac8f6f187a046c6228ef10d6217cc621883908f23e540a0806303e2337c2b08c16802f008c58686ad17e23bc400f4011800630fc5d5800305aa0224586821b0466305c00c809f0022005c00c809f00060224586813f0076028435885f30d6a1b7452a8a51008a20cc122801d065a19b40b5807c803b01ec09f803b01421acc669904d0c1e1ad4375800314ae010441982450cfa19fc0ac815d10d602f46208241035e369428c80e31d5d005e09f803b01421acc669904d0c1e1ad4375800314ae0104085824502b2057405e8c41048206bc6d28e530a32311c0738efb01c60472008c00301122c34038800d9ede30f2001c023001a000c020804d0096004400c809f1be62c545088b0f1626))) (q (q (ReplayFast.packedGroup 6 0x373460f890d10f5012600080111b1500f67338f1f2021008600e87fb01a602dc14d847b004602047338299003e003c08680030002008402e804300fa1c3c0268013162a428402240218022415c11e884e803b008c00f8001003a08f411f826f009e0154007800900720124010803d08ea2bcc6cc8af68093008c00f81a308ea366450a4021803e008c02a800900720d94007810d0002007411e804f047e09bc0318021007a11d402480610a3a1c6c39280910d563d2c59640498046007c0078001009236645974063803e004c01180551629018600f8039009e09bc1bc837b07a2124c82f90c900ca072a02ac0010046007411f823d00220154004405d85260a0453d4055809e09bc6a38f4907a21ac482f90c901d61c7c032887b09261d1a01ec47511c204aa010c04f06b209bc020802102c2417c86484a900ca0722010c04107d2110c01e401d8042007c00e800a8093000423a8b38803b0234011801f002600745d981311629007623a80490282137c23d811300e2001c02a8003003e000400e831d064609ac6f880732141012603880070bb60154020826f06b2013c18e83250c62238431d80490039015600f800f00aa11ec30e40558002004423d835f12b9008600080111121000623d807b003e0004095800a803717bc0398060800311d402e802100020ffc73b806d1d2a02f2000c01f0002190c02e866d08ea00840cc81a1013e178c6f8814100aa006c05840559d5e462c18940218cda0104000864300aa0f74010405d88ea19b402080010f22018c035814b00aa017421083fb025501ae03188af0cda11d40008643033201da031c66d08ea0004321854d0aaa3bec1d58e1d1f6233fc03b401d8f2203d461a80bc80370104000878b111d000623a801d08f60d7c000801b0626008403d401d88f60004011804100360a0413e827b02ee007c00e88bd0296039c8a38088803b0d7c40e8cdd0089000623d80a30bba0104011801b0002207425885091bae17bc0a080e704fe0ffc3c5801c80030104000801b1ed6018c0da81a900ca023430e835f021a217a032c0f70945018e00d84b50a9a14a40518df10bba01543a38513009e1e2c0d280e9013e04aa010c06303420d2c1a481990cc2046c293814b016a3bea00dc02108ea11140a5844f0c7a18dc073816d06be14a42a4801b06323f2413e827b05761a6403f811b2011008623a84450296113c31b80e702da0d7c2a4807921be006e22780a300420194660862d003e006c0358e350179006e03c8e9514f601bc6b78ded0036065412680e522160a340e3406f83b201d2032c06f00ca3c543b082ad00e901ae0518cc10a9e008c31e80bd00fe056400f8e6703fa451c03a84f3163e00245fc8b15021a01aa03fc2810d4a01fa010c0a3014a3be4316844f0082008c4e98c1f01a2087405382db19f60b3c6f08e9f01fe008405e40a79f960a040fc8b1f11210296034801e8147010423d847500aa0d7c05183ab0a520294225816d0a92113c28b87a3126204ac1fa82cd0946188458e81b901c9029623d804100aa11d40cc835f0089028e020805503320544067405582963ce40b4404381f2025201ec81301cd00c608780b8805b4044183837c8023008c00882270022000c418802d18b6007c7fb800e805b007c0018831002200f402189bb043600c40a98a2d0e4a1adc3558f53205a073402a802d009a2ed2008c02900222c5c0b784550cda007c009800b162a044c58c86530af22082003c0070145027e07e8095857a29ea049c56d0a21023e005801e811b003c00f40898282002a043c50d03ba0aec03a4085849a02f2040c475005101f615a8a7a80f309f413d824c80eb01e4105407380f20812034c07904110196032809e80cf067c00440638cda035a030d00b10c9017e2ef806880bb01d41214059827e02ca02bc28701490096047802480a721c40a540198d0620fa000c019000101260388f44807f038478c402d8bb62a12014c019013e008c00b8b10804f3fdc58a4017801e002c1368008801f008c004837515fa003c06880170866050c024401797ea11d45fa801317f2002c23d807b00e21d745fe8bf70ca60664007835f01a2176c02089b5104215e433f868117f6278c4f081f9021e113c0a885491be20baa007c00b00262fe409583ef00e21d745fe800900462bf42ed83650082005c0078bf508f6190c23a807b17ee194c29183b9019210d42098628801f008c57e8433004e003c5fb402780262fe4005814100e21d745fe800906ca0ee420a8027019a051c04b85231bee065a013c00b00e2004c5fc875d17fa0ee40118afd0012461c5cd40178016004c5fc814109a201c43ae8bfd0012008c57e8375002e2e6c013843302720122013cb9b17f6146c004836517ea11ec03d857908ea2fdc20e83b90ca6158a00bc00b00e2004c5fc875d17fa2fec28d812b00462bf42ed80090072010401880a51ada1ad435886eb0e3e005c5fa810302523b9200bcecf0011004e0118009002e009c0168bf5206e00c40138017002600b40048bf500522fdc767871b030e04bc005836500823b847388be501aa2ff2016c0270012005c009800b0bb6010401f8b9b026e03440168bfb012a2f9409a849d117e11da016c017004e0024011802c807f009c00b80090046002c2ed804103f22fec016c02d0cb1) (ReplayFast.packedGroup 6 0xe001800d002e0024007801b0002049400880050002001c04c807b183616940688037118a1f2a008c0050002001c086819d00f6002c08984790256317462b83ef1b722ebc02b806710c601f44d8400d8712002a001c00d0002000c015883518b50036000802b0096003a001c003181600040018007005626a4640400780020034046834f003e043400a800900320074015808f00e2001c0088f491a8e1ac435983d10be61c7c4029035010621ec0f48493039604bc5d78479106e315a00ec001001200740464019800200240468019003b3fdc0144019803e002c00080290002003400f801500120d3c04680130bb611e409582cd02820074089810d0082315c60d8c5d1b72195c5d78c5b028e18e402f809700ae011404a8858802700040098c58800f09bc31c85f9028e001a00ac009002a11e400640158002023400f802300563fdc1b2810d0026002c0688037002a31645308a5d18ae0d441a98f1b1a96388411481130d5a1ac41ea83db092e091462e841b0be6057c3a2902d00b61a5a00ac001003e02340868023002600a406880371fee0d441a98f1b14c2297435885f3205a020c02d8f5b03e90036002807a800f001c18f40058cda0014006861d0119003600f801700020034002866d002a192c1af801f0016006c62b807100a6009c48d8c5c801b0004336800506be007c0158455001e047c0108008800b0004012800518b6001400680190436009400f802b006a02843598cd3011a0054183831b0c1e01648268bb5007e318a002c00d0032086c00f802b006a02843598cd3000a3a6c1eb8008800b009400f802b006a0054307800480570004014400d800200940068023011a0054336802d0c8a172c81a87a6800b0014000801f0afa002c62c8113005500b608780148057000462d857918b900660008025002a19b400c85cd034d009e00a866d1a5604641284019801a00c478a80150cda0064013803b1a55009e0008025002200b400a866d004d00660008025002200b433680150032009e08780b9004d00660008025003e010400680311e2a00bc3368015007a00ac2fd8019110e04643328f1502320714021804705722c72023c175012601d2021c1c503ae3f4a01dc18b1e0d00c60008025002a19b42e481a6805b0004012802f0cda005401e802b001a0c341888041005a056c78a81c50f6602f2016c00100820054188830d004a00bc336803d0056003469682b302b60712012c00d0466005431f862f0cda00b43d484b50a9e14a401281ff0f4500962ed8024805b006c00f400d801a007c00581130035009e0168963131a1a044c4400d803e0054336803b001a18bc31f800b004a006a006c0010cda003401780150056009c005897f02550036000800d0cda000c00a919d000200543368030804f000400680150cda000c021919d004e00c60188516804f010c017803b004e09f42738088808700ec0138041002a18bc31f804302da109c2d68485001601c402383928087005431f866d008617ac01d80150c7e18bc336800b004b0104012404788e201e405e403b8bb6002a013c0150cda0c640138023047a00542a58042805f000400a866d1245009e013806d05160a3c0618084804f005433683190002009c3368003002a00ec8ce800d214200040118003002a19b44e980a9071e039c53d8fad0366104c0178ebd2341009e000802700770054336803b0a8a0c64021c00d0a2e006a01dc041029a074400dc0010026005c62c400d801a09e4140801f00d20054336801b0c5e18fc00580258002007409583290b59006e0008023003e00ec00b8001009a0022006c01f00d20054039828f05220a1414481d703ba0764011801b001a0004008866d002a00ac00f807303ba0a3c08780bf0172050401283fd02f5009e00a866d0289003600a866d0c7e00342a28319067900360e880e70b4e109c006401b847a15242a5862f0c7e039c2488de70b5a109c04540158cda006c00a82b31a5a007c3d980468037007c005801f002a19b4038801b0342009c0c5805102ed009e0cc81190085006e0438140802b007c00a801b004e0682023c11b0015009e000866d08fa014400540158092013c013801b000219b419f8cb50046007c436804300aa052423480150386159c2938515011a00440d98047021a3ec4420405580e2066c08d405188d204aa027c027009e0144336801b0296073c03b405180a2007c00080230016004c007811318d22c5462c8c610022184c02c4051804e013e00f866d001603d408d404d9836316c250809a804f009c024c01b00ed009e336846d036d006e000801b0046007c004800b0026003c089802718b1006e000804d009209ec144801f0cda11f418980d9003604ac08d84630482039c28c8009002e00a44a28c1a809b012413d866d0dda0a2c00f8df1012a17bc2e189d680930004336847d0cda01242f783130b86144c02681e50499013602085dd02aa02dc1ae808e809301e4028808e808705dc0938664807b00042c785990c8900b64b08676800300040a9801f08f600240468001025e0d7c010c61d01a2008c03d8013001604340c786d30d5e3c6c0408b151626044c0cc891b1631007626c814080030024000801100423d24358871f003a000c00f829b019a1fec024903504564044016803d004a037432080430026)) (q (ReplayFast.packedGroup 1 0x8c00480390006002c000812b021a00cc2498227013a1ac42f9883903d2145c04f8863000a14dc34788668007000c0154005800e217a000c0011621) (ReplayFast.packedGroup 0 0x7c00b8013001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26349 : (runProg 6 (evenMask 217) (s26349,get4 s26349 0) p26349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h80 h85 h88 h100 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u112 := (R (R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4432 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,Z6014,Z1031,Z1031⟩,⟨(R u44 Z2226 44),(R Z7438 u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z165 u36 36),Z5083,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z1382 91),Z6564,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2490 57),Z7756,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3282⟩,⟨⟨(R u91 Z554 91),(R Z5299 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1530,(R Z6940 u80 80),Z1530,Z1530⟩,Z2662,Z3579⟩,⟨⟨(R Z774 u80 80),Z5496,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7118,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z2881 u24 24),Z3830⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4574 u36 36) u100 100) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1102 21),Z6114,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2307 101),(R (R Z7509 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3182⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5107,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1400 27),Z6729,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2560,Z3351⟩,⟨⟨(R Z643 u5 5),(R (R Z5353 u36 36) u100 100),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1549,Z6990,Z1549,Z1549⟩,(R u37 Z2714 37),Z3637⟩,⟨⟨Z898,(R Z5594 u120 120),Z898,Z898⟩,⟨(R u37 Z1883 37),(R Z7301 u80 80),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2939 121),Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4911 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R (R Z6302 u24 24) u80 80) u88 88),Z1148,Z1148⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z7647 u24 24) u88 88),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3203⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z5155 u36 36) u100 100),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u21 Z1455 21),(R (R Z6794 u24 24) u88 88),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2586,Z3390⟩,⟨⟨Z687,(R (R Z5421 u36 36) u100 100),Z687,Z687⟩,⟨(R u91 Z1590 91),Z7036,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2777 u38 38),Z3710⟩,⟨⟨Z929,Z5752,Z929,Z929⟩,⟨(R u57 Z2070 57),Z7351,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2973 121),Z4146⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5012 u36 36) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6471 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2407 u48 48),(R (R Z7678 u24 24) u88 88),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3252⟩,⟨⟨(R u74 Z501 74),Z5213,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1506,Z6872,Z1506,Z1506⟩,Z2632,Z3508⟩,⟨⟨Z733,Z5461,Z733,Z733⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7080 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2824,Z3763⟩,⟨⟨(R u91 Z977 91),(R (R Z5787 u36 36) u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u74 Z2150 74),Z7392,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 (R u91 Z3040 91) 121),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4516 u36 36) u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1038 u88 88),(R Z6044 u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R Z7449 u80 80),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u72 Z173 72),Z5087,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1387 91),Z6660,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2523 121),Z7768,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3297⟩,⟨⟨Z560,Z5312,Z560,Z560⟩,⟨Z1537,Z6957,Z1537,Z1537⟩,Z2675,Z3595⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z5505 u120 120),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1765,Z7128,Z1765,Z1765⟩,(R u57 Z2915 57),Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4582 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z6130,Z1112,Z1112⟩,⟨(R u101 Z2316 101),Z7555,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3187⟩,⟨⟨(R Z298 u102 102),Z5112,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u27 Z1404 27),Z6746,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2571,Z3357⟩,⟨⟨Z668,(R (R Z5376 u36 36) u100 100),Z668,Z668⟩,⟨Z1553,Z6999,Z1553,Z1553⟩,(R u101 Z2732 101),Z3644⟩,⟨⟨Z910,(R (R Z5670 u36 36) u100 100),Z910,Z910⟩,⟨(R u101 Z1899 101),(R (R Z7332 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2943 121),Z3881⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4934,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1194,(R (R Z6354 u24 24) u88 88),Z1194,Z1194⟩,⟨Z2361,(R (R Z7651 u24 24) u88 88),Z2361,Z2361⟩,Z3207⟩,⟨⟨(R Z429 u10 10),Z5184,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1477,(R (R Z6820 u24 24) u88 88),Z1477,Z1477⟩,Z2590,Z3446⟩,⟨⟨(R u74 Z704 74),Z5431,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1597 91),Z7058,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2788,Z3742⟩,⟨⟨Z933,(R (R (R Z5764 u36 36) u100 100) u120 120),Z933,Z933⟩,⟨(R u121 Z2102 121),Z7358,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2977 121),Z4178⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5020 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1331 u10 10),(R (R Z6478 u24 24) u88 88),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2414 112),(R (R Z7682 u24 24) u88 88),(R u112 Z2414 112),(R u112 Z2414 112)⟩,Z3262⟩,⟨⟨(R u74 Z509 74),Z5221,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1510,Z6883,Z1510,Z1510⟩,Z2644,Z3522⟩,⟨⟨Z747,(R (R Z5470 u36 36) u100 100),Z747,Z747⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7086,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2845,Z3810⟩,⟨⟨Z989,Z5814,Z989,Z989⟩,⟨(R u74 Z2162 74),(R Z7407 u80 80),(R u74 Z2162 74),(R u74 Z2162 74)⟩,Z3074,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4542,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6056 u24 24) u88 88),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R Z7477 u80 80),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,Z3166⟩,⟨⟨(R Z191 u100 100),(R (R Z5092 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1391 91),Z6684,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2537,Z7837,Z2537,Z2537⟩,(R u112 Z3306 112)⟩,⟨⟨(R u74 Z605 74),Z5321,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1541,(R (R Z6976 u24 24) u88 88),Z1541,Z1541⟩,(R (R Z2694 u100 100) u120 120),Z3614⟩,⟨⟨Z830,Z5533,Z830,Z830⟩,⟨Z1811,Z7139,Z1811,Z1811⟩,(R u121 Z2931 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1138,Z6150,Z1138,Z1138⟩,⟨Z2325,(R (R Z7637 u24 24) u88 88),Z2325,Z2325⟩,Z3194⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5127,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1424 91),Z6770,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2578,Z3375⟩,⟨⟨Z673,(R (R Z5380 u36 36) u100 100),Z673,Z673⟩,⟨(R u27 Z1565 27),Z7007,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2748 u85 85),Z3651⟩,⟨⟨Z918,(R (R (R Z5713 u36 36) u100 100) u120 120),Z918,Z918⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7338 u24 24) u88 88),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u57 Z2948 57),Z4054⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4957,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z6453 u24 24) u88 88),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2374,(R (R Z7657 u24 24) u88 88),Z2374,Z2374⟩,Z3211⟩,⟨⟨(R u65 Z443 65),(R Z5189 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1498 u85 85),(R (R Z6826 u24 24) u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2594,Z3469⟩,⟨⟨(R u74 Z715 74),Z5445,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1609,(R Z7068 u80 80),Z1609,Z1609⟩,(R (R Z2803 u102 102) u120 120),Z3747⟩,⟨⟨(R u27 Z941 27),(R (R (R Z5775 u36 36) u100 100) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2117,Z7368,Z2117,Z2117⟩,(R u121 Z2981 121),Z4194⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5061,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1351,(R (R Z6486 u24 24) u88 88),Z1351,Z1351⟩,⟨Z2421,(R (R Z7686 u24 24) u88 88),Z2421,Z2421⟩,Z3266⟩,⟨⟨(R u27 Z524 27),(R (R Z5269 u36 36) u100 100),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1514,Z6921,Z1514,Z1514⟩,Z2648,Z3563⟩,⟨⟨Z764,Z5476,Z764,Z764⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7108 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2855 u103 103) u120 120),Z3816⟩,⟨⟨Z1005,Z5866,Z1005,Z1005⟩,⟨(R u44 Z2175 44),(R (R (R Z7424 u24 24) u80 80) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z3102 u108 108),(R (R Z4332 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4560 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6096,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2285 37),(R (R Z7503 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3175⟩,⟨⟨Z247,Z5101,Z247,Z247⟩,⟨(R u27 Z1396 27),(R (R Z6719 u24 24) u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2553,Z3322⟩,⟨⟨Z637,Z5326,Z637,Z637⟩,⟨Z1545,(R (R Z6980 u24 24) u88 88),Z1545,Z1545⟩,Z2700,Z3620⟩,⟨⟨(R u65 Z872 65),Z5579,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1817 u103 103),Z7165,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2935 121),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z6246 u24 24) u88 88),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z7641 u24 24) u88 88),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3199⟩,⟨⟨(R u72 Z332 72),(R (R Z5151 u36 36) u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1428 91),(R Z6784 u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2582,Z3382⟩,⟨⟨Z680,Z5410,Z680,Z680⟩,⟨(R u91 Z1580 91),Z7028,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2768,Z3666⟩,⟨⟨Z923,(R Z5748 u120 120),Z923,Z923⟩,⟨(R u37 Z1972 37),(R (R Z7342 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57),Z4110⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4969 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6458 u24 24) u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2403 u48 48),(R (R Z7674 u24 24) u88 88),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3234⟩,⟨⟨(R u74 Z497 74),Z5193,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1502,Z6850,Z1502,Z1502⟩,Z2623,Z3489⟩,⟨⟨Z724,Z5452,Z724,Z724⟩,⟨Z1636,(R Z7073 u80 80),Z1636,Z1636⟩,Z2811,Z3753⟩,⟨⟨(R u91 Z967 91),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 Z2129 44),Z7385,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4210⟩⟩,⟨⟨⟨Z141,Z5072,Z141,Z141⟩,⟨(R u91 Z1378 91),(R (R Z6491 u24 24) u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 (R u104 Z2469 104) 112),Z7721,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,Z3273⟩,⟨⟨(R u91 Z544 91),(R (R Z5274 u36 36) u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1524,Z6928,Z1524,Z1524⟩,Z2654,Z3572⟩,⟨⟨Z770,Z5482,Z770,Z770⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7114 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2861,Z3824⟩,⟨⟨Z1018,Z5872,Z1018,Z1018⟩,⟨(R Z2217 u108 108),(R (R (R Z7430 u24 24) u80 80) u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z3118 57),(R (R Z4384 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4476 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1035,Z6024,Z1035,Z1035⟩,⟨(R u44 Z2227 44),(R Z7440 u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z5084 u120 120),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1383 91),Z6580,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2499 57),Z7757,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3291⟩,⟨⟨(R u91 Z555 91),Z5305,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1531,(R Z6942 u80 80),Z1531,Z1531⟩,Z2665,Z3589⟩,⟨⟨(R Z775 u80 80),Z5497,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7122,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R Z2883 u24 24) u40 40),Z3835⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4576 u36 36) u100 100) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1103 21),Z6116,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2310 101),(R (R Z7510 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3183⟩,⟨⟨(R u72 Z284 72),Z5109,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u27 Z1401 27),(R Z6733 u80 80),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2563,Z3352⟩,⟨⟨(R Z644 u5 5),Z5354,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1550,Z6992,Z1550,Z1550⟩,(R u37 (R u21 Z2716 21) 37),Z3639⟩,⟨⟨Z904,(R (R Z5609 u36 36) u100 100),Z904,Z904⟩,⟨(R u37 Z1885 37),(R Z7303 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2940 121),Z3877⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4927 u36 36) u100 100),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1163 21),(R (R (R Z6303 u24 24) u80 80) u88 88),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2356 112),(R (R Z7648 u24 24) u88 88),(R u112 Z2356 112),(R u112 Z2356 112)⟩,Z3204⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5156 u36 36) u100 100),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u21 Z1456 21),Z6804,(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z2587,Z3403⟩,⟨⟨Z691,Z5425,Z691,Z691⟩,⟨(R u91 Z1591 91),Z7054,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2778 u38 38),Z3726⟩,⟨⟨Z930,(R (R (R Z5757 u36 36) u100 100) u120 120),Z930,Z930⟩,⟨Z2086,Z7353,Z2086,Z2086⟩,(R u121 Z2974 121),(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5017 u36 36) u100 100) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R (R Z6472 u24 24) u88 88),Z1307,Z1307⟩,⟨(R u112 Z2409 112),(R (R Z7679 u24 24) u88 88),(R u112 Z2409 112),(R u112 Z2409 112)⟩,Z3258⟩,⟨⟨(R u74 Z506 74),(R Z5218 u120 120),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1507,Z6873,Z1507,Z1507⟩,Z2639,Z3512⟩,⟨⟨Z734,Z5463,Z734,Z734⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7083 u24 24) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2827,Z3780⟩,⟨⟨(R u91 Z979 91),(R (R Z5788 u36 36) u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u74 Z2152 74),Z7397,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4518,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u88 88),(R (R Z6053 u24 24) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R Z7450 u80 80),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R u121 Z3150 121)⟩,⟨⟨Z175,Z5089,Z175,Z175⟩,⟨(R u91 Z1388 91),Z6666,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2525 121),Z7785,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u112 Z3300 112)⟩,⟨⟨Z565,Z5315,Z565,Z565⟩,⟨Z1538,(R (R Z6971 u24 24) u88 88),Z1538,Z1538⟩,Z2677,Z3596⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z5506,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R Z1786 u36 36),Z7131,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u57 Z2923 57),Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4584 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z6134,Z1113,Z1113⟩,⟨(R u101 Z2317 101),Z7559,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3188⟩,⟨⟨Z300,Z5114,Z300,Z300⟩,⟨(R u91 Z1421 91),(R Z6764 u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2573,Z3359⟩,⟨⟨Z669,(R (R Z5377 u36 36) u100 100),Z669,Z669⟩,⟨(R u27 Z1554 27),Z7003,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2734 101),Z3645⟩,⟨⟨Z911,Z5677,Z911,Z911⟩,⟨(R u101 Z1901 101),(R (R Z7333 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2944 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4942 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z6356 u24 24) u88 88),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u112 Z2367 112),(R (R Z7654 u24 24) u88 88),(R u112 Z2367 112),(R u112 Z2367 112)⟩,Z3208⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5185,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1483,(R (R Z6823 u24 24) u88 88),Z1483,Z1483⟩,Z2591,Z3447⟩,⟨⟨Z705,Z5432,Z705,Z705⟩,⟨(R u91 Z1598 91),Z7062,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2797,Z3743⟩,⟨⟨Z934,(R (R Z5765 u36 36) u100 100),Z934,Z934⟩,⟨(R u121 Z2106 121),Z7360,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121),Z4182⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5051 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u74 Z1345 74),(R (R Z6480 u24 24) u88 88),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u112 Z2415 112),(R (R Z7683 u24 24) u88 88),(R u112 Z2415 112),(R u112 Z2415 112)⟩,Z3263⟩,⟨⟨(R u74 Z510 74),Z5233,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1511,(R (R Z6889 u24 24) u88 88),Z1511,Z1511⟩,Z2645,Z3524⟩,⟨⟨Z750,(R (R Z5471 u36 36) u100 100),Z750,Z750⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7090,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2847,Z3811⟩,⟨⟨Z992,Z5815,Z992,Z992⟩,⟨(R u74 Z2163 74),(R Z7408 u80 80),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R Z3099 u108 108),(R (R Z4274 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6068,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2276,(R Z7483 u80 80),Z2276,Z2276⟩,Z3172⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z5097,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1392 91),Z6696,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2541,Z7843,Z2541,Z2541⟩,(R u112 Z3309 112)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5322,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1542,(R (R Z6977 u24 24) u88 88),Z1542,Z1542⟩,(R (R Z2696 u100 100) u120 120),Z3615⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5540,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1812 u100 100) u103 103),Z7140,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u121 Z2932 121),Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4710 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,Z6152,Z1139,Z1139⟩,⟨Z2329,(R (R Z7638 u24 24) u88 88),Z2329,Z2329⟩,Z3195⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z5128 u36 36) u100 100),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1425 91),Z6773,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2579,Z3376⟩,⟨⟨Z674,Z5388,Z674,Z674⟩,⟨(R u27 Z1566 27),Z7022,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2753,Z3661⟩,⟨⟨Z920,(R (R Z5714 u36 36) u100 100),Z920,Z920⟩,⟨(R u37 Z1969 37),(R (R Z7339 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2949 57),Z4068⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4958,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),(R (R Z6454 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2380 u102 102),(R (R Z7658 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3219⟩,⟨⟨(R u65 Z450 65),Z5190,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u85 85),(R (R Z6827 u24 24) u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2600,Z3470⟩,⟨⟨(R u74 Z716 74),Z5446,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1618,(R (R (R Z7070 u24 24) u80 80) u88 88),Z1618,Z1618⟩,(R Z2804 u102 102),Z3749⟩,⟨⟨(R u27 Z945 27),(R (R Z5776 u36 36) u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2118 44),Z7369,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2982 121),Z4198⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5063 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u74 Z1352 74),(R (R Z6488 u24 24) u88 88),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2434 u103 103),(R (R Z7687 u24 24) u88 88),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3268⟩,⟨⟨(R u27 Z528 27),(R (R Z5271 u36 36) u100 100),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1515,Z6923,Z1515,Z1515⟩,Z2649,Z3564⟩,⟨⟨Z765,Z5478,Z765,Z765⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7109 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2856 u103 103) u120 120),Z3817⟩,⟨⟨Z1009,(R Z5869 u120 120),Z1009,Z1009⟩,⟨Z2207,(R (R (R Z7425 u24 24) u80 80) u88 88),Z2207,Z2207⟩,(R Z3103 u108 108),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4566 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R Z6109 u80 80),Z1095,Z1095⟩,⟨(R u37 Z2290 37),(R (R Z7506 u24 24) u88 88),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3178⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5103,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1397 27),Z6722,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2554,Z3326⟩,⟨⟨(R Z639 u5 5),Z5334,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1546,(R (R Z6981 u24 24) u88 88),Z1546,Z1546⟩,(R u37 Z2703 37),Z3632⟩,⟨⟨(R Z878 u85 85),Z5584,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1879 37),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2936 121),Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z6248 u24 24) u88 88),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z7642 u24 24) u88 88),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3200⟩,⟨⟨(R u72 Z334 72),(R (R Z5152 u36 36) u100 100),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1429 91),(R Z6787 u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2583,Z3384⟩,⟨⟨Z681,(R Z5412 u120 120),Z681,Z681⟩,⟨(R u91 Z1584 91),Z7029,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2771,Z3668⟩,⟨⟨Z924,(R Z5749 u120 120),Z924,Z924⟩,⟨(R u37 Z1973 37),Z7344,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2953 57),Z4114⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4981 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6460 u24 24) u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2404 u48 48),(R (R Z7675 u24 24) u88 88),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3239⟩,⟨⟨(R u74 Z498 74),Z5194,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1503,Z6854,Z1503,Z1503⟩,Z2626,Z3491⟩,⟨⟨Z726,Z5453,Z726,Z726⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7076 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2813,Z3754⟩,⟨⟨(R u91 Z970 91),(R (R (R Z5784 u36 36) u100 100) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z2131 44),Z7386,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4214 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5073,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1379 91),(R (R Z6492 u24 24) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 (R u104 Z2475 104) 112),Z7736,(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,Z3275⟩,⟨⟨(R u91 Z546 91),(R (R Z5275 u36 36) u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1527,Z6930,Z1527,Z1527⟩,Z2656,Z3574⟩,⟨⟨(R Z771 u80 80),(R Z5484 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7115 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2864,Z3827⟩,⟨⟨Z1025,(R (R Z5907 u24 24) u88 88),Z1025,Z1025⟩,⟨(R Z2219 u108 108),(R (R (R Z7431 u24 24) u80 80) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3132 121),(R Z4406 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1036 u88 88),Z6026,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2233 44),(R Z7442 u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z5085,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1384 91),Z6592,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2516 121),Z7759,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u91 Z557 91),(R Z5307 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1533,(R Z6944 u80 80),Z1533,Z1533⟩,(R Z2668 u36 36),Z3591⟩,⟨⟨Z780,Z5500,Z780,Z780⟩,⟨(R Z1762 u100 100),Z7124,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2884 u24 24) u40 40),Z3837⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4578 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1104 21),(R (R Z6122 u24 24) u88 88),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z2311 101),(R (R Z7511 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3184⟩,⟨⟨(R u72 Z285 72),Z5110,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1402 27),(R (R Z6736 u24 24) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2568,Z3353⟩,⟨⟨Z665,Z5357,Z665,Z665⟩,⟨Z1551,Z6996,Z1551,Z1551⟩,(R u37 (R u21 Z2719 21) 37),Z3641⟩,⟨⟨Z906,(R Z5648 u120 120),Z906,Z906⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7304 u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2941 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4928,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1164 21),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2358 112),(R (R Z7649 u24 24) u88 88),(R u112 Z2358 112),(R u112 Z2358 112)⟩,Z3205⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5162,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1470,(R (R Z6818 u24 24) u88 88),Z1470,Z1470⟩,Z2588,Z3441⟩,⟨⟨(R u74 Z702 74),Z5428,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1592 91),(R (R Z7056 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2784,Z3727⟩,⟨⟨Z931,(R (R Z5762 u36 36) u100 100),Z931,Z931⟩,⟨(R u121 Z2093 121),Z7356,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2975 121),(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5018 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1329,(R (R Z6474 u24 24) u88 88),Z1329,Z1329⟩,⟨(R u112 Z2411 112),(R (R Z7680 u24 24) u88 88),(R u112 Z2411 112),(R u112 Z2411 112)⟩,Z3259⟩,⟨⟨(R u74 Z507 74),Z5219,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1508,Z6876,Z1508,Z1508⟩,Z2641,Z3517⟩,⟨⟨Z737,(R (R Z5465 u36 36) u100 100),Z737,Z737⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7084,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2829,Z3784⟩,⟨⟨(R u91 Z980 91),Z5808,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2160,(R (R (R Z7399 u24 24) u80 80) u88 88),Z2160,Z2160⟩,Z3052,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4522,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1041 u88 88),(R (R Z6054 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u44 Z2246 44) u48 48),(R Z7475 u80 80),(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,Z3155⟩,⟨⟨Z181,Z5090,Z181,Z181⟩,⟨(R u91 Z1389 91),Z6668,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2529 121),Z7789,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u112 Z3302 112)⟩,⟨⟨(R u44 Z583 44),(R (R Z5317 u36 36) u100 100),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1539,(R (R Z6972 u24 24) u88 88),Z1539,Z1539⟩,Z2682,Z3603⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z5507,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R Z1787 u36 36),Z7132,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2929 57),Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4588 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z6136,Z1114,Z1114⟩,⟨(R u101 Z2320 101),(R (R Z7633 u24 24) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5115,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1422 91),(R (R Z6767 u24 24) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2574,Z3372⟩,⟨⟨Z670,(R (R (R Z5378 u36 36) u100 100) u120 120),Z670,Z670⟩,⟨(R u27 Z1559 27),Z7004,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2738 101),Z3647⟩,⟨⟨Z913,Z5678,Z913,Z913⟩,⟨(R u101 Z1902 101),(R (R Z7334 u24 24) u88 88),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2945 121),Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4952,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z6450 u24 24) u88 88),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u112 Z2368 112),(R (R Z7655 u24 24) u88 88),(R u112 Z2368 112),(R u112 Z2368 112)⟩,Z3209⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5187 u120 120),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1494 u85 85),(R (R Z6824 u24 24) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2592,Z3449⟩,⟨⟨Z707,(R (R Z5433 u36 36) u100 100),Z707,Z707⟩,⟨Z1603,Z7063,Z1603,Z1603⟩,(R (R Z2800 u102 102) u120 120),Z3745⟩,⟨⟨Z935,(R (R Z5767 u36 36) u100 100),Z935,Z935⟩,⟨(R u121 Z2109 121),Z7364,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2979 121),Z4186⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5052 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u74 Z1347 74),(R (R Z6482 u24 24) u88 88),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2418 112),(R (R Z7684 u24 24) u88 88),(R u112 Z2418 112),(R u112 Z2418 112)⟩,Z3264⟩,⟨⟨(R u74 Z511 74),(R (R Z5248 u36 36) u100 100),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1512,(R Z6917 u80 80),Z1512,Z1512⟩,Z2646,Z3525⟩,⟨⟨Z761,Z5473,Z761,Z761⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7093,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2850,Z3813⟩,⟨⟨Z999,Z5816,Z999,Z999⟩,⟨(R Z2164 u108 108),(R Z7409 u80 80),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3100,(R (R Z4276 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6084,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z2278 37),(R (R Z7501 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3173⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5099,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1393 91),Z6712,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2548,Z7848,Z2548,Z2548⟩,(R Z3312 u120 120)⟩,⟨⟨Z618,(R Z5323 u120 120),Z618,Z618⟩,⟨Z1543,(R (R Z6978 u24 24) u88 88),Z1543,Z1543⟩,(R (R Z2698 u100 100) u120 120),Z3616⟩,⟨⟨(R u65 Z859 65),Z5556,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7158,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u121 Z2933 121),Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4714 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z6162,Z1140,Z1140⟩,⟨Z2339,(R (R Z7639 u24 24) u88 88),Z2339,Z2339⟩,Z3197⟩,⟨⟨(R Z326 u5 5),(R Z5134 u120 120),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1426 91),Z6777,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2580,Z3378⟩,⟨⟨Z675,Z5389,Z675,Z675⟩,⟨(R u27 Z1571 27),Z7023,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2760,Z3663⟩,⟨⟨Z921,(R (R Z5716 u36 36) u100 100),Z921,Z921⟩,⟨(R u37 Z1970 37),(R (R Z7340 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2950 57),(R (R Z4084 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,Z4963,Z88,Z88⟩,⟨Z1254,(R (R Z6455 u24 24) u88 88),Z1254,Z1254⟩,⟨Z2382,(R (R Z7659 u24 24) u88 88),Z2382,Z2382⟩,Z3232⟩,⟨⟨(R u74 Z488 74),Z5191,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1500,(R (R Z6828 u24 24) u88 88),Z1500,Z1500⟩,Z2616,Z3471⟩,⟨⟨Z717,(R Z5450 u120 120),Z717,Z717⟩,⟨Z1622,(R Z7071 u80 80),Z1622,Z1622⟩,(R (R Z2805 u102 102) u120 120),Z3750⟩,⟨⟨(R u27 Z954 27),(R (R (R Z5779 u36 36) u100 100) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u44 Z2119 44),Z7383,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4202⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5069 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R (R Z6489 u24 24) u88 88),Z1355,Z1355⟩,⟨(R u112 (R u104 Z2463 104) 112),Z7695,(R u112 (R u104 Z2463 104) 112),(R u112 (R u104 Z2463 104) 112)⟩,Z3269⟩,⟨⟨(R u27 Z531 27),(R (R Z5272 u36 36) u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1516,Z6926,Z1516,Z1516⟩,Z2651,Z3566⟩,⟨⟨Z766,Z5479,Z766,Z766⟩,⟨Z1712,(R (R Z7112 u24 24) u88 88),Z1712,Z1712⟩,(R (R Z2857 u103 103) u120 120),Z3820⟩,⟨⟨(R Z1011 u24 24),(R Z5870 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2211,(R (R (R Z7428 u24 24) u80 80) u88 88),Z2211,Z2211⟩,(R u57 Z3106 57),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4568 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1100 21),(R Z6110 u80 80),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z2291 37),(R (R Z7507 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3180⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5104,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1398 27),Z6725,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2557,Z3339⟩,⟨⟨(R Z640 u5 5),Z5338,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1547,Z6986,Z1547,Z1547⟩,(R u37 (R u21 Z2710 21) 37),Z3633⟩,⟨⟨Z883,Z5586,Z883,Z883⟩,⟨(R u37 Z1880 37),(R Z7296 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2937 121),Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4730,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z6288,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z7643 u24 24) u88 88),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3201⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5153 u36 36) u100 100) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1430 91),(R Z6788 u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2584,Z3385⟩,⟨⟨Z685,(R Z5413 u120 120),Z685,Z685⟩,⟨(R u91 Z1585 91),Z7031,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2774 u38 38),Z3670⟩,⟨⟨Z925,Z5750,Z925,Z925⟩,⟨(R u37 Z1974 37),Z7347,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2954 57),Z4118⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4988,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6469 u24 24) u88 88),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2405 u48 48),(R (R Z7676 u24 24) u88 88),(R Z2405 u48 48),(R Z2405 u48 48)⟩,Z3246⟩,⟨⟨(R u74 Z499 74),Z5196,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1504,Z6855,Z1504,Z1504⟩,Z2627,Z3495⟩,⟨⟨Z728,(R (R Z5454 u36 36) u100 100),Z728,Z728⟩,⟨(R Z1655 u80 80),(R Z7077 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2815,Z3756⟩,⟨⟨(R u91 Z971 91),(R (R (R Z5785 u36 36) u100 100) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2142 u10 10),Z7390,(R Z2142 u10 10),(R Z2142 u10 10)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4216 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5074,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),Z6518,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u112 (R (R Z2484 u80 80) u108 108) 112),Z7737,(R u112 (R (R Z2484 u80 80) u108 108) 112),(R u112 (R (R Z2484 u80 80) u108 108) 112)⟩,Z3277⟩,⟨⟨(R u91 Z548 91),(R (R Z5276 u36 36) u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1528,(R (R (R Z6934 u24 24) u80 80) u88 88),Z1528,Z1528⟩,Z2658,Z3575⟩,⟨⟨(R Z772 u80 80),Z5485,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1737 u38 38),(R (R Z7116 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2870,Z3828⟩,⟨⟨Z1029,(R (R Z5982 u24 24) u88 88),Z1029,Z1029⟩,⟨(R Z2220 u108 108),(R (R (R Z7432 u24 24) u80 80) u88 88),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3136 121),Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4514 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1037 u88 88),Z6028,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2239 44),(R Z7448 u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u72 Z172 72),Z5086,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z1385 91),Z6596,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2519 121),Z7761,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u112 Z3296 112)⟩,⟨⟨(R u91 Z558 91),(R Z5308 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1535,(R (R Z6947 u24 24) u88 88),Z1535,Z1535⟩,(R Z2673 u36 36),Z3593⟩,⟨⟨Z783,(R Z5503 u120 120),Z783,Z783⟩,⟨(R Z1763 u102 102),Z7126,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R Z2885 u24 24) u40 40),Z3841⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4580 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1105 21),(R (R Z6124 u24 24) u88 88),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2313 101),Z7529,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3186⟩,⟨⟨(R u72 Z287 72),(R Z5111 u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1403 27),Z6742,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2570,Z3355⟩,⟨⟨Z666,(R (R Z5374 u36 36) u100 100),Z666,Z666⟩,⟨Z1552,Z6997,Z1552,Z1552⟩,(R u101 Z2729 101),Z3642⟩,⟨⟨Z908,(R (R (R Z5668 u36 36) u100 100) u120 120),Z908,Z908⟩,⟨(R u101 Z1898 101),(R (R Z7308 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2942 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4929,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R Z6346 u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u112 Z2359 112),(R (R Z7650 u24 24) u88 88),(R u112 Z2359 112),(R u112 Z2359 112)⟩,Z3206⟩,⟨⟨Z406,Z5163,Z406,Z406⟩,⟨Z1476,(R (R Z6819 u24 24) u88 88),Z1476,Z1476⟩,Z2589,Z3443⟩,⟨⟨(R u74 Z703 74),Z5429,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1596 91),Z7057,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2786,Z3729⟩,⟨⟨Z932,(R (R Z5763 u36 36) u100 100),Z932,Z932⟩,⟨(R u121 Z2096 121),Z7357,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2976 121),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5019 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1330 u10 10),(R (R Z6476 u24 24) u88 88),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2412 112),(R (R Z7681 u24 24) u88 88),(R u112 Z2412 112),(R u112 Z2412 112)⟩,Z3260⟩,⟨⟨(R u74 Z508 74),Z5220,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1509,Z6879,Z1509,Z1509⟩,Z2642,Z3519⟩,⟨⟨Z739,(R (R Z5467 u36 36) u100 100),Z739,Z739⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7085,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2843,Z3799⟩,⟨⟨(R u91 Z982 91),Z5809,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u74 Z2161 74),(R Z7401 u80 80),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u44 Z3069 44),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4538 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1044 21),(R (R Z6055 u24 24) u88 88),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R Z7476 u80 80),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,Z3158⟩,⟨⟨(R u72 Z184 72),Z5091,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1390 91),Z6682,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2532 121),Z7835,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3303⟩,⟨⟨(R u74 Z593 74),Z5318,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1540,(R (R Z6973 u24 24) u88 88),Z1540,Z1540⟩,Z2688,Z3613⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z5508,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R Z1788 u36 36),Z7133,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2930 121),Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z6146,Z1115,Z1115⟩,⟨(R u101 Z2322 101),(R (R Z7634 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3193⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5116,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1423 91),Z6769,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2577,Z3373⟩,⟨⟨Z671,(R (R Z5379 u36 36) u100 100),Z671,Z671⟩,⟨(R u27 Z1560 27),Z7006,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2740 101),Z3649⟩,⟨⟨Z914,(R Z5703 u120 120),Z914,Z914⟩,⟨(R u101 Z1903 101),(R (R Z7337 u24 24) u88 88),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2947 57),Z3886⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4956 u36 36) u100 100),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z6452 u24 24) u88 88),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u112 Z2371 112),(R (R Z7656 u24 24) u88 88),(R u112 Z2371 112),(R u112 Z2371 112)⟩,Z3210⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5188 u120 120),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1495 u85 85),(R (R Z6825 u24 24) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2593,Z3465⟩,⟨⟨(R u74 Z714 74),Z5443,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1606,Z7064,Z1606,Z1606⟩,(R (R Z2802 u102 102) u120 120),Z3746⟩,⟨⟨Z936,(R (R Z5774 u36 36) u100 100),Z936,Z936⟩,⟨Z2112,Z7365,Z2112,Z2112⟩,(R u121 Z2980 121),Z4190⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5059,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u74 Z1350 74),(R (R Z6484 u24 24) u88 88),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2420,(R (R Z7685 u24 24) u88 88),Z2420,Z2420⟩,Z3265⟩,⟨⟨Z512,(R (R Z5258 u36 36) u100 100),Z512,Z512⟩,⟨Z1513,(R (R Z6920 u24 24) u88 88),Z1513,Z1513⟩,Z2647,Z3539⟩,⟨⟨Z763,Z5475,Z763,Z763⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7107 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2853 u103 103) u120 120),Z3814⟩,⟨⟨Z1003,Z5837,Z1003,Z1003⟩,⟨Z2170,(R (R (R Z7423 u24 24) u80 80) u88 88),Z2170,Z2170⟩,(R Z3101 u108 108),(R (R Z4330 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4556 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6094,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z2284 37),(R (R Z7502 u24 24) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3174⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5100,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1395 27),Z6715,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2551,Z7849,Z2551,Z2551⟩,Z3317⟩,⟨⟨Z621,Z5325,Z621,Z621⟩,⟨Z1544,(R (R Z6979 u24 24) u88 88),Z1544,Z1544⟩,(R (R Z2699 u100 100) u120 120),Z3619⟩,⟨⟨(R u65 Z866 65),(R Z5577 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7159,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u121 Z2934 121),Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4718 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,Z6164,Z1141,Z1141⟩,⟨Z2348,(R (R Z7640 u24 24) u88 88),Z2348,Z2348⟩,Z3198⟩,⟨⟨(R u72 Z331 72),(R (R Z5138 u36 36) u100 100),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1427 91),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2581,Z3380⟩,⟨⟨Z679,(R Z5404 u120 120),Z679,Z679⟩,⟨(R u27 Z1572 27),Z7025,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2764,Z3665⟩,⟨⟨Z922,(R Z5747 u120 120),Z922,Z922⟩,⟨(R u37 Z1971 37),(R (R Z7341 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2951 57),(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4964,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6456 u24 24) u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2401,(R (R Z7673 u24 24) u88 88),Z2401,Z2401⟩,Z3233⟩,⟨⟨(R u74 Z489 74),Z5192,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1501,Z6846,Z1501,Z1501⟩,Z2621,Z3472⟩,⟨⟨(R Z721 u80 80),Z5451,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1628 u24 24),(R Z7072 u80 80),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2806,Z3752⟩,⟨⟨(R u91 Z964 91),(R (R Z5780 u36 36) u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 Z2128 44),Z7384,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4206⟩⟩,⟨⟨⟨Z139,Z5071,Z139,Z139⟩,⟨(R u27 Z1377 27),(R (R Z6490 u24 24) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u112 Z2464 112),Z7718,(R u112 Z2464 112),(R u112 Z2464 112)⟩,Z3271⟩,⟨⟨(R u91 Z541 91),(R (R (R Z5273 u36 36) u100 100) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1517,Z6927,Z1517,Z1517⟩,Z2652,Z3570⟩,⟨⟨Z768,Z5480,Z768,Z768⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7113 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2860,Z3823⟩,⟨⟨(R Z1014 u24 24),(R Z5871 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2214,(R (R (R Z7429 u24 24) u80 80) u88 88),Z2214,Z2214⟩,(R u57 Z3112 57),(R (R Z4382 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4572 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1101 21),(R Z6111 u80 80),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2304 101),(R (R Z7508 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3181⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5106,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1399 27),Z6726,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2559,Z3341⟩,⟨⟨(R Z642 u5 5),(R (R Z5342 u36 36) u100 100),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1548,Z6988,Z1548,Z1548⟩,(R u37 Z2712 37),Z3635⟩,⟨⟨Z896,Z5587,Z896,Z896⟩,⟨(R u37 Z1882 37),(R Z7297 u80 80),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2938 121),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4732,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R (R Z6301 u24 24) u80 80) u88 88),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2354 u38 38),(R (R Z7646 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3202⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z5154 u36 36) u100 100),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1447,(R Z6789 u80 80),Z1447,Z1447⟩,Z2585,Z3386⟩,⟨⟨Z686,(R Z5414 u120 120),Z686,Z686⟩,⟨(R u91 Z1586 91),Z7032,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2776 u38 38),Z3697⟩,⟨⟨Z927,Z5751,Z927,Z927⟩,⟨(R u57 Z2067 57),Z7349,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2956 57),Z4122⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5002 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6470 u24 24) u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2406 u48 48),(R (R Z7677 u24 24) u88 88),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3251⟩,⟨⟨(R u74 Z500 74),(R (R Z5198 u36 36) u100 100),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1505,Z6869,Z1505,Z1505⟩,Z2630,Z3496⟩,⟨⟨Z731,(R Z5460 u120 120),Z731,Z731⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7078 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2816,Z3757⟩,⟨⟨(R u91 Z973 91),(R (R Z5786 u36 36) u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2148,Z7391,Z2148,Z2148⟩,(R u121 (R u91 Z3038 91) 121),Z4218⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5078 u36 36) u100 100),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1381 91),Z6562,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2488,Z7739,Z2488,Z2488⟩,Z3279⟩,⟨⟨(R u91 Z550 91),Z5283,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1529,(R Z6935 u80 80),Z1529,Z1529⟩,Z2660,Z3578⟩,⟨⟨(R Z773 u80 80),Z5486,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1758,(R (R Z7117 u24 24) u88 88),Z1758,Z1758⟩,(R Z2880 u40 40),Z3829⟩,⟨⟨Z1030,(R (R Z5984 u24 24) u88 88),Z1030,Z1030⟩,⟨(R Z2221 u108 108),(R (R (R Z7433 u24 24) u80 80) u88 88),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3137 121),Z4418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26349 ok26349)
