import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s40384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 1062963868517138458) (lf 57349)) (node (lf 1008911880453079196) (lf 92369446043676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 581641) (lf 1080987068756918336) (lf 581641) (lf 581641)) (node (lf 136904835899561) (lf 7674737322161552801800) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 756688309476966532) (lf 13087473688) (lf 7674737337554715590692) (lf 756688309476966532)) (node (lf 1044928033423917192) (lf 116560715481146) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134154714497172) (lf 135799081615372) (lf 134154714497172) (lf 134154714497172)) (node (lf 1080995317913796782) (lf 7305757406889440149516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957683957892) (lf 1116999920575774750) (lf 130855172161606) (lf 7822230220957683957892)) (node (lf 1515671) (lf 7895918118056491204636) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 974890) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 8191093037137563779086) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638229) (lf 1008913531800387648) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557073053) (lf 1117024660258488360) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709957996704) (lf 1071986465699643500) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178761) (lf 990873288056324116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3342673) (lf 936836688792338464) (lf 1138823)) (node (lf 125905424130211) (lf 116558836432926) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925325) (lf 8486529211176512684116) (lf 1925325) (lf 1925325)) (node (lf 16040960235) (lf 5903597691702104670220) (lf 16040960235) (lf 16040960235))) (node (node (lf 918820095354028164) (lf 12886040640) (lf 13959299114) (lf 918820095354028164)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 9530433550) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 8707754992490189996044) (lf 2023669) (lf 2023669))) (node (node (lf 18143619768329) (lf 107214062059566) (lf 8117504250012521594950) (lf 18143619768329)) (node (lf 8120639541) (lf 7084387479601361141788) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186958) (lf 1071960077420576828) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389501021) (lf 8707709957593427836942) (lf 8389501021) (lf 8389501021))) (node (node (lf 18144022454287) (lf 1144030866671910996) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 131954281644096) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132963) (lf 6051198663690790535176) (lf 130307766132963) (lf 130307766132963)) (node (lf 3195157) (lf 8117504222524730900500) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 127554087092256) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 138549740404776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6376005711) (lf 1144052859924365436) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091621) (lf 8781316788803793485836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 878294296514854936) (lf 1062970465587003434) (lf 1204243)) (node (lf 167130062766120) (lf 16644964472) (lf 167130062766120) (lf 167130062766120)) (node (lf 8120967193) (lf 12012830746) (lf 8120967193) (lf 8120967193)) (node (lf 8121131109) (lf 6051198666989325418510) (lf 8121131109) (lf 8121131109))) (node (node (lf 828750302635278472) (lf 878304193596047406) (lf 8781713149551467921500) (lf 828750302635278472)) (node (lf 1531963) (lf 1135039057962696732) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479582) (lf 15570722920) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1139544861982818492) (lf 8191345238716696985614) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 999903581619609750) (lf 131956697751652) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 532541) (lf 139654084264062) (lf 532541) (lf 532541)) (node (lf 108203214755541699262988326) (lf 6936696422425988169736) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326241) (lf 1062937480237678618) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 8707863089876363362336) (lf 11208302727)) (node (lf 2751782921) (lf 105564793733166) (lf 2751782921) (lf 2751782921)) (node (lf 16107962577) (lf 1112503466297262088) (lf 16107962577) (lf 16107962577)) (node (lf 69826438291535) (lf 8117288045344570212364) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 86321931657363) (lf 878297595318222876) (lf 8560181066288524214332) (lf 86321931657363)) (node (lf 103916265447589) (lf 1008900884732313624) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057693) (lf 16577200160) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 1071934784021938190) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237069845) (lf 1008913530995081268) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860061) (lf 1026915284315570216) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 1112516665268830288) (lf 6510321697) (lf 6510321697)) (node (lf 8523817025) (lf 6936696429023057936404) (lf 8523817025) (lf 8523817025))) (node (node (lf 10625756967207516225564) (lf 1144052856904466556) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1859779) (lf 1135039059170656302) (lf 1859779) (lf 1859779)) (node (lf 57731273498665) (lf 936823494652805128) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326257) (lf 1044938474622779418) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 1062970465587003418) (lf 155655)) (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 7047094281) (lf 1117024661869101120) (lf 7047094281) (lf 7047094281)) (node (lf 1080992019110461608) (lf 8191291192222633558024) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 122891) (lf 13087522846) (lf 8117504231320823922724) (lf 122891)) (node (lf 10994736874783047434250) (lf 138550948364346) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376054855) (lf 891811141905858572) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107241) (lf 8781496932788888633356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838725143) (lf 878300894658461736) (lf 129756331606096) (lf 5838725143)) (node (lf 1466519) (lf 1080956280014962716) (lf 1466519) (lf 1466519)) (node (lf 8265136760400524181660) (lf 120958292295722) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114833147) (lf 891790796242894862) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719763613) (lf 131954483134528) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905971885) (lf 864786797510000686) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 76974940848136) (lf 15369789603) (lf 15369789603)) (node (lf 3195149) (lf 8191201126827155750932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3244381) (lf 1062937480237760544) (lf 1204363)) (node (lf 95119098552453) (lf 136350046027806) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925339) (lf 1080987070233313366) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 78074720927756) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 15033524320) (lf 15838576682) (lf 1171471)) (node (lf 61026049810447) (lf 138552827412566) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510272537) (lf 1112503466699915278) (lf 6510272537) (lf 6510272537)) (node (lf 2007219) (lf 8560226075896518934540) (lf 2007219) (lf 2007219))) (node (node (lf 2214797321) (lf 107215270019136) (lf 8781641079862801956934) (lf 2214797321)) (node (lf 8120639529) (lf 8265006121918684200988) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195735) (lf 16577511494) (lf 123710025195735) (lf 123710025195735)) (node (lf 68726792364093) (lf 120955809267726) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915343) (lf 1135024766928781398) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 963886880033259604) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132901) (lf 8191020976244990836744) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162395) (lf 8191345242015231868948) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3408231) (lf 8117459193125526880288) (lf 11074084997)) (node (lf 6912598055) (lf 12886310976) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 738665109102297096) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091565) (lf 891789696731136012) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 1008889888743620632) (lf 1071978764487606314) (lf 10134659219)) (node (lf 434227) (lf 139654620758136) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 114361222430746) (lf 6376104027) (lf 6376104027)) (node (lf 8389566517) (lf 7674512145478718750734) (lf 8389566517) (lf 8389566517))) (node (node (lf 85231410240267290920763402) (lf 954870335063883822) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138001528627387) (lf 954857689606422558) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510338141) (lf 16577822828) (lf 6510338141) (lf 6510338141)) (node (lf 140204578824415) (lf 8560289127390813863950) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1318945) (lf 131956831969382) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 7084387489496965791790) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777063) (lf 8191075019440519381000) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457321) (lf 936838887815544858) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3539315) (lf 891802890870800420) (lf 13355835527)) (node (lf 57727112224777) (lf 126455514972206) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134419) (lf 1044909887320383496) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538449985582) (lf 90169349013516) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117108525670547) (lf 1026927927893983260) (lf 8560280145480326545468) (lf 117108525670547)) (node (lf 103915996881045) (lf 8265006119719660945432) (lf 103915996881045) (lf 103915996881045)) (node (lf 12839492374438441861148) (lf 98417296883748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974951) (lf 87970459942926) (lf 974951) (lf 974951))) (node (node (lf 18143888187405) (lf 1116999922052169780) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 8265006128515753967656) (lf 68723570810909) (lf 68723570810909)) (node (lf 794705) (lf 1071971067906097203) (lf 794705) (lf 794705)) (node (lf 8389402689) (lf 8117288049742616723476) (lf 8389402689) (lf 8389402689))) (node (node (lf 106113677910173) (lf 11543969816) (lf 106113677910173) (lf 106113677910173)) (node (lf 6912925767) (lf 1080969475765305396) (lf 6912925767) (lf 6912925767)) (node (lf 8121032805) (lf 103363220307976) (lf 8121032805) (lf 8121032805)) (node (lf 3473717) (lf 14764703770) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 1071978764487606298) (lf 548883)) (node (lf 1017911383462019235) (lf 125354795368476) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876623) (lf 9150548947436481200212) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 8560280116893024223240) (lf 1925227) (lf 1925227))) (node (node (lf 1171595) (lf 1597612) (lf 8707854084876131860516) (lf 1171595)) (node (lf 130304812884133) (lf 136352327729216) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976533143) (lf 1044933529236733964) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507124990184) (lf 122055186694156) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429659287) (lf 963877533915988008) (lf 129757136912476) (lf 14429659287)) (node (lf 1368215) (lf 1008900885000749084) (lf 1368215) (lf 1368215)) (node (lf 9298167940976408625308) (lf 12616958003) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816747) (lf 1044913185855193102) (lf 17114816747) (lf 17114816747))) (node (node (lf 121508719730829) (lf 1135014321366990912) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697964) (lf 864790096044884020) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 8707493781512778776584) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326221) (lf 122055723565076) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3162463) (lf 8117414157129253093408) (lf 1597587)) (node (lf 99517413499013) (lf 95668786282536) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832771277) (lf 1117024664016584800) (lf 14832771277) (lf 14832771277)) (node (lf 200119438647402) (lf 8707502790911056789516) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 9961593105863866925062) (lf 1966219) (lf 999907975236206634) (lf 9961593105863866925062)) (node (lf 104465350049934) (lf 138553498501216) (lf 104465350049934) (lf 104465350049934)) (node (lf 794709) (lf 1071955127135223822) (lf 794709) (lf 794709)) (node (lf 2023603) (lf 8560280119092047478796) (lf 2023603) (lf 2023603))) (node (node (lf 88520954912905) (lf 126456924831846) (lf 8781641085360360095824) (lf 88520954912905)) (node (lf 16711622837) (lf 1080980469271134236) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 16577593424) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 130851414065166) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606352326807) (lf 131956428505155) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819226783) (lf 1144030865128407124) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 738665108095582216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293467) (lf 8781650059574266019860) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1105927) (lf 3244397) (lf 8117504229121800667168) (lf 1105927)) (node (lf 15503532199) (lf 15302230116) (lf 15503532199) (lf 15503532199)) (node (lf 7449731087) (lf 846775145363636232) (lf 7449731087) (lf 7449731087)) (node (lf 139104127393965) (lf 1044912086343434252) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29138736029715) (lf 1116999920173121560) (lf 120958896275516) (lf 29138736029715)) (node (lf 1532083) (lf 8264843990133075312664) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 129754385448986) (lf 14832853203) (lf 14832853203)) (node (lf 16712114405) (lf 738668406630465550) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897410068490) (lf 131954482987054) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 137451571470514) (lf 1080969474288910366) (lf 137451571470514) (lf 137451571470514)) (node (lf 6510338129) (lf 990900781685899334) (lf 6510338129) (lf 6510338129)) (node (lf 1148555360443678910) (lf 8781713106670514438158) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 35736342749209) (lf 136355549569144) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624272032) (lf 8412670156396781273134) (lf 106115624272032) (lf 106115624272032)) (node (lf 9076870068535266394310) (lf 6936714436824497684488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260715) (lf 114354578341914) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7305757420083579682852) (lf 1122313)) (node (lf 128104447402149) (lf 139649654702126) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241820755) (lf 1062947927477813256) (lf 6241820755) (lf 6241820755)) (node (lf 132507192090799) (lf 8191093036038052151308) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 1135014318951071772) (lf 8707908141265799938108) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 1080980469002698776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218715) (lf 16577232932) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 8191075022739054264334) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521677) (lf 954870335869190202) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187765) (lf 1080987067146305576) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212113) (lf 1112518865097424988) (lf 123710025212113) (lf 123710025212113)) (node (lf 1729450434685042752) (lf 8781370836397368541204) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (node (lf 126458200121538) (lf 1080969476167958586) (lf 126458200121538) (lf 126458200121538)) (node (lf 132506789404901) (lf 8560136001704948105224) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408183) (lf 15972810778) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 8117306070738196004896) (lf 1138821)) (node (lf 10773348921001831055364) (lf 139648446742556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 876635) (lf 8486511196778003169364) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 8707908112678497615880) (lf 7449960547) (lf 7449960547))) (node (node (lf 147336437276682) (lf 12080734260) (lf 891816085010481194) (lf 147336437276682)) (node (lf 129754989961380) (lf 123159530176596) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553853078) (lf 806234502782550030) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132506990739664) (lf 7674737324360576057356) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14429708439) (lf 131954482937896) (lf 130856782774366) (lf 14429708439)) (node (lf 1515577) (lf 1080959578549895196) (lf 1515577) (lf 1515577)) (node (lf 69825498701855) (lf 891816092325429308) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 7674692289463813898254) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282853224588) (lf 1026937276360065108) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9298023808193998979228) (lf 131953878990906) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 107598678076773038304280612) (lf 78074452492296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 7674737328758622568468) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3318163) (lf 108862389141536) (lf 872488965)) (node (lf 8412526040113757855906) (lf 125355600674856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832738445) (lf 9150621013826612281444) (lf 14832738445) (lf 14832738445)) (node (lf 132507057873069) (lf 6936642381429482881036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86871016292486) (lf 16912572540) (lf 990906273405468714) (lf 86871016292486)) (node (lf 1071961176664227982) (lf 138553766936676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 696345) (lf 16577101844) (lf 696345) (lf 696345)) (node (lf 1859795) (lf 8781650055176219508748) (lf 1859795) (lf 1859795))) (node (node (lf 6789122479188201341064) (lf 138551552737404) (lf 8560289170271767347292) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 9371954881531346681884) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612319) (lf 16577691740) (lf 140202699612319) (lf 140202699612319)) (node (lf 1139548161054703836) (lf 8117504219226196017166) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 122606218043535) (lf 1135030260728823904) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592317) (lf 1135030262943416416) (lf 4362592317) (lf 4362592317)) (node (lf 1099008067021611172) (lf 936823494652674056) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178785) (lf 936836688792256538) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 8191345248612301635616) (lf 2617368583)) (node (lf 15503581351) (lf 16912842876) (lf 15503581351) (lf 15503581351)) (node (lf 131956429430988) (lf 16577003528) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368015970476) (lf 6936696424625011425292) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801187861) (lf 756690508633669660) (lf 130854501072956) (lf 46732801187861)) (node (lf 33538661720085) (lf 7822176175558769311768) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126021967399051474) (lf 98417028448288) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16980549845) (lf 891790796242763790) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537319477275) (lf 1144021519413788718) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 1080981568916996126) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 990906279244038224) (lf 53332689952801) (lf 53332689952801)) (node (lf 8523849849) (lf 891794094777647124) (lf 8523849849) (lf 8523849849))) (node (node (lf 53330676293657) (lf 1135043458626453624) (lf 53330676293657) (lf 53330676293657)) (node (lf 680003) (lf 8486529190285791756334) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 8191093033839028895752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178801) (lf 12616957978) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92919001325701) (lf 3211649) (lf 122056797306916) (lf 92919001325701)) (node (lf 128104447385737) (lf 123157382692916) (lf 128104447385737) (lf 128104447385737)) (node (lf 134705007206549) (lf 135799081484300) (lf 134705007206549) (lf 134705007206549)) (node (lf 131407411994799) (lf 999876089398771724) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6641530511650192507012) (lf 864777999202385950) (lf 120959567364166) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 9150548914451132366872) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 1062947929356861476) (lf 139103322218709) (lf 139103322218709)) (node (lf 1121531563521933496) (lf 738668407033200654) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569877) (lf 1144021520219095098) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021045) (lf 9298185926231953539112) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709958095056) (lf 1044957171353976926) (lf 123709958095056) (lf 123709958095056)) (node (lf 3318163) (lf 8117306064141126238228) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454617) (lf 136349643374616) (lf 123708011454617) (lf 123708011454617)) (node (lf 663623) (lf 9150539929242110165056) (lf 663623) (lf 663623)) (node (lf 132506789404841) (lf 122054918258696) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 1062958370958917658) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 1071971067906097178) (lf 155653)) (node (lf 1008911880453079192) (lf 11544002588) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7047012361) (lf 9150593972437638709312) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803241) (lf 8191246156226359771144) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92369178402950) (lf 10470121500) (lf 8117459195324550135844) (lf 92369178402950)) (node (lf 1044936279962468488) (lf 123157785346106) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1098999269653364884) (lf 846775145632071692) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144046262788374702) (lf 8117414146134136815628) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957885309060) (lf 1144021518340046878) (lf 120960238452816) (lf 7822230220957885309060)) (node (lf 2023609) (lf 1080950782456741916) (lf 2023609) (lf 2023609)) (node (lf 139103053717709) (lf 2023466) (lf 139103053717709) (lf 139103053717709)) (node (lf 8389615675) (lf 8707601871202370748430) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 1026927930309902400) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472877) (lf 9372062974519473537064) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709823778976) (lf 1071986461673111660) (lf 123709823778976) (lf 123709823778976)) (node (lf 3211529) (lf 103364025614356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3227993) (lf 990879885126090784) (lf 1204359)) (node (lf 99517413499043) (lf 117658348077086) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679499) (lf 9150611997831264501844) (lf 1679499) (lf 1679499)) (node (lf 15906726115) (lf 6051171644292049518604) (lf 15906726115) (lf 15906726115))) (node (node (lf 918828891447050372) (lf 13087801408) (lf 14764703786) (lf 918828891447050372)) (node (lf 3154468879) (lf 123159664394326) (lf 3154468879) (lf 3154468879)) (node (lf 5839167513) (lf 16577052686) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 8781541968785162420236) (lf 2056437) (lf 2056437))) (node (node (lf 18143619751945) (lf 107214464712756) (lf 8707800060372300988486) (lf 18143619751945)) (node (lf 4362543145) (lf 9297996768450533867548) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 13288128563) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389500989) (lf 8781496933888400261134) (lf 8389500989) (lf 8389500989))) (node (node (lf 34636831121435) (lf 1008923977362178134) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953575611) (lf 1116998272247857216) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425509) (lf 666607514460258312) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227925) (lf 8191291198819703324692) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 129753110380576) (lf 2483200005)) (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 806221308240166920) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823949) (lf 720652908340920332) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1812111379) (lf 783709907374686232) (lf 1071977664975962154) (lf 1812111379)) (node (lf 20401471528) (lf 16913399932) (lf 20401471528) (lf 20401471528)) (node (lf 991257) (lf 1466394) (lf 991257) (lf 991257)) (node (lf 8121131061) (lf 6936642382528994508814) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635262088) (lf 878307492130979886) (lf 8707908159957497610334) (lf 828750302635262088)) (node (lf 33539064422427) (lf 9372062967922403770396) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144037465621446814) (lf 15570231400) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2089087) (lf 8560280120191559106574) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619609742) (lf 1117018065000661092) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4362575905) (lf 1135043457082949752) (lf 4362575905) (lf 4362575905)) (node (lf 131407277777123) (lf 87970057289736) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195173) (lf 1071944679626637338) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 8781650066171335786528) (lf 13355786375)) (node (lf 3825541157) (lf 116559910174766) (lf 3825541157) (lf 3825541157)) (node (lf 14430150867) (lf 990890333439754248) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 8191075021639542636556) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190675) (lf 878307490923020316) (lf 8707755018878469062716) (lf 99516071190675)) (node (lf 103916265447573) (lf 1116987275789402136) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718556701) (lf 936847139521822752) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298276040562678857908) (lf 6051252710184853962766) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537051025421) (lf 1026927929504596020) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977629) (lf 8412499016312405999656) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 1062963868517138483) (lf 6510321745) (lf 6510321745)) (node (lf 8523620417) (lf 87970862596116) (lf 8523620417) (lf 8523620417))) (node (node (lf 10625756967207516225560) (lf 85772107743256) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630279) (lf 1144046258425413678) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 999873890375516168) (lf 8121032807) (lf 8121032807)) (node (lf 3375413) (lf 1071960072789655578) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286727) (lf 3260743) (lf 1071977664975962138) (lf 286727)) (node (lf 2886000675) (lf 116558702215196) (lf 2886000675) (lf 2886000675)) (node (lf 860169) (lf 1135039060378615872) (lf 860169) (lf 860169)) (node (lf 1117020816129425576) (lf 8707800026287440527368) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 221195) (lf 11275427880) (lf 8191291207615796346916) (lf 221195)) (node (lf 10994736881380318601226) (lf 116561118134336) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 47834326425623) (lf 936847138179645452) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107217) (lf 108861046964236) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893331) (lf 878304193193394216) (lf 130855843250256) (lf 10268893331)) (node (lf 1564839) (lf 810742501396086812) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344028) (lf 127555362160682) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599019) (lf 936826793187688462) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386137229) (lf 1116998270033264704) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905971869) (lf 1035923583350390830) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 7305541231908302716936) (lf 15772475619) (lf 15772475619)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3277149) (lf 1071944679626719264) (lf 1335435)) (node (lf 125905692598437) (lf 138549069316126) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 9150593984532266614870) (lf 1794187) (lf 1794187)) (node (lf 1126030764565946594) (lf 7305550241306580729868) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 43433863667727) (lf 15301959780) (lf 15972810794) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 139652339056726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 991319) (lf 990890333842407438) (lf 991319) (lf 991319)) (node (lf 2056439) (lf 8707800028486463782924) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929301) (lf 123156846174304) (lf 8707863110767084290118) (lf 88520954929301)) (node (lf 12953526453) (lf 8486367050803601473564) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 13959299123) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180253) (lf 122055320911886) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86441664369572614550798358) (lf 1026943873429831776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 1008922876307046484) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 8559955857719852957704) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195163) (lf 8560280123490093989908) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 8191246169420499304480) (lf 10000375941)) (node (lf 11342766243) (lf 14228488276) (lf 11342766243) (lf 11342766243)) (node (lf 5302181903) (lf 806234502379896840) (lf 5302181903) (lf 5302181903)) (node (lf 132507057627309) (lf 936825693675929612) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 1071986461069115434) (lf 14161191059)) (node (lf 483379) (lf 139654889193596) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 114357195898906) (lf 6241869851) (lf 6241869851)) (node (lf 7852564533) (lf 8117234003248553295886) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590831888008332066826) (lf 1008901983371526190) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466222637234) (lf 1008900885134966814) (lf 104466222637234) (lf 104466222637234)) (node (lf 53332690051153) (lf 15973376110) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824383) (lf 8707863079980758712334) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 18144022470681) (lf 1117019164512288870) (lf 18144022470681) (lf 18144022470681)) (node (lf 869299194305118368) (lf 8265006131814288850990) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608413863) (lf 8560009900915381501960) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162411) (lf 990882084149297178) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 936838887815594020) (lf 13355901063)) (node (lf 7046766601) (lf 16107552814) (lf 7046766601) (lf 7046766601)) (node (lf 14698569875) (lf 1044933528968298504) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538181550126) (lf 7305649320498383061004) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 86321931657349) (lf 131954482839580) (lf 8781641074365243818044) (lf 86321931657349)) (node (lf 134702859460773) (lf 1080969473886257176) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492372788973043740) (lf 11006271524) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2040055) (lf 7305631307199385174030) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477269) (lf 1135014320561684532) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658630518499585720348) (lf 9371810772940340330536) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6510223393) (lf 1071971068510322768) (lf 6510223393) (lf 6510223393)) (node (lf 8120967233) (lf 8191075026037589147668) (lf 8120967233) (lf 8120967233))) (node (node (lf 123705863954589) (lf 95667712540696) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687948871) (lf 8265096207105371308084) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 7305757404690416893960) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506485) (lf 14898937882) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 1071986461069115418) (lf 548899)) (node (lf 1351717) (lf 16107405340) (lf 1351717) (lf 1351717)) (node (lf 647179) (lf 9298122900026426048596) (lf 647179) (lf 647179)) (node (lf 7449976939) (lf 8707854069482969071624) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 11678081070) (lf 8781641061171104284708) (lf 1155085)) (node (lf 130303739076749) (lf 138551351017536) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951430) (lf 1062947927746248716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1085498367919587536) (lf 127552744914956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546515) (lf 1008913530189774888) (lf 130856648556636) (lf 10671546515)) (node (lf 2023591) (lf 131952939335708) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 12617932860) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 1071934784022069262) (lf 17114816731) (lf 17114816731))) (node (node (lf 846764701413179532) (lf 1144019867797536832) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9298023808194401697948) (lf 1135006073687605300) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 6051171642093026263048) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 127553281785876) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3211615) (lf 8191201133424225517600) (lf 1597603)) (node (lf 125906229502117) (lf 102265856147496) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906513101) (lf 1135039062526099552) (lf 15906513101) (lf 15906513101)) (node (lf 200119438647396) (lf 8781289767206029213708) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 9961593105864873598986) (lf 1966275) (lf 1044943972181000234) (lf 9961593105864873598986)) (node (lf 130854635823270) (lf 139653010145376) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967253) (lf 806234503185203220) (lf 8120967253) (lf 8120967253)) (node (lf 2056419) (lf 8707854071681992327180) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349909) (lf 16107724972) (lf 8707863116264642429008) (lf 101715631349909)) (node (lf 12953526441) (lf 9150539909450900865052) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 14764703795) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527037) (lf 8117459183229922230286) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014166282383) (lf 131956429316192) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325167) (lf 131955758039126) (lf 17114325167) (lf 17114325167)) (node (lf 1062977070778040484) (lf 74769609474056) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326235) (lf 846764694902669338) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1006706695) (lf 3260781) (lf 8191291205416773091360) (lf 1006706695)) (node (lf 11745419427) (lf 15436447846) (lf 11745419427) (lf 11745419427)) (node (lf 1712209) (lf 9127223304) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 1071933684510310412) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 29139004497941) (lf 1135014318682636312) (lf 122058407919676) (lf 29139004497941)) (node (lf 1466531) (lf 6420178589958019465240) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 130853897093146) (lf 16846135515) (lf 16846135515)) (node (lf 16712114389) (lf 78068144357390) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 1116988374428614702) (lf 1286173) (lf 1286173)) (node (lf 137451705688242) (lf 7896161313535881281566) (lf 137451705688242) (lf 137451705688242)) (node (lf 794719) (lf 1044943977214443590) (lf 794719) (lf 794719)) (node (lf 1148555360443547838) (lf 720657306387431444) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 53328528793625) (lf 138554572824700) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115490054304) (lf 9150539919346505515054) (lf 106115490054304) (lf 106115490054304)) (node (lf 9076870068535266394278) (lf 90169080578056) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309867) (lf 120952453414938) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2751668233) (lf 3416479) (lf 108862657576996) (lf 2751668233)) (node (lf 128104447402121) (lf 102266661453876) (lf 128104447402121) (lf 128104447402121)) (node (lf 7852499029) (lf 1071955126732570632) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735783) (lf 8707601870102859120652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235077) (lf 1144021518205829148) (lf 8781695117560772362300) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 9150539907251877609496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709890977949) (lf 891811143516471332) (lf 123709890977949) (lf 123709890977949)) (node (lf 991337) (lf 8560009904213916385294) (lf 991337) (lf 991337))) (node (node (lf 51131384602653) (lf 1008913531397734458) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187757) (lf 8486529186987256873000) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212065) (lf 1071977664975962163) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195139) (lf 90169885884436) (lf 3195139) (lf 3195139))) (node (node (lf 106113677893785) (lf 117657945423896) (lf 106113677893785) (lf 106113677893785)) (node (lf 117661100425350) (lf 9298167921729048674362) (lf 117661100425350) (lf 117661100425350)) (node (lf 136904835916005) (lf 108860778528776) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424567) (lf 936857579513495578) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 8707601881097975398432) (lf 1204357)) (node (lf 10773348927598900822020) (lf 11544018974) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328519692063621130) (lf 9150593983432754987092) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449960491) (lf 8781713103371979554824) (lf 7449960491) (lf 7449960491))) (node (node (lf 1206980094170578948) (lf 13087703092) (lf 1044938474622779434) (lf 1206980094170578948)) (node (lf 129753983254668) (lf 16107864148) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076798001593970114710) (lf 98415820488718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974965) (lf 8117459182130410602508) (lf 974965) (lf 974965))) (node (node (lf 14429642887) (lf 1116999921246863400) (lf 129757942218856) (lf 14429642887)) (node (lf 4362543157) (lf 7084360458003596869660) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451359) (lf 990895284127760444) (lf 69825364451359) (lf 69825364451359)) (node (lf 9372081034554964132026) (lf 8117414147233648443406) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282651824268) (lf 131955624009812) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564735) (lf 1135009372222488634) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206628) (lf 7674485120582419595272) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3293455) (lf 8117459186528457113620) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 114359947362336) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 126455112319016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906480269) (lf 1117024664285020260) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639781) (lf 81373255860236) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 95667109314694) (lf 16913031292) (lf 999913472794427434) (lf 95667109314694)) (node (lf 1071961176664227982) (lf 16108011622) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120868889) (lf 1044933529773604884) (lf 8120868889) (lf 8120868889)) (node (lf 1859763) (lf 8781713105571002810380) (lf 1859763) (lf 1859763))) (node (node (lf 720660063086346376) (lf 139649520590974) (lf 8707863122861712195676) (lf 720660063086346376)) (node (lf 16711622825) (lf 1080989265364287516) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 14899634270) (lf 140202699579551) (lf 140202699579551)) (node (lf 1139548161054703804) (lf 8191291195521168441358) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122608365592719) (lf 1135030264486920288) (lf 122608365592719) (lf 122608365592719)) (node (lf 532543) (lf 131956697563236) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 999873890375385096) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 990879885126008858) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764852231) (lf 3211631) (lf 8707854082677108604960) (lf 4764852231)) (node (lf 15503515783) (lf 17047060606) (lf 15503515783) (lf 15503515783)) (node (lf 15034097868) (lf 891811141637423112) (lf 15034097868) (lf 15034097868)) (node (lf 9298226494919463764140) (lf 87970325725196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83417800140907063963435012) (lf 94568470110236) (lf 7674737350748855124028) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 8412471985918548705304) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 10737836064) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 936826793187557390) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129505521691) (lf 878304193998700596) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 1117024659587399710) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338081) (lf 999913478498795600) (lf 6510338081) (lf 6510338081)) (node (lf 8523849825) (lf 936830091722440724) (lf 8523849825) (lf 8523849825))) (node (node (lf 10625612834976808796184) (lf 1144050654123114616) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 811075) (lf 9150611976940543574062) (lf 811075) (lf 811075)) (node (lf 1908841) (lf 8707601867903835865096) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 891816085010481178) (lf 3211569) (lf 3211569)))) (node (node (node (lf 756688309476966532) (lf 3277185) (lf 127554355527716) (lf 756688309476966532)) (node (lf 128105521160329) (lf 16107601972) (lf 128105521160329) (lf 128105521160329)) (node (lf 134155184283858) (lf 806232303625043980) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773485231) (lf 1062926485121482764) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822122132367603810436) (lf 954870333990141982) (lf 122059079008326) (lf 7822122132367603810436)) (node (lf 1515699) (lf 9150593950447406153752) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 1071955128611618852) (lf 123709890928797) (lf 123709890928797)) (node (lf 136905708437688) (lf 6936714440123032567822) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51131384569869) (lf 954870336271843392) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557138605) (lf 9371972902526925963304) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714698912) (lf 1071978769118249054) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326211) (lf 9932455956) (lf 3326211) (lf 3326211))) (node (node (lf 864779649745649816) (lf 138548666662936) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7047094343) (lf 8265105220901695832128) (lf 7047094343) (lf 7047094343)) (node (lf 136904835915945) (lf 127552476479496) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 1071965570347876378) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 999920069864292378) (lf 286725)) (node (lf 1008911880453062808) (lf 98966515908636) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 860241) (lf 9298167925027583557696) (lf 860241) (lf 860241)) (node (lf 1117024664621465828) (lf 8707754990291166740488) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 92369178402948) (lf 13087506460) (lf 8191246171619522560036) (lf 92369178402948)) (node (lf 1044936279962452104) (lf 16107651130) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134155184283796) (lf 12013633548) (lf 134155184283796) (lf 134155184283796)) (node (lf 1144046262788341934) (lf 8191201122429109239820) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1237015) (lf 107213927809064) (lf 122059750096976) (lf 1237015)) (node (lf 1564851) (lf 9150296715071022415900) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 108863664209962) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833403) (lf 846754799298101262) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914654638221) (lf 1035935129564659776) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472861) (lf 9372080988917983051816) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 1112519965682810988) (lf 6913040483) (lf 6913040483)) (node (lf 3227913) (lf 7305757411287486660628) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3178845) (lf 999887084515049504) (lf 1335431)) (node (lf 125906229436579) (lf 123155906297886) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794243) (lf 1117024663211278420) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 639588115719241740) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828892453707914) (lf 14228217940) (lf 14898937898) (lf 918828892453707914)) (node (lf 7449468971) (lf 16107880534) (lf 7449468971) (lf 7449468971)) (node (lf 794711) (lf 891811142040076302) (lf 794711) (lf 794711)) (node (lf 2007267) (lf 8117504218126684389388) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 102266125246522) (lf 8191345269503022563398) (lf 2214797333)) (node (lf 4362543129) (lf 7822284264148849655836) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 13289021510) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389369917) (lf 108861181181966) (lf 8389369917) (lf 8389369917))) (node (node (lf 52229017165851) (lf 1026938375871692886) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 1135012670757371968) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 81372987424776) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277077) (lf 8707800032884510294036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 130852622024736) (lf 9463472261)) (node (lf 3154452519) (lf 11678351406) (lf 3154452519) (lf 3154452519)) (node (lf 5436465167) (lf 806222407751811080) (lf 5436465167) (lf 5436465167)) (node (lf 132507057823917) (lf 846753699786342412) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1812127763) (lf 864774700667502616) (lf 1044957166320730154) (lf 1812127763)) (node (lf 20401618990) (lf 17047617662) (lf 20401618990) (lf 20401618990)) (node (lf 12691900407449786155032) (lf 2023450) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8389566565) (lf 81373390077966) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 954858787842981934) (lf 8781713150650979549278) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 1080956280149180446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144036915530088606) (lf 16577790056) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 8523735135) (lf 8707854072781503954958) (lf 8523735135) (lf 8523735135))) (node (node (lf 8191210140627843072142) (lf 1135032463510175844) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 532513) (lf 1144050656337707128) (lf 532513) (lf 532513)) (node (lf 128108608643271) (lf 7305631303900850290696) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227941) (lf 11006148634) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 8781713116566119088160) (lf 10134610055)) (node (lf 2751766537) (lf 117659421818926) (lf 2751766537) (lf 2751766537)) (node (lf 14698586323) (lf 999873890375589896) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538450182222) (lf 8560009903114404757516) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108257235091) (lf 963856091493089308) (lf 8191291220809935880252) (lf 117108257235091)) (node (lf 101716973625493) (lf 7084333434206809341976) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441861204) (lf 1044933530578911264) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 991351) (lf 720654008523685902) (lf 991351) (lf 991351))) (node (node (lf 51129237069837) (lf 1035935128759353396) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 8486285992607378423848) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 1062963873282097232) (lf 53332555735073) (lf 53332555735073)) (node (lf 8389599329) (lf 7305631310497920057364) (lf 8389599329) (lf 8389599329))) (node (node (lf 10625756967207516209176) (lf 86871619387416) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 5839118407) (lf 8264979113515059462196) (lf 5839118407) (lf 5839118407)) (node (lf 66527500754985) (lf 1044909887320309768) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391797) (lf 13288128538) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3375433) (lf 1044957166320730138) (lf 548871)) (node (lf 11208532131) (lf 117658213859356) (lf 11208532131) (lf 11208532131)) (node (lf 1477237857751449608) (lf 1144046259633373248) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1117024664621465768) (lf 8781587002582412951560) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 352267) (lf 13087604776) (lf 8781587017975575740452) (lf 352267)) (node (lf 10994736881380117200906) (lf 123158187999296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 122609976631495) (lf 936825696293617676) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074449) (lf 114358605185036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671562903) (lf 878307491728326696) (lf 122060555403356) (lf 10671562903)) (node (lf 1564823) (lf 837764099160358940) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811278492) (lf 129754385449002) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599003) (lf 990869989521440782) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 1116999922857476160) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905906333) (lf 1116988376643207214) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 7674476113383164837896) (lf 15504007331) (lf 15504007331)) (node (lf 3260685) (lf 114359142055956) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3293533) (lf 103364830920736) (lf 1597579)) (node (lf 125906229469349) (lf 139648580960286) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925259) (lf 1117024663345496150) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 7674485122781442850828) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 15302418532) (lf 936857579513495594) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 16107962464) (lf 131403384938639) (lf 131403384938639)) (node (lf 712729) (lf 1044933529370951694) (lf 712729) (lf 712729)) (node (lf 2023651) (lf 8781587004781436207116) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 123158389948512) (lf 8191345275000580702288) (lf 84122774184073)) (node (lf 12416622761) (lf 1080969474154692636) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 13960110160) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180221) (lf 127552879132686) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614550765582) (lf 1035951072684589152) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 1117009267364134996) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 8781316786604770230280) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244315) (lf 8707854076080038838292) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 8560181050895361425440) (lf 11074117765)) (node (lf 11745435815) (lf 14362706006) (lf 11745435815) (lf 11745435815)) (node (lf 7449862223) (lf 738665113665699848) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590605) (lf 990868890009681932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 945853788350218387) (lf 131954482806808) (lf 108864268189756) (lf 945853788350218387)) (node (lf 417811) (lf 7084252369413516525592) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 135804584968218) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 8559955861018387841038) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957989897477251082) (lf 1008913530592428078) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261234) (lf 131952939352094) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338141) (lf 16577839214) (lf 6510338141) (lf 6510338141)) (node (lf 140203773386943) (lf 8781650056275731136526) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342749213) (lf 1135033563021803622) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624304824) (lf 9298023799943902789678) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143526599) (lf 8707583853505326350344) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195179) (lf 344090) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 990882084149346340) (lf 13356032135)) (node (lf 89464347826474012186542088) (lf 136351119769646) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8043744303020015894674) (lf 1044909888327450632) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192090855) (lf 7674584201973245181964) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339658901) (lf 1116978478823964700) (lf 8707863105269526151228) (lf 99516339658901)) (node (lf 134702322458773) (lf 7896161310237346398232) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492374438441811996) (lf 12013830180) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089207) (lf 7674566188674247294990) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521685) (lf 1144021519816441908) (lf 51129505521685) (lf 51129505521685)) (node (lf 11658900736126696767516) (lf 8265096200508301541416) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 794657) (lf 1044956071842349148) (lf 794657) (lf 794657)) (node (lf 1729451534465105984) (lf 8560009907512451268628) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 106113677910169) (lf 102264782405656) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217821735768159698950) (lf 9298167918430513791028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258153) (lf 7674692286165279014920) (lf 7047258153) (lf 7047258153)) (node (lf 3522869) (lf 15570108442) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 90170691190816) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 136349911810076) (lf 55528894308389) (lf 55528894308389)) (node (lf 745539) (lf 9371909876321398472788) (lf 745539) (lf 745539)) (node (lf 8255283307) (lf 8781641045777941495816) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094170578948) (lf 11677491246) (lf 8781650068370359042084) (lf 1206980094170578948)) (node (lf 130304812884109) (lf 139650862661696) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553951382) (lf 1071955127001006092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507124990160) (lf 129751768203276) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429642899) (lf 1026927928699289640) (lf 127558247841886) (lf 14429642899)) (node (lf 2023575) (lf 1135001674567352348) (lf 2023575) (lf 2023575)) (node (lf 69825498701911) (lf 12617441340) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 103363622961166) (lf 17114816699) (lf 17114816699))) (node (node (lf 990879889489035404) (lf 1144021520621748288) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 9298023808194401632412) (lf 864793394579767354) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930430971941) (lf 639585916695986184) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211535) (lf 129752305074196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 8560136014899087638560) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 105564391079976) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027432077) (lf 1144046261780856928) (lf 14027432077) (lf 14027432077)) (node (lf 132507057873125) (lf 666609712409772044) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 81605370723245044522893318) (lf 16644137080) (lf 1062958370958917674) (lf 81605370723245044522893318)) (node (lf 130853629116558) (lf 126459138850916) (lf 130853629116558) (lf 130853629116558)) (node (lf 6510256153) (lf 1112492471986126868) (lf 6510256153) (lf 6510256153)) (node (lf 2056403) (lf 8781641047976964751372) (lf 2056403) (lf 2056403))) (node (node (lf 101715094446217) (lf 136352529481848) (lf 8781650092559614853200) (lf 101715094446217)) (node (lf 12953526425) (lf 1080987066340999196) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 14765416540) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664395965) (lf 8191246159524894654478) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606352326799) (lf 1117015862219309152) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325151) (lf 131956429127776) (lf 17114325151) (lf 17114325151)) (node (lf 1099005867797004452) (lf 9127018504) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490077) (lf 10737680410) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 8707800039481580060704) (lf 4764803079)) (node (lf 15503515811) (lf 1966252) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 12013600776) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167084) (lf 6051252709085342334988) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190542357) (lf 1144021517937393688) (lf 127555966140476) (lf 46731190542357)) (node (lf 1466515) (lf 7822131139562495524888) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 135805658841114) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 846754799297970190) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888236565) (lf 1116999921649516590) (lf 18143888236565) (lf 18143888236565)) (node (lf 1548349) (lf 8265096195010743402526) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 1062958375723958342) (lf 6510338081) (lf 6510338081)) (node (lf 1148553160883421374) (lf 846758097832853524) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 53330676293663) (lf 139654084452478) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 1080987067548958766) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 7674584199774221926408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326251) (lf 122052099260442) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 114360215797796) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 105565196386356) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241820693) (lf 806222408020246540) (lf 6241820693) (lf 6241820693)) (node (lf 132507192058031) (lf 9395585036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 783713205909569566) (lf 8781713131959281877052) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 8265105198911463276568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766869) (lf 936847139790258212) (lf 139103053766869) (lf 139103053766869)) (node (lf 136905641238713) (lf 8707583856803861233678) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 131954483085370) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 1080989266169593896) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025113761) (lf 1071977669606621276) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227907) (lf 7305649324896429572116) (lf 3227907) (lf 3227907))) (node (node (lf 123705863938201) (lf 123155503644696) (lf 123705863938201) (lf 123705863938201)) (node (lf 126457193447558) (lf 1117024661466447930) (lf 126457193447558) (lf 126457193447558)) (node (lf 128108608659625) (lf 114358336749576) (lf 128108608659625) (lf 128108608659625)) (node (lf 3473719) (lf 999907975236206618) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 10737762336) (lf 1335429)) (node (lf 95119098552483) (lf 95668115193886) (lf 95119098552483) (lf 95119098552483)) (node (lf 1679555) (lf 9298167936022699835476) (lf 1679555) (lf 1679555)) (node (lf 7181459499) (lf 5460875833932270125068) (lf 7181459499) (lf 7181459499))) (node (node (lf 112711552966797) (lf 12483387450) (lf 1071960072789655594) (lf 112711552966797)) (node (lf 129754989961356) (lf 136353669906516) (lf 129754989961356) (lf 129754989961356)) (node (lf 6510272597) (lf 846775145766289422) (lf 6510272597) (lf 6510272597)) (node (lf 958563) (lf 8191246158425383026700) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 1135014319756378152) (lf 130857453863016) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 9150395794262824747036) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 1112510066856788028) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 8191201123528620867598) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 1117009268907638868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341807) (lf 1008911881190768704) (lf 4228341807) (lf 4228341807)) (node (lf 13134604255219359170596) (lf 8190993954647226564616) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3326223) (lf 8191246162823429537812) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 120957017227296) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 16107503656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062970472298815628) (lf 1135043461646352504) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 130307900350637) (lf 7674512144379207122956) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 95668115988618) (lf 17047249022) (lf 1062963868517138474) (lf 95668115988618)) (node (lf 4362461225) (lf 136354877866086) (lf 4362461225) (lf 4362461225)) (node (lf 991329) (lf 1062947928283119636) (lf 991329) (lf 991329)) (node (lf 1728691) (lf 666610811921399822) (lf 1728691) (lf 1728691))) (node (node (lf 828750302635278484) (lf 139651064365182) (lf 8781650099156684619868) (lf 828750302635278484)) (node (lf 16711622809) (lf 9150611967044938924060) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 16577708126) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1139548161054572732) (lf 8707800029585975410702) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 855771900802154638) (lf 1144037463741677664) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362575929) (lf 136355549380728) (lf 4362575929) (lf 4362575929)) (node (lf 61029942616135) (lf 1044909887320178696) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277089) (lf 999887084514967578) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9597689991) (lf 3260783) (lf 8781641058972081029152) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 98967723868206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16107839692) (lf 936847137911209992) (lf 16107839692) (lf 16107839692)) (node (lf 9298240007367613317292) (lf 7305631306099873546252) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83418980732527781374738436) (lf 107213927710748) (lf 8117459208518689669180) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 783720903363379224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057749) (lf 12013797408) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 990869989521309710) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944730714125) (lf 878307492533633076) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 783720904437121064) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321745) (lf 1112511167710609488) (lf 6510321745) (lf 6510321745)) (node (lf 8523849793) (lf 990873288056193044) (lf 8523849793) (lf 8523849793))) (node (node (lf 10625756950164884652056) (lf 1144050657881211000) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1630403) (lf 9150620984139798331438) (lf 1630403) (lf 1630403)) (node (lf 66527500755045) (lf 846751500763217928) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260721) (lf 990895278289027098) (lf 3260721) (lf 3260721)))) (node (node (node (lf 83572078723204) (lf 3309953) (lf 129753378816036) (lf 83572078723204)) (node (lf 828755251310133384) (lf 138550545711156) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120960574963860) (lf 806234502648332300) (lf 120960574963860) (lf 120960574963860)) (node (lf 140203773452463) (lf 1071933684510441484) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309074) (lf 1008893187278503966) (lf 127556637229126) (lf 7822230220957885309074)) (node (lf 1564857) (lf 1117024659184746520) (lf 1564857) (lf 1564857)) (node (lf 139103322218701) (lf 417834) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933496) (lf 90169483231246) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663781805736280084) (lf 963877535526600768) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557138589) (lf 9150620980841263448104) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709958095008) (lf 1062977067421630568) (lf 123709958095008) (lf 123709958095008)) (node (lf 3547567) (lf 891794094777778196) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821505688) (lf 139648178307096) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436399625) (lf 9150548936441364922432) (lf 5436399625) (lf 5436399625)) (node (lf 136905372803301) (lf 129751499767816) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178813) (lf 990906273405468698) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 1044956066809085978) (lf 548869)) (node (lf 1335331) (lf 102265050841116) (lf 1335331) (lf 1335331)) (node (lf 663561) (lf 9298194946625347829824) (lf 663561) (lf 663561)) (node (lf 9150666052579048063144) (lf 8117504215927661133832) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 106507) (lf 10604339230) (lf 8707755005684329529380) (lf 106507)) (node (lf 10994520702000933650442) (lf 136351925076026) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1761367) (lf 16577036300) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 8560136003903971360780) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 2080563219) (lf 878297596123529256) (lf 127557308317776) (lf 2080563219)) (node (lf 1466535) (lf 7822176177757792567324) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344076) (lf 114361222430762) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8255266875) (lf 9529802766) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682637) (lf 131954281373760) (lf 121506840682637) (lf 121506840682637)) (node (lf 103915996946589) (lf 837765199745728558) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 5903588682303826657288) (lf 15504023779) (lf 15504023779)) (node (lf 3178765) (lf 8117414150532183326740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3195229) (lf 1044923081459843104) (lf 1597575)) (node (lf 99517413531813) (lf 16107421726) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 1135039061720793172) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 6936615359831718608908) (lf 16040943843) (lf 16040943843))) (node (node (lf 7527046286980775231620) (lf 14228676692) (lf 15570108458) (lf 7527046286980775231620)) (node (lf 7449468943) (lf 136353804124246) (lf 7449468943) (lf 7449468943)) (node (lf 8120967255) (lf 936847138313863182) (lf 8120967255) (lf 8120967255)) (node (lf 2007251) (lf 8191291194421656813580) (lf 2007251) (lf 2007251))) (node (node (lf 1677893641) (lf 107214867365946) (lf 8707854103567829532742) (lf 1677893641)) (node (lf 3825541145) (lf 7896071240443822080028) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424395685918) (lf 13288529990) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68727329366109) (lf 114358739402766) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52229017165839) (lf 131955758227542) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575583) (lf 1144019870012129344) (lf 12953575583) (lf 12953575583)) (node (lf 134706081112293) (lf 7674512142180183867400) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326229) (lf 8781587009179482718228) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 7674737335355692335136) (lf 10000343173)) (node (lf 6912548903) (lf 12081004596) (lf 6912548903) (lf 6912548903)) (node (lf 6375989319) (lf 98415417704456) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091597) (lf 9395453964) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5570256915) (lf 878307490654584856) (lf 1062971565098647594) (lf 5570256915)) (node (lf 20401618984) (lf 138555109113976) (lf 20401618984) (lf 20401618984)) (node (lf 1794139) (lf 108863664209946) (lf 1794139) (lf 1794139)) (node (lf 8389566549) (lf 7305577264003856629774) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 954858784151855150) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 783720903766032414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 15839158380) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 8781641049076476379150) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999903581552427150) (lf 1144039662764933220) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691421857) (lf 1144052855360962684) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777095) (lf 8117288043145546956808) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309861) (lf 891802890870751258) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11006197796) (lf 11208351879)) (node (lf 7046766629) (lf 123156980039726) (lf 7046766629) (lf 7046766629)) (node (lf 14698602707) (lf 999873892053663752) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 8781370831999322030092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516339626131) (lf 1008913529384468508) (lf 8191345264005464424508) (lf 99516339626131)) (node (lf 134702591025317) (lf 7822203197156533583896) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839366271999406669852) (lf 1062947929088426016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1040503) (lf 6936696425724523053070) (lf 1040503) (lf 1040503))) (node (node (lf 51131384569883) (lf 131954483036212) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 9150368779262130241576) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321697) (lf 1062963869255565392) (lf 6510321697) (lf 6510321697)) (node (lf 8389599297) (lf 7674566191972782178324) (lf 8389599297) (lf 8389599297))) (node (node (lf 88521357631641) (lf 92369177608216) (lf 88521357631641) (lf 88521357631641)) (node (lf 6912860231) (lf 8265006135112823734324) (lf 6912860231) (lf 6912860231)) (node (lf 7047274537) (lf 1062924286098227208) (lf 7047274537) (lf 7047274537)) (node (lf 3424565) (lf 13959299098) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 1062971565098647578) (lf 286739)) (node (lf 15235063971) (lf 123155772080156) (lf 15235063971) (lf 15235063971)) (node (lf 745551) (lf 8265105231896812109908) (lf 745551) (lf 745551)) (node (lf 1117024664621449384) (lf 8191345235418162102280) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1155211) (lf 1409163) (lf 8191345250811324891172) (lf 1155211)) (node (lf 103915460010125) (lf 16107700288) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211661586583) (lf 990890333708189708) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856721) (lf 120955675049996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893319) (lf 954870334661230632) (lf 127558113624156) (lf 10268893319)) (node (lf 2023615) (lf 864785696924631068) (lf 2023615) (lf 2023615)) (node (lf 9298154428528259072156) (lf 130853897093162) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 999877188910399502) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 1135012668542779456) (lf 121508719730837) (lf 121508719730837)) (node (lf 7084401006900703232156) (lf 837768498280611892) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772442787) (lf 8190984947447971807240) (lf 15772442787) (lf 15772442787)) (node (lf 3293453) (lf 120956211920916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3342685) (lf 7305757417884556427296) (lf 1335443)) (node (lf 125905424130181) (lf 11544100904) (lf 125905424130181) (lf 125905424130181)) (node (lf 1053962173263921290) (lf 1144046261109768278) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 200118431989860) (lf 8117206980551277395980) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 9961593097067773902854) (lf 15436636262) (lf 990900775847247914) (lf 9961593097067773902854)) (node (lf 131404458745999) (lf 136354475212896) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120885273) (lf 1062947927880466446) (lf 8120885273) (lf 8120885273)) (node (lf 2023635) (lf 8191345237617185357836) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929289) (lf 125357413204068) (lf 8707854109065387671632) (lf 88520954929289)) (node (lf 12416622745) (lf 9298023790048298139676) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 13959618640) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 129751902421006) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521357582479) (lf 131956428857440) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 1135023665873649748) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611234) (lf 720650709317664776) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3277083) (lf 8707863083279293595668) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 8707755003485306273824) (lf 11074183301)) (node (lf 11342766215) (lf 15033794656) (lf 11342766215) (lf 11342766215)) (node (lf 6375989263) (lf 98415417835528) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590573) (lf 999876089398640652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 1116976279800709144) (lf 114361826410556) (lf 1220629)) (node (lf 1482931) (lf 7822122132363240767512) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 127555362160666) (lf 14967087323) (lf 14967087323)) (node (lf 16980582645) (lf 720654007852548110) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957988797898440714) (lf 1026927929101942830) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004373065261234) (lf 1080959578684112926) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051105) (lf 936857586157355078) (lf 53332690051105) (lf 53332690051105)) (node (lf 1148555360443678942) (lf 8707908115977032499214) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 53328528793629) (lf 136355549110392) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624304800) (lf 8265096203806836424750) (lf 106115624304800) (lf 106115624304800)) (node (lf 131407143297191) (lf 738665108498317320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244331) (lf 108856349114394) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 103365099356196) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 138550143057966) (lf 92919941079177) (lf 92919941079177)) (node (lf 1744981) (lf 1112516660436992008) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 8117306059743079727116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525703317) (lf 1116999920441557020) (lf 8781650081564498575420) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 8265096191712208519192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709890978005) (lf 11006828580) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023655) (lf 8117288046444081840142) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477261) (lf 878307492936286266) (lf 33537319477261) (lf 33537319477261)) (node (lf 11658900736126696718364) (lf 8412670153098246389800) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6510223393) (lf 1062970470351863900) (lf 6510223393) (lf 6510223393)) (node (lf 1729451534196670528) (lf 8707583860102396117012) (lf 1729451534196670528) (lf 1729451534196670528))) (node (node (lf 123705863954585) (lf 105563317338136) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023044231) (lf 8265006138411358617658) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032745) (lf 8117414143935113560072) (lf 8121032745) (lf 8121032745)) (node (lf 3359031) (lf 15838576666) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 7674584212968361459744) (lf 1106053)) (node (lf 10773132748219717271556) (lf 138548935098396) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 876611) (lf 8412724220483030745172) (lf 876611) (lf 876611)) (node (lf 7315742763) (lf 8560289124092278980616) (lf 7315742763) (lf 7315742763))) (node (node (lf 147335430619140) (lf 13087653934) (lf 12616957994) (lf 147335430619140)) (node (lf 103365704188044) (lf 117661971955796) (lf 103365704188044) (lf 103365704188044)) (node (lf 1108003719927611542) (lf 806232303759261710) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507124957392) (lf 130851279847436) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10671546503) (lf 1035935127954047016) (lf 129757271130206) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 7822203199355556839452) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690001951) (lf 16577429564) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 7305757407988951777294) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282853224596) (lf 1008922877850550356) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 9298010295745849426076) (lf 954865387127341114) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604257418583777378) (lf 6936615357632695353352) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3244303) (lf 130851816718356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3293535) (lf 8781496943784004911136) (lf 1089541)) (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906611405) (lf 9372081019704308629600) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091627) (lf 5903624713299868942348) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911367) (lf 16644595832) (lf 1071965570347876394) (lf 96217938911367)) (node (lf 130854635823246) (lf 16107995236) (lf 130854635823246) (lf 130854635823246)) (node (lf 991317) (lf 12013699092) (lf 991317) (lf 991317)) (node (lf 2056371) (lf 8560289126291302236172) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 138550008963196) (lf 8781713142954398154832) (lf 101715631349897)) (node (lf 16711688377) (lf 9150593952646429409308) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 14764925020) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104127525053) (lf 8707754993589701623822) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365609119) (lf 1117015865977405536) (lf 122608365609119) (lf 122608365609119)) (node (lf 1581121) (lf 1117015864433901664) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260004) (lf 891787497707880456) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440927) (lf 891800691847462938) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543626759) (lf 3342701) (lf 8781587015776552484896) (lf 1543626759)) (node (lf 11745419399) (lf 16644407416) (lf 11745419399) (lf 11745419399)) (node (lf 132506252353741) (lf 9127780360) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 720652909012058124) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801155093) (lf 878288799225069596) (lf 129754989428796) (lf 46732801155093)) (node (lf 1482805) (lf 1080950782188306456) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 806234503990509600) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 9529671694) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236557) (lf 1135014320159031342) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026805) (lf 1080980469405351966) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338129) (lf 1112519963132674118) (lf 6510338129) (lf 6510338129)) (node (lf 9408965512754617893054) (lf 9932324884) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 53330676293661) (lf 1135043454868357240) (lf 53330676293661) (lf 53330676293661)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 8117306057544056471560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440943) (lf 130849266024474) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 120957285662756) (lf 92919001325703)) (node (lf 128105521160357) (lf 116560312827956) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510330785941) (lf 98415686139916) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735727) (lf 891789696731267084) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 878300893987373086) (lf 114362497499206) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 1080981568514342936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733455517) (lf 990890335318802468) (lf 121510733455517) (lf 121510733455517)) (node (lf 136905708437736) (lf 8781370833098833657870) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 51129237020685) (lf 1116999922454822970) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 9150611973642008690728) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890896033) (lf 1071977665580089436) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260675) (lf 7674584206371291693076) (lf 3260675) (lf 3260675))) (node (node (lf 123708011454621) (lf 16107372568) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035945575395639430) (lf 8265096213702441074752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 120955406614536) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359035) (lf 1044943972181000218) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 891800691847544864) (lf 1597573)) (node (lf 99517145063587) (lf 105563719991326) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794253) (lf 9371954912317672259668) (lf 1794253) (lf 1794253)) (node (lf 8255266859) (lf 639588114645499916) (lf 8255266859) (lf 8255266859))) (node (node (lf 774704907278172292) (lf 13087752250) (lf 13288128554) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 138552693194836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 712789) (lf 12013649934) (lf 712789) (lf 712789)) (node (lf 111830139851395718072385586) (lf 8560181039900245147660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 1144021519011135528) (lf 130857722298476) (lf 1253401)) (node (lf 3825639449) (lf 9297969746852769595420) (lf 3825639449) (lf 3825639449)) (node (lf 69825364353055) (lf 1044938479656304700) (lf 69825364353055) (lf 69825364353055)) (node (lf 68727732019293) (lf 8560136005003482988558) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1302559) (lf 1135023667417153620) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 1035933478955040832) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777316) (lf 8559928836122088685576) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3178773) (lf 8707754996888236507156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 122056528871456) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 136350717116456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 1144050660901109880) (lf 5436465223) (lf 5436465223)) (node (lf 139104127639725) (lf 8117234002149041668108) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 711652313336627224) (lf 999920069864292394) (lf 783713206178758790)) (node (lf 167130062766120) (lf 139653412798566) (lf 167130062766120) (lf 167130062766120)) (node (lf 794649) (lf 98417296834586) (lf 794649) (lf 794649)) (node (lf 9224480056518695862450) (lf 5903624714399380570126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828746454143238280) (lf 878300895061114926) (lf 8707908158857985982556) (lf 828746454143238280)) (node (lf 9150449853405299277976) (lf 1117024659453181980) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008928926708973726) (lf 15570108467) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 1139548160517701820) (lf 8781587005880947834894) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 999887088878010510) (lf 1035953271707844708) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4362575905) (lf 138554572636284) (lf 4362575905) (lf 4362575905)) (node (lf 108203214782563847118798886) (lf 6051252706886319079432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293473) (lf 1044923081459761178) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 8560289137286418513952) (lf 10134560903)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 131956429430988) (lf 936823497270362120) (lf 131956429430988) (lf 131956429430988)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 783712106397941788) (lf 8191246184813662093372) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 954857689203769368) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555767837) (lf 10738393120) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 999877188910268430) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537051025429) (lf 963877534721294388) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 954857690277511208) (lf 68723570860085) (lf 68723570860085)) (node (lf 794717) (lf 1044949474772582480) (lf 794717) (lf 794717)) (node (lf 8523817057) (lf 1071938082556821524) (lf 8523817057) (lf 8523817057))) (node (node (lf 87046201075363972919820312) (lf 1144052853146370172) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1728707) (lf 1117024660661141550) (lf 1728707) (lf 1728707)) (node (lf 7047274597) (lf 9127149576) (lf 7047274597) (lf 7047274597)) (node (lf 3309873) (lf 999902477677985818) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92368171745412) (lf 10201686040) (lf 130852890460196) (lf 92368171745412)) (node (lf 1044936279962468516) (lf 105565599039546) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1098999269653364884) (lf 98415686270988) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144046262788374758) (lf 103363488743436) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822230218758660702340) (lf 131954482855966) (lf 129755660517446) (lf 7822230218758660702340)) (node (lf 1515687) (lf 774706007795548188) (lf 1515687) (lf 1515687)) (node (lf 123709890863261) (lf 1466410) (lf 123709890863261) (lf 123709890863261)) (node (lf 136905708339384) (lf 8117306060842591354894) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88521223348365) (lf 1008911878976176192) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472885) (lf 9371981909726180720680) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714698912) (lf 1071986461069115443) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3383707) (lf 936830091722571796) (lf 3383707) (lf 3383707))) (node (node (lf 8265006124671624773784) (lf 86871887822876) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 860231) (lf 9298122889031309770816) (lf 860231) (lf 860231)) (node (lf 132506789388457) (lf 130851011411976) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195197) (lf 999913472794427418) (lf 3195197) (lf 3195197)))))))
set_option maxRecDepth 524288 in
private def p40384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x381475092ab8072025a954d275103d4a9e2089290a54b1bc43768544a54740ac1a19036a5430c1c35d85d2a53f09d404051b38dea1afa3d7c1b51f6d06b642f87ae820f05340a78107236606b294ec56b1cb54a6e2ae92998ad640f294bc06307e94a561588686a527099c8d15245909a215443788390f521e3c9225291a506025a947c72902f64a36318928ba2b60262944d26110594a1e20e8423250b0b541698034a507456c318528190722154318527f8aba15ac82c527d826e01f293dc03904d6468293cc5c707e949de12f82c6a4eb20e43ef5273836a14fa938c5530ad2157c896526fa2a60fd2936d26b04e60c5a935c27b24d304d40404095810e00fc0b48094a4cf01fc03e8339027949960d781b3062d451e1239146a4c700fc04d915b0c5d498641c8854a3db10a429f51db8e261bb4295874ea2af19bc21749df822a12524ebc6ed075e47b23a9c6ed0ea526d619d828293270b3c076832f05e50d2e168834a931f275c4da898f0eb2264a4dac7610ece277a4c5c20922ad1e4e3c9886f0f01070e4c581c323b626d292fc09124bb0c0417e81c6a41f483c45a525b8ae6143240bc817083549663c8880510410d2e1d6834a8df71bac37d5257807e025a3c2c86b0f09495645a876511511bfe37586fe91b7236c1b08924918b10ac2a088c50a7948fe3ca923b90e2213a467c4bd119d45f6375917c92ff024491f48f9867a45f2462c091074e04640de48bf917e25fc91d88c8917f23e445f88c491f3076447c52538c061bf2928c3a907a10d1e1658145068d493e18082fd0379262e0e1898a8dfb1bac37e524d899a06a40a5524b861a0f42924c1f7079d491e061814aa48b0254001814aa487052c8b08786a483118c24b523f87620ac491ec311037921d606b82dc8fef21d43fb48bf83aa22fa91dc1d103b223f291cc24d05620bf413f523787620ac291ac1651ead48ce2fc923184a21752917cf631c76055c7ab522d82ae3d7a915c5a10d7d48a606b8f92a44f1bac19d91e8a44b1bac8f452238dae190439c5221874e0f4290fc6eb06761b3c30186f8a43b180c433521b87661a024d7c9af139e1dac4c349b98dae26e290cc333242f0ea41e652158db60bd28d9c2f923661eda3f6c1791c991df63be87ec85bb0b2416e52138dda1c243a75211859e0dfc19586db05e5483e45c876711411f2643287c8a41b0cac1e6520b811e0a74047802b0032191411e8296a413192439f48f983a623e217bc2cf05ed47c616891f0a40f1c2439d5205859e0cac17952038c8a08f24dcc6410e75070e0e189b90ece25fa0e1c7650ed6263a0dfc1bf061a070a900c1611c8547fe0ee91fd8f1247ee43887baa3f31acc39c4f559eaa05947c351f79f7a0d0c81251f58db61cf28f9c7090e7947c61d1834a9097219442551ef8dd61b448f782ff0df1219e37586d506621be23bfc77f10ce1a7a8f7c5870ba947b638a87528fdf1dfc3f782f8908f21d442342bb8cea0aea8f5c2590cea175a8f4c6cf0df13d4e0b88f52a3cf1adc18b51e58dbe0bd28f1c16502ae3da28f0c2d10dda1c5435f42f1859e0bc217ac2cf05e9477e047802b003208f411d83890539276e174823c93af275c4ed875d13154776381834585960d128edc76913ad476614d837b0479475e30b8630856f1c243a842b5856a0c2c15b51d583060812571cae309662b7a8e9c20d04b91e9642f87a48e83118c24042ef859e0bba39fc7410d461cfa8e8c2d10e1e0d428e7c6f10222118c24a51ad8dd61b4437e45b985a20d2a2d9c6eb23590f4e37782550b1a174a0a1c5b30d4a16e209dc143060204ea1e7c3d305fa0f3a8e6cc09187a1d7461f51cb87521d4a8e4c04d22b1471e0a0813f238b05fc8e1c08f009602828e0c33503da05028dfc08f052610ec02680a2a37b0ccc14191bb86160f328dcc4390096063405051b7866e1bfa8dac7d7236721b43f943f587ba0fd28d8c6eb06761bfa8d5c3330672080a242c6f10cde10bc23385350e261254186875288fb11f4353848495e71a8c35a847a850b04440a0428185020bfc14246fd86761bf224ed1ab15e62be424e8afaa35f0cf437f51ad867a1bf28d5caed15ea12845774aed894e12cc57651a9812202ea8d3c5750a85469636886f6a34701048d0c097233f0b0c8cec78910e21f6a8cdc091017202ec03f807d02320ec419c9152a2b3023c8ac5199811a0a228cbc86f0f9546563c6919390be20aa8c8c4650d7d463e36b86be8ef31de43e9518d8c4210ba8c5c13101f11f1e41c87c6a313135435f47cd90e21f328c3c2a701614616058915da2ba1f328abc04122ae025a8c1c68d08b9025e0438096a3031a3c32b517f8c360a94144517d8d9e1bea058c089016145ee19d827ca2f301fc03e9177867209fa8bac33507a120264378808a2e7185c31751718f9621bc3c3516f80b602c28b6c27900fd45ae219868b08b903ae1da870901d545a604680b108220a228b3c78722cb21bc3c95163825e0c5a8b0c86f0f51457e3d5915d90e21e528adc85510721e3a8acc4350145455e10c878b0f8b21ac3e251558b2a18ba075c6ed0a661d4a070c0e101d600d28a9c6ef04a20c5a8a8c3af0e2a0d3a117c221045e00d28a7c33503e604f233ec6ed0cfa453612c85d8a29709442e95149822212528a3c5850b7d08a610e82290069) (ReplayFast.packedGroup 6 0x37147028153210e437c7fa844d1d46362c7248ff9257e4a9c0ba8db7006e3d6402e8e9b826201f26c5c0910822059c0b18ea11d3618c42188577109a213c22f886f10e21a343e587db1d3e4b6c1e080bb058e01741358d8a9d473a8c0b18ffa9feb3a740b18ff4a1bf3a640b18ff2a10f02440da92ad258221c43ed90870aea02f410082a1076e0b12843d1231d324afc7004e05882610442078e05033e421c3188ea11ff202643c3886f0f524bcc0a650878826215497892bc9c0b0f0484347e7853a29523d7c133062e1af424b451f8122371420887af1c0a1f9c86f90e3205e436c21a8631109e21c43dd88790a3e4ba60a991268a3f0f142ad876d0a3e07823f3ce05012237143f3815325a74be4895c435224f02843ffc0a5009a0a623f3c7af08221f9c1df87ff033e449c89592cd90e2213c97e512b8f7607842ad8ff4a24f38143d787e70ffe067c1df80910826104420792ef225618c42ad81e10f7621c43d58827029613a4061912723723e7a7dbc09108224b3489147e7a562213443787a90f964b4c0cf8fb70826103c3f352d3812202f49698fb6a57b20e43c780991c91421e0488411255a21c43ed82c5058e0a8405f8017004a0174843825f0826214c42a885f107220043c780991b16099495e8e6aa10f18c484347af9b8a381497481530f5e40bc86d843523863e140aa8fda8f5f4ba40a98e051b8a4bb497c843523864bec3d7816b1eb14bee0ac815f1ec94be682381591fe54bb697481531c0a02446e292ed02b23fcc21a80b9002e0282974d2e91fb6104497490e30c62213c43887db109a21bc3d48e05205e0244209840f079e0f1454982c50e7e0a848dc80bd1f0a067c92352e99c0a10443ff819f03764ba41df930325f23fe4318884f10e21eec97d5303877e104497786310b7242d41a19301879e29fa977c3bf0826103c426884f10a621bc438885f0f521eec3ed8801105605340a581db058a0dbc1a180c10186047c15082d7012246a400b8f7d081e46e407f846f09d642ba974c7ff033e104c20792b10f5e4ba442647ffa5da0efc20887ff25de4bf63188ff8a59b4b3431847ff812210449778631017a0a8416287db10e21ffc1b692f3868642d2977c091259b4b3442752ed81224ac442780bd10e20a84961c7db25030f041624e059c0a39748178e8102ae3f6a72ed28125e63972940c16f02c63eda702c41308223814871928d1d013816048841125160efc940819f1c0a3a84318884f10e21eec3ed81db058a0a8409492c31b15381694583bf0122104c20880990f1e1e2441c887110aa1f7c3dd8631058a076c15081291c0a4b0e02e80baa5034a2c1df92c32502392295cc85f10014a0604892ad10e21f6c16282a1017e0174209841101324ae43c792811c094b0e048841308224ab443887db25160efc16282a1017e01749618d8b251a3812961c41125723a84318885310be2004977836ca5734afc843528b88264ac49458e5c8f2320143c84dc5882211149618dc51e6e3c5c318885510721e3c426886f0f52111476c92b91c56023c976816702be3ccc8dc8ec6a5db111476c819f0826103c0a683431e114b9609880faa573104c0b180989f3b104c95c4dc5a586067c2208413081e37140da90df22563fd4426886f0f523e749768e9c9f3b0244209840f25ca05340b3815f224a46e47ce52e5868642c26e2c0912586067c2088dc521c640bc3188fdb109e21c43dd92e51bd64c04740804525fa054c0ad80a108724372980c413081e055c92252e5882218c442788710fb61eec2b783c525c94bf62b78e03878a07826e2c4411b8a412c89583bf109e21c43ed82c505424bf470192ff80ba46a297ecdc50882412c89583bf109e21c43dd92c3033e4bec0ac8ff4a5f704a40ed52e583c601cc16347bd90be1ef26e2c4072586067c6e283bf25f2056497252f9812210447fc8db70c62017442780bb10e20a8497bc7db05894b961df809108224b943188e0500ba02ec15092dd058a4bd63e5886f0fb14b961df92e4a5e705bc0ac8e48a5e3104c207884d248a21bc3d4814d25df0d0c73b4dc5a5864ac46e287af109a017443787cb25a646a2976c16324894bae4388826a5d321bc3d487e7a5d2053234dc7f30fce0be434d82dea5d30d0c80f52e7802e009495e52e5909e21c43dd856b03c14b8e0328496a5c31bc424b52df86862a2296ec41308220a8496890b4a5b7104c20882a125a239da96cc091256a005c05c52d790a64b568c984e8a5a7104c20882a1203e4b461a1828aa59f133c2a052cd90e21f6c96352c3a5864b32965c57325954b362228f24a59710e40c384cf0a821424286874925931b6439d52c3a586104487f8631109e21c420392bb259237aa95dc08f25754b2604787db07824b1e16282a101794b160b984e8a587104487f863110aa20e43c7844508264b0c7158f170132058c76c52c3882243fc318885510721e3c20984072582362c6f5809902c636da960c09125754afe01c92a6a10f02448718ea1255a21c43ed82c5058e0a8412f80bf002e009402e8e050072099404b90870f1e20e440192bd02c63fe295ec36f05ae0a7411b52ad81224ab495dc05d01714ae60b78098a56f1404549512b882218c489552b588720244959c18701414ac62088631209d4abe8ab8694a55b1e2442784110c62)) (q (ReplayFast.packedGroup 6 0x10bc1f5866d1655301e21c808f0a021c8c605899117fe10bc1f5866d180d3e761df84cf079e10e404792a51f3a238c596842f255e19c43148545017e019424b86a708c61cec2874f9d877e3e72986c12913dd4ab6702812503bf1ea495681dea56f100470444ff889610fc1e784ff1c5a3cf4776816f077e28247cec723256d13fe2a3843f262e0efc27f8eab02de4c947ce44ff887e151c9869317077e133c20884ff033e1c8c318884f10aa21c441c87bb0f1e3e7499590da89ff0f3c87184ff265b05bc995c1591c9513fe0489329053a2e844948b0f0ce213fc21753298d2a1c8c993cb2d0a02302a986c44b088e10fc7538f3b20a605bc1df930d264b1e3c3c4883910e21f7c3dd82c503c24c8e1509321833e438a646c0ab089610fc2088c8d1e7a3bb41df87230c62214c42f8801263a4c7e0ac8edaa63b10fc225836d1db610fc225931b86863c2a985c5090db237128dacf0b06863b6a646c447087e1044646913320a61c8c1e0863110a6217c400930b088e10fc1b690bb06863ffa646cc8d23694c661b6814d22c21ff2963c343217946d621f9108991b133c646808f079e10fc2088d67077e1c8c318884d109e214c437887110be1ea43dd87db10024b1c0cf91b5261f46e498851b5887e0efc21c808f151e1a54987818d165e238c284842f0db218a439d4d67887e40ea646c44b087e10446468e2d1e7a3bb439192831f393236224844b087e4c5c1df8c8d1ac7358c6b38eab1f3a1e3c41c87df058a0a84871819f064e4002646c3bf087e104498c819f0e4618c4426884f10a62154437887110be20e43d487db10021e3c7ce82c7058a32347258159018b0914224844b0826103c1b6836f05960c741ce814b068603148da5319877e104487182a10e4618c4427887125ed4c5e20890551cbe1c8c318885510721e3c989931582c63ee2989c41301310c9e0ac83bf0826103c7ce878f0f0e1e2441c886f10e21f7c3d487bb058a0b1c0a5814d03b609141ce80c506860c9c8dac2f9236a0aaa963c08f258d4c3e98883bf058a0a8497f930ea62305640b58f5aa61f0db40ed930f1eb6048c6dc530f9c0a0d0c7bf530d888e10fc7538f9d20a54c2e0ac8ffea59b15dc21884cf259a141a984c43508b94c1e09283c5260b27bc09d805d25760114981c10d24cd4bf60d2855525f704a40ee52f9804e10ba979c84f10e2206a055c0ab21994bc621a845a8f4321c43d052ef861a0f2a055c0ab0e4643fa8e0c10d23814bb62b892e98862116a971c12501b94b763468458a5b714f437892d38232125a3d1c86b0f454b4612682b2a587024496152cd8122133c2b881b525874a9429f80b908c64b8a3ffc439011e061c3ff52bd824638140ed92b18f524ab643787b88fff1ffc95a525b899e496a945c05d248f011403f47c1900a1f02922c627085d490629e91238de24902313c6290c4e1afa871c0910179436e1df81e0a16b005c012829d04753fe602380809feb067c0f04f7d879e282279bc29d161d3b1e33b8e2b853a2e82055c0ab2199371626792070a81147e0c18508815738ac86d8dc50a3e3b1c7998435238a1cfc52c808f08220a6402680a102a602ac31890b51ff23fd41e08f8481572134427886f10e21ea43ed928101560a8c7be8e051f9d3cce21a808f030e449a763c435238a10442078f371d8e18c4429885f1056448c8718f32a24710d47fd4dc59b8a43da871c1791bd5436e7158dc521b643da86fc74d0a814376024813704ea021286dc29d14b21cfc843c4311ff715dc22d4e5d8ce210ba5ccc29d0b722e62715ce5d02a638ac0478dc525a50d36387834c9f6f0f8435f4e77808a028272ece5d077e147c2088e771fea18c4427885310e2217c3dd880106da3edc055856d03c13ede78483431db13a862b084e89cef0efc20882c51cee4b343ed4e5d8a3e3bac958884f10e21f6c1e08e5c9cef10441628f851f6e1f6a72ec2c50546407a715ce5d0a3e4a2c1df8ea110e21f6c162841308223fd4318885510721e3c04c8e2b054639da7facf37054642d2750c4130822213c3c4863101323a827edc6710e7e26442174fb790e242d442786309f3f0cd41e54f8586863a6c1b687cb10de1ff27acc54d09d13a8e209840f24893a6e209841125a1362e8cb884c8fa704d418b451f812237146c587d321b610d497487d30a3e362c6e290db086a47147c290e308223a6c0cf8fdb1c0a3a7e3d98631100a215a74dc435238a3e14208840f25b243746dbc63110a6217c4158dea8fa7362c0488dc50fa6054c89580911fe6059c0af912123723e623e9cdc51b16147c20887d3033e36dc21a91c51d3618c47fc8f9f1c0a1ea443787d91d013a6e28f8d8b1b8a1f4c0cf8db7109e21c43ed8e81886a02441e082c5054202ec00b92b501421cfc0f48a929c0b104c20792469b6f104c208840f22463fcc318884d10de1ea40a6834321591f4e6e28d8b0a3e02442098411081e02e405e8017054236dc21a80a102fe38143188ff91f3e030c96e90b50fa60d0c41c87b1029d38164278871258537ae23a84ea9b6f4b6495d84130822103c8918fb71c02448431883b7109a2144429886f10d6217c3d487a3105613a42a38201040605fc08f8f991fe6030c01d814f06ae036a6c5c51f1b16438c74092bf254e37ac01b803f00ba3a6c7c24d8b8a3e) (q (ReplayFast.packedGroup 6 0x314055844b0826104419383b9033e15c42678431082202440dc8bff0e4618c422f8ca900ba02ec6b5c6770ce214f421786f107be125a654cd871d4636ba5ffc4130822103c3918631257e2134721886f0f5205341a18e56864f15c4267844b082610442a0832707730ee47104327886202441e783c1053a24a48ab8ba0820f03140558449020e067c130832720ca450480983bf0e4a1a6c1a190ca864f112c224832719520efc9788531079e1cfc39183e587ca2ffa654c19f08261044207905d0e523f0c318884d10de1ea4951814c864f067c1938d7f20ca3aec6c18ca8864f067c6b583bf082610442078199064e1ca4318884d109e214c42a886f10e2217c41c87a90f762004415878f06de13ac98982d708de394c702814b1c8203047ce80fc864f35dc6b98eb5064e402a6b5c19f0822399c82e87291f863a8c3184d698f7a076a665c2ff056532a61939012820f03140558449089610442078261020e332c77b8f511e8e1ca43188ca910a5332e0478449081e02f41508ccb20ca450464687db10e2209c3928ea09997104420792f10a8e1c8c318884f10a621c442f87db105613a482e8c8d877e0b12083c2610156112422584130822041c7198f51251e3d1a083c0ab020e112488f410784c202ac2248c8d0822103c318810710a6399c75a8ca990be20ac7504c8da5820244224841308221ca482e8eb51c2a0efc04c878f107221543ef862f058a0b1c2c982a104be099405f90b52125098697680c4824315b43b64107882218c442a88390f1e4c4a062c0ab020e048406242458abe13a2090c43f08963c6422390e5036a4b041224107818a02ac224844b088e10fc0838ca91e763cfc79e812103623b6c130815302c6057c0b38e2d1d923ce421c8573099e142428686d908ee1cec62fc4970e9214f2130c43f08963b6c0cf84130822103c62f8f390e5218c4130884c98bf10fc22584471e76317c0478edb033e104421c818724b61c74318884d10de1ea470291b91d91317e76d819f1c5a104c20780990f0e098643787a926360532090c0ab0892112c21f81071e7e111c79d80c50242098471692cb1e72059c76d426182c63b6a090c0ab089610fc0838f3d08923cfc2238f3b018a104420783bd1c5a4b2c79c87290c62214c42f8801105613a427585471db609841db812084c308040bf84751d91048698d836c820f03140558447087e041c1308121036a3ffc3ff81672259098606281070156111c21f84130822103c090819f036a44cc7ff87ff225a1ca43188261109904861e080ab087e024405e82a108220b143ed8871109e0484595c7230c61048609092c720011f9626a8496820f03140558447087e041c0cf81b51ffe3a9c0b18413081e02643c3826190de1ea40a683432175041e05580c5020e111c21f92c104c21f5c3f28d8d02c636e23ebc7d702c605ec7fe47e587821f9475381631ffd1f965958573099e4a9486f87e496573aac0b190008fcb10443918631257e215c3f287e1900a1f82593c20103fa0cd41e647e59916024416282c70542097c13280bf1cda005c012806700ca0c5c725829d02be08dc1728e3c8faf3a940b38e4a84c34b04055843f04c2363470583bd882610441dcc7232519098605583c1087e442421f809108221c8c95f8631109e214c438885f0fb6200416282c70542097c13280bf25ce39b20ffc4031d51041e224843f1d5a041c0b19002820f104421f8449226e3ab42239135036a4b047068039012e1e3c41c88550c5e164c3c488710f061e1c43787a90fbe4afc209928f2262024408382c5058e0a8412f8265017e42d48464107888e112421f91350ae601546b48d6b0392112c209840f076e0ef41ad83b92006041c0a78261018601d47d3811f030607fa366c33500f513fe13a926885574b5c3184245880237b2062c0ab087e433c59384ff015610fc062912f20aa05cc1df8245033e400415592c70d37104c2079318855702ac21f80c509fe1c948974245887e112c79e92bb0802382a090c41308220a8416290bd0fb61f3414540c5964e13fc055844b087e104464683bf018a3ce439481730c62214c42f88012639031621f91b51656067c1df843f0822103c3918631109a213c429886f10e2217c3d487bb0fb62004415836d1f4a13ac1df836f0d9a0db4224844b087e0b1416381db0542035c97f812118be03146dc4121863a0e7412282c90242099416f869b0fca21b443987d70fe20aac17c834319954ab612f82c09f3b047c0ed4b2b877e112c21f8411236a3e7479c87290c62214c42f8801165546d60ac81731ff93e761df843f0822103c7ce863110a6217c400882b06da3a847d2cffd068642e27cec43f25761ca4703c4011c0d359e012823a9ac7009411b4c8d9ace02aa593c4ff0156112c21f841308222c9c7168f39251e3cf2593c0ab087e112c27f8b27077e11246b180ab087e13fc5938c07877e0a741e7873f0e462e92593c41308224154828928f1cbd13fe64685810156323427f8547087e359c1df8b27180e05648004c07889610fc79e808f0802382c95d819f237240049568fa4964f02ac6b383bf089610fc2088b270e4618c4429885f10024c7c595d1b506d92c9e0558c8d09fe359c047843f261e02ac64684ff079e359c1df84cf0872023c9948f9d0a62301c4718b2d164e) (ReplayFast.packedGroup 6 0x6d405e82a1258202ac22488791d76386c1e08039012e32a68ce82c490f303140838121036a4b0405584490e460fac75a92bf1c290c9e2ba8460824302440da80bd0aea10c426792cd08be150495283b907660ada083c121020e03140558447064e054c43c816f02e635dc757487982a641640bd8d771cc50c9e09081070156111c43c83bf195215f489d83cf0e7e0c9a654c0ab088e041c0908ca910f12cae02e8ff890f341641f590608513023c8dc41218156111c06281070242054c6bb828902de05647274289818a04840a980ab088e041c6bb8e6302c63ef2090c107018a02ac224844b088e10440908547079e38341448f4b1de20efc3918631109e21c443c87710de63d2434693268513111c2258449079e383421882891aee063428084f3165641847d783bf1c152cae2a384471b8a35ac3ef819f165620e43df90da8fbf02443ef4dc5812237141e08723033e302c4c88e5d01790a26223844b08920f3c706828920c20efc71583ff0d1a450a144c447089611241e78e0d0a8e104414483bf1c561a343918631109e2154438883910f21e3c3b893130de63ada45fc8bf09e63cda144c0910826104473187230c624afc42688551b9221bc41c805d0f961e3c05d809b0542001414490249c1b10447a69063228a02441df87230c62215441c878f26263ae48dc8fb11c1704949824deda5de04e26e3c21d04fd37162088f6b1f7a38143918e9e869f0b441d6834e9657104442a8b2a9aff0f2c18081c082434ba40624107818a02ac224844b020e054c090857107ca35de21a808f224d04860a981211aee35fc21a8dc502d605cc8e18eca9b8b35fc21a81531dde05e48e18ebe9aff35fc0b781731c5d35fe777817b1c4135de0a9809122560f961f2816f02b205cc72643e587ca05ec0b38e4287cb39840b18fba8243054c21884cf0a1a142436c81211b8a1cec35586b50e920f92400c74924810f9e4828929057a2482090c12102de05640b58ee10122394c8dc8f5e82433bdc04881211cce46e47b8815f1f8504860b18fc2820f0314055844b020e0f9c09088010a8e0f3c39f8d77077e35fc7a2872518161a341ff8f4e9aff151c22587231b5e302c34683ff1e8535de77a8daf1ddd200609083e70156112c40083bf079e1cfc6548f45064f1c94193480182420f9c055844b1dea3bbc1f5c55f1b5d0f96969853c82430f9c0628121086a023c08380ab079e1cfc1f58d7f037614b42988801077e0f9439187251b8e4bfc6bb4dc7a01216e4860834312de39745f84daf8822103c6c3c7290555200639f83cf1002416c1e08d838e4a2a4a400c4350e7e0f3c047872310024bfc1e08d729aff10d439f83cf011e4b0405e8801077e35cc39187251aef10047094d7398163f6c29483e49ad70efc5474801900210046e648018a8e104420787230c62214c42f882b09d210046e343eb87ce03140838121079e20041f581bb1ad60efc39f85b915261c948048b9f218135ae1f3880119531cfc1e783bf1afd2e7e1a18a7e87d710d422f808f07d520061f3873f079e0f04400905b0e4a157c602480187820f3c6bf43eb817a0ee405c867709aa0194970854287cf20041df83e7018a15c42678121086a023c08380ab079e125c5cf83eb0a7a046437880c5077e0f3c24b868d086a06f417e91230a0e47a460343eb8a76455c339897d07d626125cfc08f0a82228c8ab480187ce02ac22584111dea0f04391863110a6217c400836d1d9e0d0c7724497886a117a1f3c0c50ae2133c0908435011e041c22f83cf077206e41f38b9f077e125c05d8027085e455c314853d2246141c39d86cf180f2a54546875f15212e7e04784cf0ae210d422f83b90372067c8dc8f6f1f820f046b58e0501761ea4013886f22ae1ff429e902922460d0c283871d06d9125e33888a3085d0f9e0838121011e133c0628571086a117c1dc81b908220f043918631109e214c438885f0fb620041b782d71ad602ec00b8025004e45642179157053218a429e91230a0e26e493b823c877302f433b854082430f9c09083b9077e125a45fcd77012238ac3efc0b9017a009c72e4497879e066479b43b9a0b60f3c39f83c10e4a0ee21f3c1210156112c24b819f0fbe0f9c71893130f1221c43dd856d21b50f9e05580c5020e1f7c1e783bf099e10c47158091077e0a74494842f0cda0f9c5cf47df892e067c06285710862048408380ab08963bd40dc8fc1079e0f047158d730e3a1a6c1a19028892f03142b884cf0862048408380ab089614fc2a092a5079e1d2460383bf195238c49898e2b0f1e1a3441c8f4f0fbe0b1c12f82671e06125c4dc91df117d125e28684970325301e1e78ef5078232a2193c567180904861938121180d35fe3918a929aef115c7154121864e0efc055844b08220484391863110a6215442f883910021e3c1b693131c3e2e761a18e24824304840628571099e10c419383bf020e02440dc83cf1c5635cc14e8b9d125210bc8ab8629174e1cec367875f174535ce267850d0a0e064c23b8d7325c214f26b9c091117f455c14e8928824303142b884cf064e0efc20885410e861c8c318884f10e221e409044978a0e143407788bf092d32a60488ec7017e009c8ab8e2a892f118c23c849706122ffe35f862707c210ba193c327079e1cfc39183c107730a745d24327820e)))) (q (q (ReplayFast.packedGroup 6 0x203e408841a8feb205420d47f3901e106a17cc7f505f11fc63f982f88eef1fc417c40158eee00523b9c77300291dee3bd80148eeb1dd400a4e89812206fa742c44b011245ba47cc6eb11f13a0637792309cef1bbc91949df88d2277a15bc6ed056d399e37791ea8be717cc8f74e638dda472a72ec6eb235d395e37591a49c971bac8db43f187ba0fc205fc091017d1d3e376874e86a70b441a9435185a20d423abc6ed0ead1d46376875088db0f7c23640a5811e0292053c08f014d027e047809e8df31bac37c46f78dd61bda3aac6ed0ea9033616a80cc85e70b3c17945d58dde1752722c6ef2299176637785d88ba31bbc2e84e438dde452a2e9c6ef0ba5175e37785d687ef0f741fb43f387ba0fca2c8c3e10b21084616982108173024405c40a3811e028a050c08f014138c6378914889271bc4249449b8de2126a24ac6f10929126637884988d631ac49504e2b8c0246b2713c6690a4a389642e883590be20d2710c08702ba030c921809a9c3f0c5c09982e501f121e626988789c3b1bcc5604e1380c6383e0988e0d808e01f2430c83910c1382e043861724c537be3a286689bd7133c2b992729b8b04c46e24de380be018418b4dc59ae603ea6dbc08f08724aca6bbc6130cd135ce011807a810b023c21c81871ced020e04180170109347639484e89a3704a42b081e49773011c935424184ee0c5a11cc241003a08e205dc09100ce0ab405d4b99865a03e245fc46509b121e626886be905709ec18b48278332280a400d32d262a397a3ffc7790f611eae43887aa8f971f2c0b381731f711f2e82881591ff90aae01780fe84c30ccc1e5424589d20794083d1fb104d02f60248279048102ae20880ab0896031408380bd1e42098478d82451c4e10d4390863110a6217c41582ab238a3b0c3e581611da91f2e2078dea855702ac2258107017a3c841308f1b0e421cfc77383cf078a2a4a122c0ab0896041c05e82611e363c84208840f0e4218c4429885f105609140b28ed484c302ac2258107017a111c1308f1c817b041c06280ab088e02f40a982ab1aee3a143e5908721ce05947ef47cb888e40cc0ab8fde855702f40a98107018a02ac22487cb1aee054c15581210862133c2b885090a1a117c36c87df0e7606e440042ab9d1240dc0ab8fe28243048472c8e4502b63a0a090c12102ae05c47ee4121a06205947d940bd820e031405584470822103c05e90ed024210d43ff90e7055647147c487211b6d0aae87390ed0822103c43c8547055521e681990e721da1cfc1e78dc48fff111c0908d77012246e43ff8f8920664bc492493068243111c090887885571c841554879a1ce43b4742841126261e3c42ac83910aa1ea639086308243421c090478990e21e22090c431088e3a1422490ef20664c4c3c488710f76116c2a383cf078a3fd445f40bd8122041c06280ab024210d41308bb90f5215d40da845f017a02e41dc867700ca21e23d4c0c5024202ac083826117724c243468de317324c242a38bb90d1a10d41e7873f01221ea46f7805d2576011497f807f00fa06ec0dc82ad0672346c1e287211ae5346e68d8d1d062d37be3f38def080643a26f1c0c525e204826e2c3c50ace1c8460247a98822103c3d44bb9886a2ee462fc57508b52ee622490eb21ea40dc5cec3cf0e7e1f9e1e2872115251f961e28a8c877b0f7c2174121820e031405587e502420ef23f2c0ab018a041c1de87e50fce1a345ccc3ff21e11ea681887a905551f9608382610e7e066450b87af8e4243423d4c72120610ef622490d8820f02ac3d78107088e112c7954107818a0ef40a98d77020d104e209816702f23af2209cecb02be3b72083c3bd02a61ebc08380c50156112422587e508261ea40bd81671c3d1ea671781631db9104e2ba8431099e104c92d850903621ea258ac2d122a11f9671981631dc10ef606281070aea4bc4055844b0f5e0ef479743eb899e14221dec0ab0896112406281070f5e3cc41de819f07d6387c1e08723173a1a6a1f5c4110e4618c47518ed6877b15d41de8b27061a0c3c3a690df0fca469a1dec44b077a0fac79447a98db21cec35586b518bd104e2ba8431099e4c2c92d43bd882610442078183077a387c70e8723018618c4426886f0f522e740a747af820e031405584470f5e054c3e58d77210e213e4278eaf02ce393a427c16302f640123e5c0910aea06d405e8201074a2c9a3d7c0c5020e024405584470f5e421c3e5913b201e0f04392884f017a067c34d8343218d213e1508f85218d1f2e22384492232421c2088b151aee2e643918631109a213c43788710f961f6c5dc805d2576011497f81e7054201ec1e092ac977310d422f868d01222ee474080bc9b771c4c3a94bb985420f041608bb904d636ec74d8de29773431474d900c973302442a381eb1b5e02f480282a107821c8c7c290be962b111c2249119210e02446e2805d258202ec0d9829d0e7e2e6433b8723177207ac58a4b99853a2e645898bbf03d20d6c5d04dc98e5218c26e2c447210e37141f58e0e9b8b111c6b583eb1d5d35ae39192be97730f043918ba5178e2ee41e6875f066e2f0a43cc4d525c2469a3d7c0c5020e15d497880c5020e21e4090c29d14aa15d404881b5017a0abc5938121017201940338017004619dc8d3819b0de2448c3d78203241a03fa43cc091020e) (q (ReplayFast.packedGroup 6 0x4e8681e872120854e7e1d98677056d4e7635186a70a5e12541868752a737455c3a85399a6e602c29cbc6210cb14e563848752a7271a3c9c8c43308b13d662648f58a71f133c217538d8082025a236c46d23594e2e23691aea7131fcc4268630a3db47b429e83b50ea11f263e487e8a70f10a432b5385885214229c1c04b031a029a9c0c03926ff05c404d537d88364dee8c984e4a6f31bac30351ad8cba195c38591aca6ef484411c5375836a02e23b9c2090ee54dce3ce88208ef7030c265877aa6e30684057536f841208629b6d25901354dae317915b012d4da6265880ea6cf06d42a05365839a0b129b1c2c301664d868b287d8a6bf0a8c8b29197230e4d76005933ca48b0f74922535b8b960c5a9acd165269d4d5e3108682a6971b7c9a5530785424c1a9aac2a526a3022c30b88170f661f549a852d3a5a60c5a9a9c03501ce08fa0dcc1b901714d4699d814aa69f016c22580aea69b48ec3dd534b84660bc2992c12926494d2695d83b125fd4d1e0dd92baa68b148c9a1c48707e54d0615380b2a67f0a8c99ec6172331219603183f510ca0fca99dc00f2331461e2289186a6731c842b384eca66f0c44159533581864ba28c2d1851e954cce03685d307e14a360d3854f25194cc691d931aa65f068422880b30cce4cb6430879aa657014c926532980ba4aec981d30300f94c9e0d08eaea64b014c950458d84aa1634108531f862e04d4595531d8232126298dc6130c5d20ae139882aa6331e9c2735317865e0bca3d3c7a7105d4c5615682af062d4c4e23b91aea61f06e40dd8316a1cb153c872530b899e141a983c19f017d1fee065848d08d91a7e3fd869ea60b0bf40e052e9834a13340a552e7899606840a592b103b94b4e09a807ca59b132c0d0900102954b1e09a8de2a57b009411e5171a2e20262959d15d01654abe25892ad89720772951c3dd23194a860d38555251b490493bc1dd24e71ef43cc526d809201f2935c12d062d49a60368316a483113c92052638276278a926c1a11c0a02ba921c0c301b949060d380aea467016c22581a102ae1d5e3ab80aea46310dc39884790a1d48ae1978140a41b153427251fb854608248b451ef808a0282068c209042e03443ba51eb88760a4c02680a6a3d31e8c3d6460d8c1a190430541038daa040a8f1c1a910b1477e22781a90165472e07c86e101f546e60da92c0a36f02ec8dad265258146be31291ad8c461afa8d3c0f901f61b841784f4b8c3608247a551a5810e186c9558791102d466e43c86bf0c4a10ba756c0910d1218842d48eac9d7b18843448ebca2ff3dac3c9c79300e9452e227914aa2df083c2e2859082070cc437d40fd8206006c07e4ead9d5a45328b1c46f1f71454642488390b31453621b8653077b1cc43958879077a1afa8a5c1a9015d45263c39165224d451e3c4809a90d71e3c3c3877922ca21aa8a2c0410412450e04d91710e8d45068658082a277449c89bc7950f1202623abd16701350ebe1d787150ead44ce2d3922aa257161c2e9512785463a12755ceab08224662425c45105523aaa17cc84b05f143d605c8065062d43c62318494a1df01140514f6b88a23daa876c6210d12195a873c4cb029d439626484e6a19704dc8b150c7892204727dcc4c91f7143163c8809aa17b1e1c04d50b58abe1bcc60d50658db21cf2830c00b01594166031807ca0ab00148cc5025818605840a5500f8226045c01a5001835a1e640574ff98186052a7f1c4810a1d3f7e05a915d23313f6e39086329f87008c03e4fc1841246627dec5c707e13ee62a484e69f5f018c01a4fa585463e743ca80b09f3b1f3404486170546203c00991988ef7185c104877b102d3e2600b80b89edf3dbc8cc4f859bc601ea7b7c7d5102d3dae02991869ebf171c3044f5182ca0262756c20f1d593d3e35a92e09e970aa48cc4f3d80ba383a79bc069054202fa790c20d006921de265814c87db0fb41a287fb10ed3c760bb803f01353c66318841909d13c0e23a84e69deb16ec16d4e1f809e387a778c06300fd3b268b084cb1d92052a76ad1610996053c764c0110fe53b1e061814e9d8700e404d4ebf82623fe275ec5c70d013ade26688589d5f014c0574133825604cc18b4ead8b46170c2c84eab80a602c2754c069017d3a8e04b800101613a7e30b82a305153a6e1538e849c4306a44218aed801202ba43ec02f01f121ee30982a70cd121ce034927890e316ec1fa486f80d202e2436c0530f0e4594058486b8162002c8cc4869808e49b2432c05d2335217e0aa92bc90b300fc71048438116493241ec6e9228d201e0ae91e2900b13045764287811a0a1a146c08d0519170637485c08b7f1ba42df428b811a0a2a3a3c08d22fd0fb6373874685b70f5c1f64151811605420a4c08b0291053e045814e829b022c0a6414b8116052a059c08901650b2616482da85bf0b2416f40ad811202b205ac089016902be04480ae8133021c04c409b810e026a1a6c2d106991fee40387fa8fe321b43f8477b900a1dea3eac8050fa91ece40287b28f4f20143d3479d900a1e72407c871101d1dce43887728f8721c43e147b5907a1ed2420c865108520e643988408ff321cc3fc4831907221f2401c8391005208e42f887a8eeb21ac3ba481590d6208a3f9c86f0fe5204e4378858902321bc418469f90d21a7a20dc8130835) (ReplayFast.packedGroup 6 0x20ec93a87c129ae53640524ad9a222537c88b84c915b244242a584412902206440894a929c301a443783f3033e121c2914ad9a22241f4132843508b647147ca847d024e11d4200840b21fe446c034886f07ea07bc2fc8ad8a38f0ce48e3831104f9537ea2794dd880243fa068c08d01a14b660da92d8a9b70a8c85442ef865e0bbaa6bd4d70586099483e54d982a6077486d812321ae062c7ca54d7851e323486b54d580d25042a69c7890f56026c00192e8a9a304940ee44ff809213faa67d3a310de0ec415080691a8e0fd44328259006e011402380491d2a3e5483e94cf0106097c8d154cf9a8e3524865904302d2026ca66c78f24ea532e1e282c4a90b186c104866729724662332c069103e521443084190cc952f6a5e80b0a993012477854c787f243faa62c08b0686186c76a54c388ea298a6c1c4db21ae1cfc1e18d82a98305c404c54bfa39611ec07d4d67802e359aa5ec79b10c219a2a5dc02507a60fd2a5cc7d510c552de94b90fe9667136c88d8131026e3e5437f847d02ee157c3798475183607d459954b587fe43faa59c405223552c603894af88a650f2a56d0ff2842446aa55c1a11fdd52a61fe90fea94f062c7f78f950342030ca3054a5808a4562a51c40b2235467e8cf809890b31c941b644178996216220ac4150022105ca4f834329431ec43bc828ca93f0d0c0b3814ea93b06840f087bb0f721eac8b280b3015a103c004814aa9370cb41775499830a027aa4bc17321b552561748236a92709bc1068236a923032409680fea91f05940a5548da32a0262a45c2a3016152262d685a50d7d4e66029844505464e6422a4e27817246a40cf82a11c4d521e9df8f1ca90b207c40c886110221494290819f090e02fc1fb82a10b7619aaa41c1eb10dd52062a5947f88821152a3ec443088244629c3c41f270d51ee19780f5027d51e61239474a8ef013c174823d005e0b4c70fc20d1c3d51d62c285c0a8e70e0c39f547188861152a37c4590a5e3ef2a36c68f08661172a35c4330e6e15dc0c4865b0a1a16b42d28878a8d316a421d829321d9519e11d8239041e0bac35f441b8116185c1a1841b0fea06b43bc814f001e4caaa32c43b052a0292a31c05d26064b02a30c4cb02b6052aa2fc16f01354c8e8b09197029a4c8c143545d8c2e1154979862ea68b132440891650a9e49040d380512689516e21b84290c6e143aa2cc3c5287d515e231945582321252a29c5a90ca9499e03e83f30222499a862c4e9218a20baa28c6d908fd513e0da886ea89b05c49ead3d50131512e21a91eea4d301ac93454499c421e1aa23c10d0a7d2fe65fc84b70962300a5fccbf7097a2fe2a22c1631c41510e9b98454a88300bc00e80fe8557013c155823e976f2edc25d8baaa87f15b40f2543d9bfa50ee2039108a8730f74217543780d20fcaa1ac11125c150ce18682fd028150c62228454a57b005c95e542f942a12cc507542d809e03fca15c02f047950a695e807aa84f04944f851b58d521a848da542593c6281406b8a0aa84706a475754218bf20fd2a0fc439030e0292a0ec4f90db21ce25cdc533172b0ed43aa4b919dfa3cbc2ca8f2c961f10e40c880a681e703cc0728034961b125424e4b0b961a2e445858357161d2e46586835906ba2e425c7c5c70d020ac4034849507ed2c365868b8f06c62e525c9d41d174a2e4c1ab8b9aa83b50745ca835f172150761ad8365171d506e203840121ed4fee07a93faa833100487e5417821e042c01a5415888a02c2a09cd4108123152a08c67507e9503e64c80531895503611386e2a81716547494e21a2c245942278e20a8130b64762540784ce09946d554058b4221e28a3d1df100a1e540019146a807045401a54018b9a0fda9ffc1ad0f1a026a9fec4290dde1bb434353fb8dc20bd257dca4f149a129c52b4af980a602b257acafb27f62bd425e8af8a7f7130c25f8c2a95f7129425584ad15f54fe622280b2a7ef016c22580b4a7eb1bbc376867ea7e7058c04c53f180d60fd29f7c04f01f14fb606480f8a7d7057c8674e0187fe10142058e00a7d3165467653e7818620129f2c0c302be201261dc2c526c23a12402d1df0953457c421449d893a201461d84a90946306a61dcc11096a30aa402c4bb100a12bc6074b81995e3a146aa4b7596ea2e042f68c3a96eb17bc2f48b74a7c743fc2018dfca7c311d49eb53df8c26110c3f953dd833e121c29353db95da052a9ecc04500f94f5e0bb8f1d27ab4654273451180c60fca285c50b083e14429e9c3b105654f4621a80a0a0c30a8c16287db0fb21f348b2906126794f3e16287db0fb21e248b28097000202b2997c2a7265d4f360ab8098a797095c15c83b10766150208bc117021a01f28bbc07d00fe09348bb53c98e8a14929e3c7b10ef20a2a9e2c09b0f22218a941d2830135409626590249f7311d47dc53c38e8a2ce29e0c43b23854efe92c8454a77b04d49ddc2e301f14ee63c7879b012e0004057532b8c2e0a323cfc12302aa030c06e879f22ca458499553b7846e08ec2fe88668cbb1d543a782fd0d461bea32ac655084219729dac67504b2174a9d9c52f1cc61ad471853b1806a4a1412983168e171c2c386842ea75f005c012823ea75b0abc0d990e2a7570a9414553a980c649e29d3c439030e14229b5c0410b2a4daa9d2c4310aee117a9d1c0692351))) (q (ReplayFast.packedGroup 6 0xa8c9e58e95008a10d4050915929c6298416282b50cea1f648b29127296d4f2e85482a3141a410c1e294ab279d2cce20f845a941b50ec9e5868d013a37f450691170aea421c22d9111086a3a545998083223646c4379855f155d4f2ea1d93cb210e157c88854cf8da616caa5ad4b522354f2e04e8dfd141a445c8dc8f2f223e0a9ca1d857514ce421c22d9111083e4f2ca6781311f2a536e23e84751531533e4fa807d0972011c23e8a98941b28342268447223e536c87f4a0da87602746fe9087222213242a48a0d00c6533c1f983f51e5e121c2dd94db223e0a9c3a28e258cd6389429054db813a37f403194cf1e5e0fd4a1d868d0cea446c37994ed29b629b2a76ce5d2362020a506d43b210e444426485490a2643fc2448a0d1e5e016ca769187223e1a341ff911aa9db1224a1d8799106a14841ff911b0d1a1d1488f54eb8f3a20ea506d43b013a37f402e80b9035e3fbc24c8aa303d6512c50681651d294fde0d4884322be4fdaa74c4cb0686527c3ff93aaa9b30ce418b52d3813a37f4a1d92ff055e017405c80bb1a8e3524a258045294a5364994811725a5538e1c083cea9b3011405d805d236e432c0c2807b04ea0a62a1dd1090d2a02746fe943b0d31535e2a88454a98f02cca54d3610589528e1e087250ed950ee9d494c6a86301241708275046d4f8e0229498a34b0b0c19182c49ff7064456c4eaf84121d1a04ec09d2875360e39a86be814b133c6c1409d813a10c405283c51ff6410a052d0a91d5e535a04eceaf013a435ca1d83c10149076603482a12351027604e8e95222207647ca8f1d0f0e45948d28f2f1ed6447c205911b0d1a44242228563290d4e6626a853ca34b528ca18911f1fde027474a8f1d0f0e458481284cb033e02e404e8e9500d243fc1eb8449234a42a20ecc09d1d2a4444043939925561e3c3c3877922ca076412f826b04ca446c83e82e9009e42a47f784cb27c63cbca18911f0e8e186c00982070fe608f422485f121fe523e03483f4a8631a34a1d53e380a6522c42584452862447a0ecc09d1d2a4aac3c587850f0e458475782c3058e0a84854829b27c60a8c174804f1e5e01a405f819f1fde00e4265948f0182002403a811f01f203fc0a9818108de410c0ec93d4a7334e64a5490a927c743fc1fe91091d5e01c416182a5223e4f8c346911aa9534e6475790a905860a8415193a31e5d4e66132907d05d2013c9cc90a8a8631a348845399813a3a5401c80970f1e1de412f826b046e446c10380250e8e447c346927929524422965c06900693abe3ed8789013a4aac74a4d838ae2150204ec09d1fdd217e7b582a729cd0276a1d809d1e5e3abc86b8d831f2a217c821815f086a4e64a1192caa733030c3ca87ab10864b2e62f911690bf057c0d083bf0246217a6c1ceaf259644449cc94e520860f3c6c15423889e508a9ccc09d1e5e4e640299109088a50c29ccc071287a4b2c888804b1d5e435c04e8f2f2732410c0bf93d0a7331e643de81a10ace525a965c04b1d5e435c04e8f2f031a4b2c82181a1077e05649cc879b0f3249d43de82c700e6076a9ccc1a129c54b2e757809d1e5e014c9e89109088a4e647b580af223e067c0d492cb222d4e6675790d7013a3cbc3cd927521520a8c9404eaf813a3cbc0299399222210e40c88eaf15b241f413294d921520a8ca4594e7a6c20b0aa6cc439088a3fec8844ad9809a2b62757d39922220274797904303420f141448f950246055442fc85f03b649cc75754a785460b0aa18d48b21514e6604e8f2f294e50c40b08f9500964f448848563013a4e647975431a9b2410c04e8f2f294e50c40d491170abe539c9ccd109273242a2a73c575141d50c6a6c9043013a3cbca71879528621eac2b1902522123e54a72c4352389538e02994db015950c63ca91650f5620648128f95238a10d4a189108a9b30274797815b0ace0f14a6d949ca95b159422a54a780a6054c0c2818b20863e540d094a70076048c06187ad035a4b343c2879910be01d415e80ac813b3fbc04e843528750296a6b90a8813b52b404e90d703220294a58c04d051e028a04ed4b1208652b404e807106aa0efca6c911105123e54091924929bf04ec4f754d9a962410c1df94ad02a642a4a1d94d70fb61f643d59322a96352b40a9818702fe06148888f951fde435c26580c321520d0ca4f87b110062162a56d4ad208652c4a6c532389960d0ca4f800f264552c604e8577287552b6a5894aca9bb109c34354ada9b210e40e4807120fa099405091c3002e3e54091813b0802102ca5689e6a9b30294a58c04d27a250ea68dc3bf02e6346a56cc28f014d20761db8398813b42a456c8435083e52c4026808f013a027c40e90d7030a062c8218fef1f2a53640cf81a529ba445aa6cc439222210d4884856529b24ac481254dd87721a5240ed4b1009a2b6421a9109013a027c21c9111149e1594821817f103a3e5204ec439222210d4884841f051e027486b8fef0686059c5038a0f162a16e42a583ad0a82445a42cc3c110b14eae30d93aaa9af0b1c162826b054a446c346911e903b054c7f784cb01860d0c0a781ad103a52041fe9117289e43faa58c0a508722b6622d943a906f0ce413e40a595b2410c88894b1221210d422d94dd0a8e01a49d1886f07ea0fcc150819f0cea121c298911f222e11342648523106e) (q (ReplayFast.packedGroup 6 0x581604584cb2bc9580e37886ed0a85580611380fc9edf0a9430d82091edd57fe1fa886f0b9606cc0d7914190564502407c80f10b546ce18b82412366181aafec72902ce13a2afdd50f05e61b6c28555f981220f749d1886f036649949d882592bef277c1fb529f809204dc94f55f5849a09faaf9c3a5079957c61d282b2abdf118c71880f8aacf0564ab392b12b4d57b63a392f522a157ae01793eeabd3184c22487f2abcf184c224880eab270494ac955e58e524e22af1c7bd0fb957861d48754a647059c99155df8e2e0d42aeec5cf07ed559e1a19566850b277c08080fb065e0a12aedc8712b0957661df9150abaf0a945e455d584be08f2ae9c15903c956de02695b68edb0f143a2876caba3184c31855cf85422f2278cc72902e63c62ae6c7490e35572e11e802f0201454615282c48b7f16148a885beab5704d4ad555c9870e08f299bc30d266d571e4268005232e4cf2ae2c3a707020f2aae1c2a514d54f1e9e38148ab830b3c169823cab7f0c0413f55b7851e56daadec00328c156ee0c88298ab734aa416155b78316027aadac2cf05a61aa435d85af047956ce023812d019203eaad8c27504de0c5aad7c4892b1956b60868316ab570b949f755a9875a0e4aad3c1a52b4156960c78508ab47185c7e0441b8996059c20d535b97724d6c1fa55858c365612ac8c04904ea5642ad0c15921b5567e1578ea89ff305547fc559b8996566a9c4c6132711567600780deab37056c2735599855e06ec05f5597878a156c0f0424184e20902acad4ad1d922062ac9c16b03c9474e2e491d2ab230b9411b558f82b20d0c9d587ff2acd56360d284cd0a45562e91d87da97930efc0ac8343058a53c43ec47f9877e0d0c5e447778ff21ddaac4c06907ea172c43993d2aad3022cab4558785d204f29e9c86f27a64e8aac2c2a50ccd560e1d383caab03017402292bb022e4bfaabfc3c5058d55f6409884c9f7705bc0f04f53812201740249284900f201c7a9816902ee3eea7a9c8071ea63d72abdc2cf05a608faabcc16f02f641420dcc065037155de265816509d155d620f84290cb155ce37786f100d20fda818c4370caa516c32d4f61a06205ec0bb8f60a06340c40ba8f68aae3118c23d556f9c621af4865556d82622caaab5c6ef07ed21961ee805d01224a14432519b886e466a872c17121c955a626687f2aacf13340d2814caacb0b3c1688396aac7044c08693eea8ff1564a3f5561883e557e214865aaabb06d4871555b85c208e287ad26521e955663788119062d555e35186b30b694de63779378aaab060409981faaaa710dc39b818924b5554640988189bdf11346f7554f825a2caaaa6c745158953de086813ca98b0ba411c448f822a123aa4fc167298949360aa924ca59b056c96652e782b64b9a1dcc09107713b560458ed49d93022c76452c390de4b0a751c4451d454ace15492b2a3c713348f1528f810e4a3aa2fc4cb293d105672b94f68027004c20a54198072517a9dec40b28311e7e01d879ea18f011c9de406b80d6431aa9cc43b2a7152460239490a9270124a4954798bc251e241ec5e110794e0e21c93829ff710e47fd530386fa4c0aa82c37f2a094fee19793faaa97044489149df8de2277aaa4c85b0cd1551e30d828caa8b2b2454a87671595485e21b9216a2db01248b65543874a0ae2aa0c04904f216a434793930102183c2b88e31067a1a9c37d553f84f2020aa9ec4c90a4552fe4088524891f044424794beaa7704cc07c42cd859a0b2c873521ba43619fa2c3c5870bea390aa4ac04f29291e962b18454802b1e9400a5539852a028aa9bc0090f761e8406e55358aaa12242238522aa674b049e992feaa6316a411d552f867a1beaa96c1b3105537160238dc4900b0a9c4025267808a018c933552b8ad61152a94c81922ca206c3e682a32a4f4d74a4555258f8a1f3aa91c0e3006913c6278842eaa43014c920551f885e3ede1ef8fb6aa3b4cdc0e0533582aa4cd2a8dc2930cb55466091924382aa490aa8bc6d30ded54561eb84c9088e1fca9a2c44f268947ee02580a68f031e048b287830f9a47ea8b4c2a322d1544e0b49324aa2315c422c53f783de01f2819c2a727ed3ece21d80a69f133e249e84f2187ba01b4790467b8cf610ba1f2cfb3035240ca090c3e50241543e37080f5262d231621588c503da1502a86c119038d542e8ad8098aa131b2416e55078c0646c2a82c32b2a071b6c1784ee5866e45f2767c0911dca3b9c1a18eceaa0304340de54ff8d9e1bdaa7ec3b30ea953ee1c994f987560d4aa7bc02b0032040c8d8823c8ef7010c3bd54f582b65272a79c1a911e953c68cb916105160a1c20c800f029d4ace22892b31e9552f622894bca9df4dcc8ef54b787664e52994c32d0dbe08b417a47f1a652052a02cc05700b21fc2755c78722ca1e3c3bc8eaaa8770cc417953cb86621b541785329881e02ba981c6e101ee481290bc7370cb137b61ee83df2869283619b921690d30cd40f98dec813b351c6a4809d1bfa28349e58f2f00ba4b0497f8869022f0ec403e807f022e4c0c09a824d062d21a64348e95013a37f49e58f2f25fe0a845069043078a00dc0238f9502d24b4e162919d013521a604e8dfd27963cbc97f92c1076201745068d471a920114969869126524a2c08b8868a797283482183c5287602746fe80a92152) (ReplayFast.packedGroup 6 0x9e42d75595808a023c17d82d1059e0174943928523de028c44f889b25765714451835719da52c46894b47ae9e5654183830506123374baa8c9f05620a8cb999757052a06f45a3575799ba0c1417d83cb1a260efc530575599ba0114047830505f6017494295390796344c1df88a2ab2b084cba79741008a33746a38d250c2e10fcbaa8c9f00ba4a1c8f780a305324aec0c8819f1986565469a575584120a8cb99805b1fbd5d3e62a974f19da5d3c17d830704fa099466e82fb06120504566575384ca33b2ba8c30505f60b4416783d1071d5d3e18282fb2e9e0f2c1688cdd1a260efc53f8cff0686330aba7c04d059e0b4c1478237047e0c1c17d82830c0217fc18495b702722b0426189f697134574ad14b29835a4092566c12913cd074e1518b8883972b340e981cb16512b3657481cf15995d3616882cf2e9729d453f835f15255d269b08c8cae8f0a8c5185745883213aaba0c08f2e815d0e0b78098ae830114597573f903251c2b9ec3f919115cc60c79730ae77186c435573987f234929acd3590f0d5cde1fc8cf2ae6b101465657338342330ab98c7372ac95cbe21b92a2ae5b0b641a18a729f5f3ebcb95c3fd1a495ca62038c54ae4f12e427357258d7a0c24b91c495286d5c862038c5a9f5f0fe462d4c43880e310a597c2d305aa0f747d74b21965e0d7c590571f828203e27d9c2951f655c7606192ccae37064439b82952ac95c668b0945ea35b10dc8d687310ca95c5e2d3919aae2b506c6f95707880e5c1ab86c1572e1956560ad9594ae271d1473857118de61dc2b87c7b903b95c368b0961700224ba2b4ad1612d2a527ab85c34321415c26878850e8b17162c2e95707880a37eab82c40b220d50162d39404a92b055c7f4487d90fa5252b81c4011b4d57ee19795faae0310046c64525834a4cd42668524adff374c1fe9074adfb1d1474856fb901620d429055478686551a750c4cb02b63a82b53c7232d4d1dee046877aadf305e439484ecadef1c4431556f588ea27c2b79c4011b855bc62008df4addf1f34002933caddb46bcb4256e3adc64cd2640c1771e3a32043c6452788921d142a984890a4d5bae020809aadd30fe485056e78ffe3b1ab72c19f1d6d5b8eac6883b8f6620eab70c07b05fe53dab6fc3ff220d2eee2ca8bbaadbb1014b6dc3f921f95b661ff9038adaf3a4c1ff8e8aadab3e4c1ff8f8aada7248c10a892eada343541ff90ccad9f044424c56cdad923a32b65c3f91fc95b261fc8e8aaa8f0824aa356c78f12206ca9554a1899a057c1a182090c36528476356c587f240e2b61d6c11c76010c73456c1808200fc7b941498ffe0522640d1931f7131e663c8c77062d31fe6408c7f062d14963d588330a49127619b849cad7f0bbc0414e659d0e056473256bd82ae402ab5dc1950731553e0d795f89b0b36046c283169eab3d540b1817b1eb94c7eaa7931ead7304340e04d838e5e360ab5bc6eb0dde1a843569666ad6b159c89651e78d56479ab59c6a50c555ac69df8096ad5f0cd409e56ad88ee032c07d56ab99ae05c467b451f886e147ab54c149029a003c20c828cad4f0f0c1b656a5870e03fab51c2ff027d2bb60d08aed28c15a8626584eaad3f0c4417f813c9e6b3d349d48f34ad3b4ec412b8316ad370594710569586865a52b4cc8f91dca0812b4bc6cf0e795a5620784112d27053c007828cad23011cad9810105aa0c5ab47c7251eb15a36214850ead17110c7a6568985423f021f5c57107d55a1e26a854488db4e1c23656858e6e10dc32d56838d5e11ea9e4c451099a06a49e450318e6e40c2963c04700fe4b1c041568182061bec368823cacff0ea4341562b85aa58aab3ec2cf05a608dab3dd17d0df61b4c287551188625442b10c2cf2c4159e68fe809aacef019c8e956758e86301c3b08763155d59ce26c842eace30624b2e566f8e465742b36c1ef08c133562e38fbd27e219fc90d84950d6a1d4a669ccd319aa0c5a90ac395242a0e3ab35c7212ba159a60c48392accf16dc3055665a32613aab31c06307ed598635a873898df1d14a5e4c6b98de31ac18b565fa4d212441fb565d8aee10c4286565b80c601eab28c2e92ca15966017801d0201595e3908ac2acab4cb46f75653883e1172b28d5eb2929593e081823ca5071c8c0ba9282ac9b0aa4435c86b012d592e2488316aa4f025c3c787870ef24594a9351d582624752b24c343217b058ca7890bcac8f16ac2d186beac8b05c4750559782ae0694acb4ea18e423a82b21c047022f017497f811725814c2e21885712615590616b8236a8ef0604a3b56358ae658d2afcc05d253e01248dc83dd2ae63d4cafc55af8aaa56bab1fc15703b958f615091a2ac7701748b65639868653c2b1bc05d253e46da813c343204d0dde06481c0869b0e8c1bb834cac6b060c285563382ee1c849415569888e55a29ffc15727fe589ab18c3c503c958be1f0820f006958b62ad83c503c558ae16780feac530b8418b562782ae4ba2b12c6d70b6d588e221960aa4b349649c6562186560c5aa4cc04d2931587e03483f52c3b4e8c12c93d2ac370b8c07e56198e3a475ab0bc44d2ad15856093816101b9584e065847aac2315cc26790deac1f0d0c9d54d5d836a35746ad9264ac1b06d405f560b8c26199a319d2890c6558265798352ac0f067c437541f8532507aa4cc28f2931))))) (q (q (q (ReplayFast.packedGroup 6 0x38a2bdbc05d05615ed622594e7a9ce02c2a68c55529a14a360b6928ca2bf06a4812915f269d5ece0fa807caf6313249f0458b8cf209642c557af877e531abd6c16923fe0252b8cd71910495eae1e181e4af5355d428655278546549abd3c68b27215e9614a8b0e95db1eac8b28aecaf4745948c3458780c60fd42c3807ea99b0a94a6694c0ab4b15c4ad257a18c8a1172bcfc18b23855e763098dc8af3715a422a57998aca52b440d92eb24763c62bcbc0452a715916a60878f0f1a49848c987a908325912bcac2a30f52562ca655793878a4182a08d3a328221172bc8c86f08b614c4a1b54f18ae2133c39b818f0a191fae1e78a488f6b017405f436b868653c43fe836a85bb06849a7417d85ba05f43da87ea8f9317f437c426d85921f24136578f8bee1bdc37f86a505fe174abc6c5fd1cad5a0e3509682af171af4354847aaf1343448668e7f1fb2425c78a816522755e1e23a90d0af0b013c174823e821f043408780b8af071d645495781acea2acabbfc6230b215a8e18896a2aefb46a41d880b8aef70124a1457798a5610babbbc17f23dd5dd60b2809a88d3159cb18411588d204540665693a22e43fc2449693080237f4098808313e609ec25c84c3152e2a9cbb9c6d30df55a4e87f84990236383c3eac4011bf91ece3d987d52d255dc60e98d2caedf108420f83a92edb0e8c38d576b8e720e42bb4c05d060e0c14b9dc2b323515ca63d5814a8797012c144817f2ec502f66a38cff03a60f2c6429729017a01748dc8e0f1a76330c65b8eb714bf067c96040bd87963214b948307060a327c15882a3112602f46a083fb252634946768049165d02f618383050562327c151889305a2297c1678a5d088a0f2c64297292e76349489d912706ba1e546898789271a02f2b9dd3a9165e352c01b973aaecf16ecac243cb83a610ec8df9739238a33b46898cb70796330abb2c18523d55d8e35486bd059e0b54bb0c47b02015d7e0028746a317011c8c5575d8df6181abadc2d3059e013c11e575988764712ba8c2d3059e01341498236ae730614a3252cb81220b4c16a83dd25955cb63108437271d58ae098962aae4302a4151876f27523412b63c27f00f558f61518d0c94f32a0c53c835f1561565644e889906ae2282659d257013232cc0a9918a995b32b41fd8ca49feb0994b1e4d198e8e0a9464bd2f505850f2e16882cf2e59074e1e58d4703a60b4c1678c971fea33b47a9804907ba3494aca878f24c2346413c823d0b2645cc67f559599ba56549e68cc29feb56540e980911f5e0f7403493a307ea4a1415085bb006e025c3c788612c46352c4399412992f0fe464b81d31fea4e8cb904ff5ab2a3fd467f861726d635049d497389feb565466e8cc302ae352c8a28cfe992f56549c6878f0ef20a84ad18cfe83a7074c183830505f60c2464b8ff518ea0a8c63f4ff5aea25b1c7fa975787f232927fac405080e3fd2ba8c76f192d5b1e64b82a3088a3364b638c9705463364b9bd3cd198154a640d88190f1245947514ff5995a4ea46224cbf98ea068463b4c97997e325c183830505620bec1e88cc7878a298264bc7d922ca1f6c3c481d318f63a8c64b4cbf860e0c141588a6b06120b14161825f198e3fd40de8cbe9feb114c1e5869903a60c1c18282b1148a0a6c16982cf18f6339c64b8cd90c2e11143b5886b14da00dc2fe823c998f0f2c1e28ce7192e33643fcc4452a5211523b7c76f0ff132fe16281d514391dbe15282a719350f2e1e5878910361dbc66e8cc72a550f2eaca83cb19ba02649c6815302ae32fcba84cc78886352a63ccd75054a34223b7c76f060a0bec1e882d1059e0f2c39b839302a6565404c878910361e343de878f24ea31e466e856f078a115416381e103ca111412f819f023e01cc871808318891dbe3b78689080a5cda3b7cff519ba331c3108c790d061a043a185c70ede5cdaba7c53b07e51dbe3c7883124ea15bc1e2876f0bde0b1a7faccdd2b2a331c3c4881b2a5610fc222878d0f7a31e46a88ff519495cde66e9595198e1e2440d952b088a1e343de8c791ada32b47fac56f078a05c47fa90e2ae67055c89d571b85a60b54b55c07900ee00d2663d5952d560f2a63cc3cb19ba074c183830505f60c241508cc70e3a1cdc2b794cb0fb649d4975881f2e36323ca56840f09d2056c63c571b99ba0a84a6587db0f120f2c66387372d5702649c681532d560a44ba84cc7998e56560e98c84998f0f2c66e82d1059e331c04c938d02a6055c1cb8cbf852232fa663ccc707960a8416882cf0f1e49d416282c3076e0e441488d4104ce33b26a9cd5304ce33ca68cc3fb1a81331e1e583050bb60a8466e82fb05a20b3c1e8839302a6331ca668098998f0c1c18282b30562074c64888732e7902f61678faf017a33b23fcccb10546343a1e5ccdd1a260efc3fc830505f60f2cba68649151d2d1e32489888ff3344c66e830505f60f2c1df8a48817b0a442d480bc83a733fc66e974f168e5654ba080450ff210ec0e982952e36029c0c58d25193e330c69a8cb7087e016cb8e41d38ff20c14ba78b472b2a0bec1e58307060a0ac46768d13193e0a4c1df81d28ff35d3c5a395952e820c1417d97372eaa0f2c3fc843f1a26327c1df82a32e66531a3fcc307060a0ac41688ca51a320a8c3fc8cc6aeab011435d86a905a60b3c147823f046e) (ReplayFast.packedGroup 6 0x4992404d2c100ba4fda272c131030207ea15dcbeb09ca2fe422b82bb086210d4a7685751012033c23e8afd15ee0ffc7494afd88ea2db257bcaf707fe05dc8874af7966230940fa84c315e12026a768af7091244544048f9095ef53b457b83ff1f252bde707805f093204c457e84c315ed20263798afc89cb2fac2ba8547057610cc218843509ca3a5488891172f625a4c7ca44e597f22fac22b8575057610cc218843509ca4434244880917663e3a404c43105762fac22b84e5086a2fe42ba910d0912033c23e8a9b05422a9406796cf0932124c04183010d4e097c13c82f51882036453d44e597f22fac22b85750a8e0aec21a8421183211d427281770e4213b6276882f0f223c72272ce910e421324223848909ca209440488112a7a14840cf87432dfa4b0474b97b91dea19fa60ccbf917d6115c2ba82bb086610d460c8e911c7612245d94c1997d615d41508c191f2204c4041825f04f2468c83c4c1997f22fac22b857505760a842448c191836020cb678aa49837097c13c91a31ee530665f584570aea0aec2198435176704c404182791c1e017c24c8023008e04c45d98af7053e130c0c08afd020603e25fccbeb08ae15d415d8431086a0a8474590f921f62fe46408f8b0262020c12f8279234641ca5fcd0f929da43f43798afd08fa3e2c23a8c2495fb04c47078afd00be12b424c8c2c97d72c2c2304b9382f65baa5a9c5bd0c2611243334b0b96a62e4c12f8431026211f409782bb086a107c1508b0b074a0ec41d982010a82054c24c8beb2a0e30425f5d19f17812c2e5c9813116a6108c20e971b049a432c218847d0dd61bc460886af0d4204bc09b91e700ee2c2c219873917f22fac15892c1019a0d4c0f381ed04520e525fcc355078257cc5fc4bebaf0e32d25a9c2bb16a62c2c0248431172604c423e812f083e01fc02e82b529da30641d890df09322faa60cc0612f6d3056ae4823a97d73044258849f096e30aa5a9cb0b2c761a3415a4b0b972604dc15d8433083e49bc5a98b0b0d1a305437d8beb1c8a599a5f5c6b90d662faa60ac6a70d462faea1a8c0f0a792c2e15d8b5323722e4c09b812f026210c421a82a116162f045f5847520ee304e949910e97d73e4c9498f72961710c423e8433086a107c5f592e10d4e1ad417a8739181e15041d881e703da0a6c1a9839916165e22607c67707661d425f5ce5d18212d4e9378431172604c423e82bb086610d404e8b531cce050cb6a8bab08ea2fac88a90790b2a30825f5c4750a92320460b940b1cd12eae87c8b6d87fe443a5a9cb93026210c421a8b5317822d4c3468b93026210d4b618433013a0aec21882a116da4b045d58beb1e523e3c7f491e322192fae23a92349757026c3c787870f1a21848b29193175611d48e68f911f2e11443a2887a975743e47428f2896db1a345c98b6d05762e4c09781370d1a49bc21996b707622eac0f68499086204c421a860b23ca303c5f5829f15f52eae72282590d760c5a5b6c137020623e437d86a303da079c1d8819f026210cc21a829b17d60d4c58597ba96a71a34a7e926f08662e4c09782bb093210c4098847d086a30442fb85fd020623e45b68b5303da2eac5f5c433086a0ad414d92c103ce0e625d5c29f17d62eaa608cc1b094a12f46084c0f8dae47e42db4beb894a2ea25b6cc131832305c60f8b6d17d6303c1f482150a3a4212609c4a5182a1d6c6094b5396aa12945a9401d804a007403f4c2196de179c610526f972604dc09882bb086610c421a841f0542097c03b824d2bea1a345de82b9074a0ec41d982010a82054c04e8c41233e3a5c7488e291d1638ec22486130a92132404483d70e4211d49be51cd9e563ee47624c41a33e3a3a60dcc0f0956306a5ded77d05652e4e15d8083049a0eac5c986030d1a0ae48dc92c1035e126457a4ba1ad065e2cad84b9385760eac5c98bbd060212648dc8ba097833a3c23a8e3a97432e840414bbd8de2020cafa804900fa017c6f186bd25c12e8612683ab05612e4e041950715e90eae1d283b104050b46aa291cd05a20eaa15dd29700c60fcc2198431083a108c15d916d0092437403e807f250e04bc93783a507620ecc5c9857508ae277c71882290d4e1ad439c8ba09727107c2308541276a2d3635c8e3085770aec21a843305350b463b082d087571d6460542d18ece310215dcb93252e2d3415d830d05fa0e941d883ab05a207d4230867505690b4603183f31c2610cc2188435040615d424a819b0d4e1ad417a976a85772d345c9929704b20b440f582ba85a32d345c984311c2611f494b82d101062f0422b956f29da2ef2ab7c2590b8e0ae25decbbd096e130c56f514f86121af424a4bc188c246ac2fc95f485a34a5c12c86ef00c60fcc7098431086a107c09781f5229e432cab784610a820b3c168939f0722066a5a6cb93252e0964377806307e6384c5a6819f17825ef4ab7857505770aec23057bd80c6020c0fd8333057249e413f5215866657ca5e0c43108660e941d992150402115c39f8ba197422efc3ae8bc0a42b0bf41e383ab24292d365c9929704b20ad491b867516992e4e94b82590dde018c1f98e13086610c421a91b925825df40d78495033e57e435386b50d721af418b90cb010620ac199832d276a118439c948305360d4c5c983932f7739fc7ec8f831d6e434abdcce8b00b6)) (q (ReplayFast.packedGroup 6 0x2dca127c24f09c707e41e744e18876194a127c24f079d0d862a8927e85df152c3fc424fafca0e9cbf18c392a1e093c908841302a657ec7c382ef16ee1fb48f591a7009a028404f841d0446438c01a805106c1104e0a997d52a450d8628c836109c613842098f1a89c74fac7fe44e18a32138480490051fa6155c3fc44e18a32107c0af90d3239a155c51243619f023d747d08fa91d963eb426684451f49093e8f88c392fc65f9418783a7049e040ca8784e3118a150c6f685190a3e145c1b084e10e1647d2270ca9f09662b1a1b0c4e106c22a042598a8689c313847ee8765028a2a1a28fc103155e2acc2a084d723ea1d645584519883e1502271c15309c6434c28f93c129ca1cfc9388a8306c22ac2271c5151c621a9c35a873d0a322a0c54c8a251562051427183611fb9146628b8519159212cc5504517944212cc51445159f7e145c51685151445147e42790d2849f040c0a9950f065e0b3c28586db2a064b3c1278223041e21e428f85909557434c2ab90ce849f054ca8792cf0a16438c36d8289020604c4127851f053a164639d86b51c622bea28bc5170a322aaa127c32f02a6543c28595030db65f5c9c2828902060b3c215841f0e1a134443c824f0e7652242c8806f0b8a173422d82830d2e2dd4aba57e5865e0f32bf1c32f2be55f8605c82b0afbf07b41d381c0afbb0e9412b962096ef0cbc0718b76abbb1d6459c4eb180da5772743c765168139467288e8702ce3ac2bedc20d04755f5e20e84250a111fb63f697d69f0f023c3f68f871fba0574741564d88a2184cb2657d987fa4332bebd0d11cfe05dc7c1568d88425a327f0d707220d3efe5598aa30a3a2892732cfbf1cca39427dfd7d71fc205bc7df57d782c6055c81a55759fda43540b18e92a71716a430747afa7161ebc86b538b8e4a1c8c8884f559bf643f41fe9106926f1964aba938a91b7236c49b4c398dda0ea4b104b7d8bca2aea3f6cb7d0fda38d40b38e3e8fdb057c3f64b7d82ea3d525bbc2f30d4e03325b9cb730bbe17b42f48b7c96e72dcc2f185e716ed2dce5b985ef18715f5627184e1153116fe33185be986f1d1461b57d380ce02e226ed523141e13745055523942e2a7c26f8ab0954b2a6c55284a11581093e07895228497093c1255615807611d4b0a51a7809a4f4241dc48710752e660418afd1732469ab87c1a11c425c3abe8c63f0e7d5f3e314842eaf9b157c3909576af971c847ac5537834e4a84a9b94d0a82301a4a0852c38ae2133c0da95112aba0294961939f26155f2690d9394af8f1bdc72b86cf0ca55f160d38c1aa9b3017405d807d00fe5df408794d8af87433c86a83fb21995f0611395c4af7f285425b8a0a8497092c01a57bd89f211f2bddc7110e9d40c60c79030a31b02448c657b78b76523a9c2c42127095ec643780b900ca1262ab4c3372cf5384601e80749baf3844ab48dd69c23099c1328e10af131654887577f8d1e1172bb5caf3117d5d9e86a973fa14e0d0c7f64ee7a0de3f141a19066980b3b9c82042118b1208425f6cbed06ae3012b93c53126395c6e35c86b309b159ceb3288528b1f00cc10886b90d66163cb3957178d721a9423d52f9a5f246a2806c1a703424032773d71720850f961f28ee6ae2f165480a56fda77a37eab75c9df006a0fbc08d8498828301c40a056c38bda5ade10a907aa3f7062c8fd56a386160bf413e569385324562b3bc7b310ad599e3d9882eaa3f1cac31b87312a3d57a62ba81b50372438c22f95c92bd24b829efd3df2e7d54f61d383cc9077409441d953cac5710d462f5611824a490a8fdc43b052a47eaaf4c6b509aa303c2a055c98a7e150c26b8c0eab8b0cb4a8154e1a9c255be132956984d641eaa70cdf104ce3742a6dc17102d23e1a138c2712ced3d7e3468f5ea8d70f5cab451d384e2474aa33c1e92b8921ee228887a8f6f16943db47c9866e1f22a1fc0472c551fee26a87faa7ef06dcb0853d58da655c25b6c11916d9338e0e98ce29acb02f46b24e27889a389a712c44d1c4919962268664a6b70a44a355353ab82519a9a0c04f26a549f6388842e97ab2f54a7e8c34906f5a8c41b526f8ac24f528fcd297086a011422e85f91de13c0e2ae8f02a3cf1334a7051a781062bf48d3822701f1371e05d93ad21e92a7621a944b153a40b404297771fb23e0c23e97871b8e15d40f590d3258228840d48f149b8f10d454e902d2eee3e0c04290d123f2152462f90d2953b512c0a981c9008a371c7c19267024a433497891e71e2a016c95090d30ae2434423e978713e22a74a3690d70e7e1c8454f4a9da1aa39743798a9ca3f3136ca6d4dc79b8e4bc28f3c1c91a26345c08b4dc7a94a512c21a81c9008a023c6898d17022e117478a91e7219a0f7403192971de201f42fc825101c204d46e351e7a896063486885611fb2054c0d0934f0f321ef40ee944b1fb2054c0c690d10996464c2a39726a3c7018c9ad51cd833e06a42a090d2a2d3184c2268666a10b0f5caf44fc387f2433277ac001000a45a26b4c05d24fa46da65ad767291d3106031916c95db206c5768818985b1684b8b47b7841e1734bbf41ab8f6e06aa615d21b0561309633f921b1b7530861539292983f1a349d24c1b88a24d0260cc3c5025250fa5fccd690f312fae2a3845a97670fc49f890f096db14c48784afd80363f0a57bc2cf065a) (q (ReplayFast.packedGroup 6 0x290452c827f0456147a370c6b70d520c1417d82cf05aa011ca1f813108de03e40a9818303021ce41e686e118721ab46414c39a33e0264151878d198234248c987212d412e066498d7d195e58f49498cf91872339c621825f05861f6c3ec878922ca495c5c08e131979310e02495b4987358f41e293cf0342334249bc68b115a084449b8c931afa29bc657963d24f52ec68b9884d10ae45948cb8791172f3bd404b4937993e3154029893719224aac3c7878724c22e5c30b8d0a972f45848b286310e3a24dc3d487231ada347c2188ccf284635e42b884cf0a1a06240c78ce5249a32ea49bcc85126e49ea456c8ad0d162e5a201c4031a9d2ebe3ed8ba98f9a3f025cbc62d171302f46964b7d8c5a02f416982cf04be099c67a8049240608da53ed4131a5922b6108830705f629f445682832b6a28ac14d8a2e915b1aec108830714fa4b2c2ea86a90b5e0bec37c809100ba4a1445788ad116e17746a04a7d8d52084435d85af1a8e0c1c17d82cf14fa012413f829b145e294452393e92d6d29f600b8a7d16912d869f4829b16c129f617d830704220a0c35486bb0b5e1be48d4867516be09ac53e4b5f947e28ec2ee8a38969308446a04b3f84be56d2544c5e313852a0eba08cac94fb0bec183830904220c1463586bb0d5216bc5b985170cea4e8a537c0bd18ba1a2c6384a2baade0c1c18282fb061231ac1338c4a8e071aec35497510b69093e02695c084231a243468d6504221c0c515824f080e15a462287f9189d093e1278faf0b8e01a48a783f6849f074c34486bd06124b649ba944f036a557400b867725c21adc35487390a8a572420f80a1030a49241274a2b8d1a34b2381cd650e0628ac6458c5d194e00e4955878f0f0e498493a916514de1044953844f0f521c8c6ad8d59219e1ddca6582c515f2338c1db819f0ae606241004a6faa4e341a515cc4314de28ac01c83fd194a1114a938d049457311462d805b145529be93c8051080e28ae6228c4f088a0a8ca4595272dde1e52381c87318aa5cac69642118d121a346b282112c76012413c95c10b264ea438187772eae24de1518cfe8eef329c1518d068e07349464f8cff1d0a48fc8b9424f8d5a344a108c68d0d120844022824f00ba4aecbb8928700fa079c8f7424fa752093a372ca7d06ae2a22370cc9d0d5b0f04ba6424f9aca0c1c18282b1049e074c04286ad194a326c655843f0c2e158c3d492f308a91ab635b86a903a6021439c86ad2e4235443908a6e8d5b33fc1be87f90ac633da127cd4f19ea1ab46834211a7521a243468211049e34b2356c37d194d093e642829b1aca093c048805d11224a12127c24f0f1e1de4bab83f919e63414b9095a286fb0a8c5c49126849f074c16782d5271a32ca108d3a91aca011c01b829b042234b40e98cb719fe185c948963325061c7469a8d1303125592108d73d191503d629a8dba80ef093c07a8077200a0deca3d8ffc81eb093c07a8077042204c419791e5046a4ca41e381ed06fa0dc41bf82cf00fe01846f18c3914550846127832f2b0e08421cfcb7d15810e7659f85ef161108469fd900882132cd47438b3e81e31bb4515407781ea1b7c127837b06fa0dfc19782cf03f22a0c084822d265203c4071839f073a3e1c03b85890d5a108c1e8830f0dc2084401a46ad8a1e1b922c4c30b07a10e761ce80f502124ca407180f1045a1b7c2158425049616dc35685892c425aacb51439d849e0dfc1be837b03f22a0c19780f5021208b41cf8329073a093c1bf837d06f607e4541832f01ea0424116839f06521b9622e8582873f17fc1e8830b04fd0e762198582868f1d645214329ad1a485a084c24f06f60df40848a0284870e941e8410983f22a0c802824f06f60dfc0848bc3096e2eba084d005049e0dec52b84b703f22a0c802824f06f60dc45af8bad172e0ca438181090eb22ec2084c1f91506093c1b8837b172e0b2c8028bad0dca0d5461c93b3073a090c5d48b49073e0d1c0848776873b14ccbef4345873a0d12370cded07c2107449b85b68d5f201c71a8e4d1c7e0554730450b8e26462223fce471d1e058471d40f5a01251ec127837b20124fec07a86e10a160cbc1678fad027a0f1c86586af08fd3eb60248faca403185cbca4f559e5a1fe48534e019c023d5271ace35240238da71ac16d02b638d2915c045013d47361d383a50f6945de8bb91a8a013093c1bd900514ae12dc52550058daa0cbc37d4ffd949e295c2598a4a8a17093c285810306fe0dec0fc832f07a20ea47eeca5914ae1d6452d4fbf808a2c3a7c3c1f92455142e127837d06fe142ca3d824f06fa0dfc28593fb06f601247c38fad84de5f6a7c3c24f06fa0dfc1b882cf18723e1c0f683c7219628aeb018a2a9f0f093c1be837f1506142a666d271150f2ac4557875915652a0e19780f5027928ae37586f10a2a28ac66644dd9d1e525481e441388261372515ca8714562a0c0a28a0f0eca285a541ca890eca2a0a515ca250eca28aa543ca15150e0514514442d884610b432d4ecb8866116a59ec41d084e196a57dc5192abe150255cc2a52345093e19791bb049d0d1e1cf8346945b28b4aee8b369543285c50c87591429093e127950f079e07e40f98a0b020650ba516c7650eb62d0a462d0cf2fb237a2427c5ed1611164650085ef0bda2cf228fcab90bd22b1a28bc5db0baa) (ReplayFast.packedGroup 6 0xacc97f91a9002e31dc6238307060a0acc17d830925561e3c930927522e6164c16982a519a50b4e16982cf148a0b0caea829a8d7b01bc1828211060e0acc38190e30d6e1aec315809108624be418484cf210e07021e5c70300de024410886bb0d6e0c1c1828309086a0acc31591a921c64be400b86bd256a0f2a35ec06f060a084418382b321c61adc35e84d90a5a1dba2f8c5f118b51dbe97887028be30f5c22493548b6314b422d43cb899e0702127c6452cf901be03782110be229f412792970ede176c183830505721aa417d83ff14e23552037c21100de17c453e824f252e0f2c3b78307060a0ae42d884511092023c0228a690bce22b2424c62d0bb61aec35485af1a4a21242de8b3e8b6318b42ed8307060a0ae42d888490b262a7464a8bb11a1d2a7602295b48b6318b42ed86bb0d5216c467d82670b2a2d8a1e5c5f1049e4a5c53e806f060e0c1410882b9194a1dbc1088cb10b7a2d945c58267193221242c98645195e2d4c998885a849f17c453e85db060e0c1410882b90d520bec1278a9d079632ba54ec24f0be229f42ed8307060a084415c86a905f60c2454e826b00a62a0c6c283cb8df21dbc1e54a9d849e17c453e85db060e0c1410882b90d520bec6398c71054e29c637c83ca9457299c536875f14e1093e2f88a7d0422093c64f8c5504d6014c5418c950ede49ea127c5f114fa176c108862d00de0c1c18282b90d761aa451585af049d28ae2ed82111456327c54e859519f6503c5414a9d842218b42ed86a90d7616c4515876f16c517c664f870304220c1c35d85d90d621a3c2f885bb00de2a74ba08849167e3604b1e8cf908a252146864b3f8422352c15384510c26199c42d87891872321254ecc55060a084438186b10d1e01bc18382b91a96014c1538a83153a0b141328b3e94fb327c108876f14fa31540378307060a084415c87031a821a3c54e82c5058609946a58b3f9ed61e543cd8789247621849558b3f19f20f14b35887b19ae33dc3b1857714cd2cfe59f887b0eba574259fcc930782013486b828f2cf92a7602983050d6e1d4418382fb06121f6c3ec923b22ca3dac57c80b11b0a067c208844f0f5235ec0528d7494fb4a5c69282110ede0c1418382b9252e1af41848a6925c20fa453246ad9d5e1de43cd8e9a8bf3091c13643cb8796177c2f18b8d0c8a2f6a1e5cb8b17ba19142f48bd880df084412f806f05f60c1c14185f9252e0f2a037c2110bf2097c38186b70d520c1417d85ff0d1e29f413c806f18e62a741e6873b0d5a348254eca9d192a4aac3c792750ede0b0a54ec04d051e55ea330c435296101be10887030bf2180c347806f07ea014412f8307060a0ae43304a83854e1144a734661860a1adc3a8876f058629b45348a710fb6198491d94e7195e326c3ac91d680df08442fc8a7d04f20c1c18282b906120b54037876f112e224c1148a4494fb0c1c17d827d252e097c1e5cd4b193e0f2c69245f98bf21ac2537c6490eb22642424c0492b8120e62c288491072167251cd75318a924de02d97a28e0734b410880bd0c5a1a52370c2cf05aa462a28fcd4b054a33fa21fd0850f0d100e30b86131a1d0fee97a82c08797016c22582a729cd084610883cb07f618b434580bd14de357c20183fb0a3e0f2c10882fb060e0a0c38183fb0d1618b405e851f079646fc1088a2b1abe0bec35486f9060e0a0c21f8069235219d45af443f860e0c143bb82b116c617a45b343fb87961b841e582110a3e2d2417d86a90df210d418382830d6e0c1421f94b1079a1cec1fd826b147e28d43b38a40887f1aec3548a2b0b6228fc2f48a3887f71ab462843cb8a3e5d0410883cb015210fc1fd862d017a357c6a7877716fa016cbda43fbae82011404783fb018a24dc0548307060a0ac452288ad167e0a6249bc0a90eee0a8c49b48ad912e539c028928487f73594ba086bb0d5216bcbaa88ad1aa6350413383fb19e922b617d830704fe02a41828a3927d20ac4ba38d0a887f0f2c05486bb04220c1c28f97410baa1aa418282fb0d161be42d7843f04fe0ac44568a3116be0a8c68548ad85f60c1c13f86a90d7616bcba085d51aa62dcc6be8d0b06fa41ea21fc6a90d6e0c1417d9755079a1cec3568a9c8797147c10883cb1a5a327c17d86a90df25294a258045011e4aec97f805d28ce19dc94288a3117a1d8445b43cbae82011404781d3017a021454192bb25fe01740cf82a1250a349467f8cc3079634d41ea843f196e132c0b093508a3f0844456851f14fa5cd46534a7d8a3e321453e8d2d054602f422286172a4e0014000919917034574a0a4a7d8a3e341c1088937880a342a370c21114f9147e49b868b115a08445c0851f0dc2097c6218c4b193e0a8c16187db0fb21e243e69165172d312e66c83c5058e1f6c3c4973698870c1c18282fb0612312a370c2110d1624dc62186e0989731d463d8cbf078a418463f4c459d0a2d869b094ca8dc30844456868b126e2e04370907b193231f49f48bb119d11b8610888ad0d1624dc5c086a90d7616c46a0826716c1147e5c0851f04be310c3708c9104ce31f2370cc390f1e498484386e098734e3467646e19a82099c9f48fdb19ed147e5c086e10a3e421c61c878f24ae32da61cd26124ea0b0c61c8cab0546342261cc72123ae33fa28fd08719220bec35486f90d6e0c1c39c8c8f0e42)))) (q (q (ReplayFast.packedGroup 6 0x27428d0d6cb1fcd462e4ea876113a146064b0876312d9459e4ea875d13a545768ae90d102ca3f628aec17b02c63fa28a0c44b0b3d436e1a196a8a0ab0a9c30994bc8bcb179445b503391c60da48e88990924724a41ab8922a0131bbc18783130dda4a52802c41d003e028c1c080a09ffb15945764f87884a1a8c7c34fe3830a4f427edc41d08b51fc6007800b22c245943f842318122135cbe74223844608c401a4faf80c6017c9704b238602492a590cb2106ae0d945914cf5831e33d27cfc4cb02c23c0a7c3c4370d6a1cac7f14e3f888e016c0d380af24e6436a6a7c0fd2c2603e243ec04f05d20a440c0887c8fe306843f84bc3978648d47c74ae3899643120b5cae31a9e05bc0b9816b1c7d3d8626b94889deb102c6fa4e879a1e3cc2657c0ff195e4f2a455c8ab0bd2273a741c44f09923e92733ca83054e00048d04b5f86722d7a730c7090d9e1cea71bc50520c92eb6199925095c73d846a78e3702f2398225acae3096a13045d64e5992ae1d9c4aa4e4dab2200bcad54b858ece1d845c24d4f9c9a536c6a78e829c9b3d8472c4e39a0aa025a232c46508f535de1d383a521c52ebe30b8bae97331404904484187125f0241ec04717311fa619983cc8f9307cc7cf45c18da21f222ccc3230b0a091c10a86cb05921f8c3f48847108220f42e08599057a184c2248d772afa18c271ac4cf0a19378e22094d69b0b1b4c5be4d81a4fa4e6a6bec029003203e218fc31f2a1135ee2958b649af348bc65d8e5b02aa391a6bac3370df535b6195837b0799357e09580769ab3034c364836902f935563778259062d354e92795829aa319fc12c86829a9f05b40b98e3895db111457684549a971884344867e97ff11dc23c8bfe9a8f4444bc490768d3b0f04af6459f8546549c002c617000a00048cc915d2915166e2cd869d0b3d348615190a69a3f4bfc12695329a1f0a8c15390aa9a1b428c89d8f28974f030c8194ba397462e9a685d4ef29013426215918c9a0f1e3c9c64b5f849a2d7a682c2910ca90ca639b832899f7081caea4cf985225bb267bcc732d190a1693c8fbd002e0a12194d21718e60ca267ac2e92cb2326a660c4452d6132ee0ae8cbb198236d2672cc3118661d9c6004cc1998233940ae8fe699e711142b496b099cf1bccaa28ac70eba2a42672c15d007e339c6724ce9a77e4e32673c0970f12206c2b483f928e23f949d48ff099cb057466b4ce38882155cb584cd9835e54b266bc4051fd9334e344939699a3216c6f74cc182ee33040ae8fe887970f2c2304ccfa2ca184c3f9800d230d33060ae8169210e3ed22ebcfe507fe3fb212dc5d71cce096c8d44cbf8e3a496a65ec2a3234532ee5e1840702d205747da90871fcd32ce2058fec99631bc437783f0978f10047f24bc5812e459c8c34bc382ba05dc7f44ba5886646020e2c30105fa07125d1cbc3174a1d645d14bc38ec21d745e14ba7978e2e9c3b38bc4995f5a9407d442b89a210ac6164cad83162b62655c32b066608f20a3c1470fe53296213841d052a325c32c4c9d992e0a4459e4c9b85225e1264cc6d908f5325e39687331f6d3256264872124192ebe5d782c299275a8c13042f38db60bca648c70b2591323e18582fd050514de29b945499131d146f7866b083216ec29084872cc5320e264844d26f931fe31084330d165f1a319c7210c665f2a63ec61326d531ee98d884d10ae45943c891870002025a2a5c54b290d31e6132885e8a6b119c29a84d884fb0ccc126827c98ef508c0d484cd01865ca43ca4b8b81962e2a63ac48d07ed2e2e027818f05d211dc0804b4389aa10ba59cc4330d1e169c5c58658966f2ce45a18763166d2ce63b0876b167131ce2149231262531c6135885e98d7113c15387450cd5318ebbe81c098b701b42e783f498a316f4627c2a52909312e1499382988f325c7574bb38b8e2eca621c4c91fb61c842a68c39a6f6214a5eec2a7109a215c93088130fc2207c43d82c50ec651c25edc43523052f66a0b813c9763185c6e44b8daebe025a5c5c72d0d7d13f602680a089e313f42784b7d866e1be25b3c3372ee52d961d48dba96c70ba402795ca96bf0ec4ad64b538da654ba5a4c6d528752cfe36a833105e9046e08d940296175eec9098658953b110c3d24a7d852a064439b97a894e30644a324a6981f603fc174819884e709cc030805f228109ce03e807f04e6432a436c1f508c1205e046861b0892205a425c0c325cd21263098451102d1dbe154804110d51c0e64597411a9d1af6264854b2189036e06f84b901b51aee3d186a9818658522f8c157034227fa28bc1f1017110fe01c929085a715cc0da92ce849f3d2c8ae884a842321b4955406f849e084438182d30d1e1ac4a47806e849f1c0c169806f0422093a201c2b321c5093e17d83070d1e5da414186a90df2100c12786bb0d520c1c2da85171a81100e1838305002e5cea127c24f2b810b4e169809c87974bfc585845a85a701bc1828211060e0acc97f83cb27a646a48718017033e1af43b788490806318c63c8d0925561e3c930927522e6164c1694403811601bc1828211060e0acc97f84cb0806343c6278d05087e4aaa201c4cb02ca01bc1828211060e0acc97f8403115a17c463948ad80721c8494848498116084464a8c89191e11241eb84cb0e424e223b7ccc1042201bc1e58305060e) (q (ReplayFast.packedGroup 6 0x51c1b4802711ae180443a80bf11ba23844ec876b0ec226ec5cd89e091c3238c3b3875d1736277246ec991131a1d643b289951736260213ec14706d209f446b86011cb2177c43a4601884e107430186010ca521d67438d0f054a3c1a1bad0a305463ca213ec27d06d2051c1ba841d003e028c32488b28bff0cec8be4375804e0a5c361837f125224d4ae2876b0ec224b449e8b1501d6249c05f89231dce425c78a8cbd1cfd09f61b4814704fa0dd445943fb87820f1481643d587c20f742ec935701d64e4a1bac649112109f62d48427083a194c301927e828f0da42138425083a0f7c1ee888d06660dd41bf8147079a0f3c187830507520e8c38d91330ca61a3c13e8279044e231445d889f06be226a13ec41d004e0a5cb5191ef03e64f620a3c369111a0dd41bf83b707aa0f74148838106e617fc1fd8ced20e6419c7e2827d011a235c83f82a50c361124160894111c2051c3ec427d86660e94126827d04850fee2ff8369111a0dd41bf8381052a0a4419983fb19fe39d47e68875078e2374126827d856209f48db92d091bb0f7484f85df1e0e016c46b8a832155235e213841d0d121a042fa865290eb0ccc013901d07a2090c0ab83a711ae02fc0d08f0687f717fc1b4888d06ea0dfc1b9829506660edc2138425083a0f7c013887507a2090c18283a9074e1c6c05f91330ca61a241fd4875884e107401383c710ea1a2432986010bea468c34081f1049a5f8243ac3c706fe0a541db92d10bbe0fee1fd8e97197a3cc21fdceaf054a0fea2ffc369111a0dd41bf829505221bbc18783130dda352c6788d030566321c2ef8cbd19450dfe213841d0cb217fc59e4375911a0ccc1b48033003e0dd41e6838506fe0e0c7d9893300de1a243208c97047e35346788c871572340a361c427083a180c300865686eb009c1d283a9074e02fc45983e107ba1a243248e77126224f448d892086d30dd41b4887511ba0edc36148dda41a2a2448c487586d20dd42e88d411a8a325c86a83c10d872464199898886d317446a08d4511ba0da464b864921aa0f04494436991ba0da459e86c31c5649ca361c8bb125217a63b388b686d323741ba8319060217a42e8862d07ba19144ab833b065a0ce44e5836913b226444e2896b11a61b0c1e085850b2e21143be8875133e12bc89189a886d30dd446e864512ae0cec1b488e3131a1d944c048e38ece1da44db436991ba0dd4322895706760ce4471832d0ba20da44b148e391a21d9c463436987c20f7c1e08725131a2574887875906d20d7c4ca88e312de13ec37191e092c723742f483750c8a255c19d89cb065a174431690d505220a5483d8281214e3a4c65e8f2d12c6260c2c2895d131a0c6418083dd0d92165c422877d10ea25ec257912312f9258e2e8801f078a2024820495786ea0c642f485d10c5a245c917890d123a2454433833d0782161436289091182165ca8b8845121e1df443a48dd86ea0ccc44643758bd217446a08d4506ea325c86a83c111ba192448289291262178c90a9219223a2484331893c91bb17446a08d45192e43541e089890ba243541e683a32e7e25d21bac5e9084e10741ba923f0cb2194c8d1920d11ba0c2c953896291bb17446a08d4507ba43f400f802700620f441e68d6d03ee07c40fc8ca501f202e474990a71f263fb4796815d2275177e01391a886eb22341ba868b0ba2441c1ee96da86eb17446a08d450d2e177c46e837525920f0486a8291193a49345d148dd8ba244742ef95f505024bfca838f2d054e255c4ac875912a90dd62e892f506ea485486a83cd237a0e9c1d192c124965cfc4a043759a8235142138425003e0f7c7f18291193a4d6c7499489221e1c6c1ba8fed02ca237297ac5d11a823514213842507be41041e292c9079e0f4418583a304fe1c6ca448c9ca59326544c887590dfe26322efc5d1223a34842ef9041175a0f1497a89428bbf34842e8911d2592177a97ac2a5214d4b2634b85d107ba43f400f8027243257847f195532c1a3a4c8878fed1e5a059489d90a69a430ecc96845df804e348415385de9a431bfc72c4963922e009c1d283a9074e241c48f94dd017e246e3318e868bd30f841ee8e810baa096448385d1004e34842efd1a91e5917462ed85df1166258c48d8649126a17a42e851bb85fe46ea2e8c64100de0f841ee89bf0dde17442ea8673192e0bfc18589c7079a1d844c1491b92c6246c96485ed0bde270a964c8b312c6191449a85ef1237258c45985df0bb622bc1f083dd0ba20f841ee8e810ce6246c48e8759123d258e2ed83e107ba4b242ea82ff0dfd23a600f8031020226644b188e91786036471d52e7923a1d7448f52c98bbe22ba95ac52f09254a9e115827e8bbf177c2ed8427083a5f1c2ef86f313a12a2619d923e8bcf1bb43848fb68bc7485490c94dc8bbf178c2f385df1511179ea8385e70bc719142f185db24e6179294ac0d71ee549fe45d88b70ece228a2f1ce2b0c8a16ec2f14e599cb2250a917d22f123917962f2888ca4e70f84019801f276e1b442da45e78bbe179c48a524d8066007c4338e2b046d492e88e90a705523cb291fc427083a489437c86d10ca5272e4e589cc8bc724d42f18930a46b01fc700522f921a1d9c48d49cb93961d9c4c252179bbe0d0c6da520d93a627443b38988a347468c4d9520387f237ca8d1c9d30eca) (ReplayFast.packedGroup 6 0x1a441f083dd2376175434383a9079a0cd403d809d006643546fd8723111a22ecab78709137232aa165c3e107ba3a042f18690828f24744e296c312d5035e5e1847e805b035c016814704be45ac00f802707ba48d206bc02d01ae174488e82cb1e5a0a9c44b42cb804e46a406bc5d1005a35046a280d7028e097c1d282b505660bfc8dd83d1059637ecab7829111210b2e00f92c103da3e12016c2cb005a1a2416f42cb85e20b2c016868901ae0c642ef83a51996090a18cc319063a0c8e1918369137a1d644dd43698ebe1d944f0432393b227743ad89b6863b009c28b4319804e4dd4af042f1859600b4344806f01ae051c12f83e107ba192432083232a0a5b4c6788c972376176430542cb805a1a2403780d70dd60cdc1658649192e57cc2ef887512410b2e06b8337028e097c00f8033005a01bc37582f11f6e5a0436a85c10d120c641e695f30746177c43a894f127e0b2c4a0431981ae00b42e08427083a196c2128381052a01bc37582f11f6e1b54369956911d20d5419b814704be007c01996810bee1a3c2e888bb113622bc123831c85e300b406b85c1084e107432d83370d12109401382f106e61c6c92895e126ea0b7e15a8875112d00b606b8427083a00b432985a71aea0b7a178c337084e1094506976d07990b7e213841d005a194c2d385a901ae0f7c8d1831907760b7c1bf913285bf468c1b483cf05e207e416f43bb81ae051c12f801f004e0c1451c83d103f201ea1bfc427061e0c4c68193f51a9a0acc152895086d3109c20e865906e60e041bd91a3084a007c1ef80310e360ea41e881f901f23e1c24189d1119a12ec4cd4319884e107432c80d7003e00c418182fb066a0cac7db82df07020a541e480f91af223aa16fd1a3083a007c018924901f202847c387ed11d500b644880d71dca035c1c191bb028e097c32793790ba218b4213841d07c200cc00f802d07ba181c1b485d926ae0e94af98d6d05f60c6465583bd12ce27041ef82150d96166c83b88450efa0b7c067847528a2266a1b4c14704be193c9bc80d70706109c20e83e1003e00b401883a90e1235b41e6837f05f60cd41de906501fe27044b388cd1336085494a431d87ba0c74364821520e641d41fe826c864700cc00f953085970854773427da19e5c2c7f340d781ae228a082c1451fb1035e13e80d711761d7445e40d791661d0c06b8147078209f42e883690bee17f40828769139a27142cc810312d5041613e88bb01ae051c13e83690bfa17dc1dd82bd0646174431683df07ba0f9c4a689ad1356303c37482470d8a161438087150b2e25cc41f82cb108e1fbc3bf9479020a122c97089a287cf035c0a38689057a2e6c01380b9056a225a1b4c5e91175035e1e28147057a09f41db85d120820da406b8e59241a0ecc33b87550d2e15d41eac8e313b21dac4dd40d790ce397444d88672a2e174400f803101fe3e4c45380d711010da62e883c121aa051c13e801f0062459c1ea891b10ce0da43ae896d2a2e397407f89a1245223521b4c93912d6191414896b7138909f62e8827d1a8a350464b83c121a909f60a3860104fa0b3c36d836907ce3edc38488e087ab1d841ea893c87cf0f0468b4369859e0edc12f8389192e1bbc18783130dda352c15983e684fb18040a3825f06fe0da428f827d0c1a325c1e28cdc8c1b0f14670427d84be007c013827d0101147e51c8c9718b20994678427d8c1a1cdc39983550c5a10741ef813108f6147c64b827d060a0c1c5c48475057a460c15989488a3f097c28f460d8e6e34d469c8c968a3f1bbc3064369828e097c1bf8427083a0f8401683690782345c28f83bd078a40b4331813108fa09f4bc388a68cc7007c01380808c03051c12f86eb22fa040c47c82fb06fe325c1e0825f003e009c040851f9bd20994837437f8066007c2d4823c86d30f04689427d9f0632dc64b414786fe09f436786eb028e109c20e83e1003e0f7c016803122fa040c47c82fb0676230464b83bd1212198c23d890b121e03fc1ab80d71f0509f61bf827d06d20f841ee851f0c024e7c33e86048c03051c28f860106fe192449a876112791806213841d0cae0f544e8451f828e0dfc320918b06fe0da40a3827d0c5a10741ef83dd0dda0ecc384939522660c1c5c482b1078a57a466e4147828e0da4486851f0d8626341ef83dd0986231ca1a89228a3f051c5a3837f84fa051c1b488d706fe18049068689120e263428f899129fa1d944c0852f124712ac4be490786d2235c300837f120e0f5448dc9dd0eba2762483c27d11ae0da40a38601241a1a2469048d784fa051c1b4890d123a48bc97387691232244c3448c0f29fa1a8c297952f122212b4460427d828e0da4013827d121a241c48d891d25ce1da448c89130d122e6c46b491b84fa246413e86491209235e05f88748cc71bac213841d07c200b438783bd2d2d147e4c6899514de26221eac7670ec2278432489d484fb051c1b4827d07aa250c28f86011cb1147e28f89590dda325c03789508a3f1d844a8860312a90f5613e814706d2109c46b83d50cc61bac3018c970d06147a1eac0270dda0f5464b80bf19fe0a8c64f466387c20f744708989132a01bc3448e77192e26143318d4c87ab18b421386ed11ba325c3448681060e0f545c448e191c21d844e88649126923864ea8649127923761da82b691af))) (q (ReplayFast.packedGroup 6 0xc416489b70dda1c24250806f1f6e1b6436d8509020226744b484df01b23e3a013c02d084a0f84019801f07be221401383bb028e09a4136831b0a02141416486ed0e120c944db84a100de360c4dc829f047d0c964428027077609a418d85010a0a1dac25b899686370f5427d8483116d0a7e1fd93a7053909b61dd829f04d3051c0168033003e0c94134964f07c21b442fe85ae84d309a41dd8027110a00b413685011cc20dfa136c325028e084c1dd802d07c200cc00f83dd020608f41f386d10be616bca9789c912ce233448c85db048e0c6c1b286c900e609b2192d5070776097c1fe9167028e009c44283e70ed2122a134c3bb06d209a41c5950722cd09a61dd888506d2051c08183e706aa084c01683e10066007c1ee8c150da217cc2d7952f0bb609a446689671232272403983250d9217e21c5c147110a109c1dd888506d2051c1f387690916009a0a3c027110a051c1c593cb031e2cfa1c5c14707760a7e0138885005a22dc3b388bb0a020e2c36d92070591051e1dd8027110a00b40a3847f126a0a7c0c8829a88ff11fc1dd8767117511fe0a383bb004e2214280847f136612863b589d088ff0eec0a38885004e140416486ed0a0a00b41f083df00de360c23f876b126a0a7e14f818707f511fe4cb89b7097612844658ded13450b2616489bd0ec226da164c76b0ec627720a3c3bb004e221401681470a021b3c16483691cc20ff492989130ec6247a1fec5ff12310dfe4ea876313650da6375802707c20f7c6c182fb22f90b260a386cf110a009c28083690b260eec01682c90d6e33b439d838d2da50b2636786eb07c20f7c6c18fb71cc21c3c8c0821520de0d5c4b9876312f1051e1b4859307760dfc4b5831b0d960ff448e8147042a17b44e985f7139a16142ce88450efa0f0416443fd8776009c442851709f6267ca83916708fe0ff228bc425083a141c369925313a50dfe1b483bb004e22141bf851f005a027439183690776009c44285171135147e4b383650a2f08548378189078a40521bfc3bb0ed2009c442837f22ce122e4d9847f09f6269c24f899a86ff0eec3b48027110a541c48992e709f611fc487849f12210da61dd8027110a00b424583e10a020da4b1289ab0ed6270a1b4c3e107be1bac1bf89ab0ec627041b489c689170eec0138885091627143b4875d1356271c27d847f1332127c4d2448b805a0dfc45b802d07760f842db86dd09071d9c25b899e884f09a48d843e9896e25ea013c02707770b2c45142698066007c2fe86031829009e4598885005a109c3d783bb070e17a413483c52742060414784830066007c013809d0e42428c7478f8f1a1a382c8d48593047a0cec3019253049a46d41414269805a145c24187690e3a0f841ee837f04d2459c4d989c112ce11fc4d382151232122c74083e88a2f41f43909076891717ec1f4c3e91391120e1ee90ff0e4243e223fc3df07ba4ad2134c02d06fe1d743b4871d07be0f7404e872121f241dca8382691a8e17dc23f821525ce244c48b83e9256a244223fc3df07ba25844b6896507d24ad44af426987ba43e41ef89ab138e245413485f7137e0fa495a89a484d3007c013910f1cba09a403d8df6877700b41dd847f06fe120c499809d0c061c8483b9789125d120e499802d013a1c8483b802d06fe241408196d287771d9c24189350066007c1dd44838066007c23f8e2b047e4874499447f8ece24d2213c885117600b439f838d11210ff624f89a886ff0f841bf43e7805a0f841f386d10b5e17f44e943e78066007c081823d06765dcc4cf83e70972234a1f3ce5d0c06274a1ddc103046d0dfe36885b686f71b3c384873886d301bc6c18e6086471b64240431d996e360a165c2cb11650bc61d2967e85bf107400f80a085970b7c18e82df05960f3c44894e305e10b2e16f831d004e0cdc12191a90596180c2fb85fd005a00cc00f83cf24a2537443a91d912410c7680283ce85bf0b2c016841d003e0b7c19b85f7063a40140508a0d2be64924a6e845b0d290c76448802d05be0a7401982cb0bfa007c30191d886330e9415842df912200b416f83190e7e007c6db829c86330b7c016841d003e0c647ed81f701420a7218cc2df00de0b2c016841d0066007c1ef869506320c8c37683a924320f346b68301066a0a748e28db7053208f42d58fb709061d245864319813a007c01383dd09c601f445d872311890b7e0e4802d013a0b2c1bd838106e60e0c16f8695063207c40fc88b7110a22ec44f889b110222243908321028a356218cc031070210941c1837b078e01bc20e801f004e0c8c28683690dda19dc80280d7053603e48e9813285bf0f1c1658425003e0f7c018868d1fc6597416f832306d21d4406b86a32ec10b7e212965d003e00c42ba81f90eaa03e406b88f111de1d6447942cb805a109400f80310596401472588b306321a6418e889106f60e0cb2e8fdb03f203e416f436991e223bc3b288e6863b0e041c281f7126a24e43b2892c86330b2c18c838111210c6672582cb11224014178c37b0706007c01888b7117622143ac8d79117a03e419a925085bf035c44242cb805a22cc34882cb0cee57cc19b82df053a224216fc3cf083a007c0508db724921cfc19142cb87c20f748dd85d5116600b434882cb084e1a1c50682df0bca22ba16fc02d11660b2c00f8027084e) (q (ReplayFast.packedGroup 6 0xa941b548d38ab2559a422c045011e4d1c144805d25fe0acc96882ff04a6211403d48d1a5764bfc9a4951c919b1d7456248cb8c7e33da463c5df214909868e68260918b20ac98f48c185462ea43ca48bd8e524b1245dce9b054e5d2245bceaf218122ce1df95d2915f0a9499e48a7803635ca44dc70b1135228ead98317026a586a44fc04500ba45da44dd3f5231210ba44bc45510361f347578e7486df0b64392836e91230114a6c488d81164da2444c7370ca5088e38584d8803f007c1114231803e08c2442c01f1b01220600f8c9089e3007c2784877803e403a423c01f2d39046e00f811a908b007c5ec424b803e092a413c01f2319208e00f96ea902f007cbbc480f803e5cb2404c01f18591fc600f8f528fdf007c8cd467b803e19ea079c01f01e51f7600f92848e17007c38547d5803e4e3a3e5c01f27611ece00f93408efb007c8ab4485803e1212117c01f045d10be00f842e81c3007c0704229803e08a201ac01f00691d5e0b28fb48e77185cad18d8b22a91c6eb3592f315391c561da870f8a721412380c7cd1e96407237ec29128a517e6a4d96be8857007c3448437231a10ac2fc46db8242209a254c4a922951b5615182868da3155c94092a908a90a1e1a184cd0352477c3ca87ab0f9a0a1c0a846c9903620643e691650e8e1b0e0059186850f003c143467d876248f415c4663a00221da306c0c3278d180e00f934900ba011495d80bb011e46fcb9681c106020c5408785c32d8d179638c83508027004c20d45c3803e188421d918d0d12023cb9685e50856170c2708601af92352a1bfc61b09960d0c3d9837e8bff093c80e45fd824e3d8a2fdc3a9272917e614b93868be70f0416345e98072396a2f3c17b1a39179600f8621012210dc684914c8bc70aa45c08f4a8bbf0a941328c468bab16ec3a284871c49174641187dc8b83186c152880f1bdd16de1c495028b570aa49fc41d18352113c0b28756839b2d445a282bd169d072e0e581d503a20734568459da90e103c9eb44a58b3a300c2528bfc8b3b12f42558bfa8b371d743b08ac689f713ec27c83988b33016c22592cd000648ca2c2d3732f8914de24385108a3f4db4082435d86be0d7450b4517950a284c1ae8a7a8a1717ec37e4505803e36ec93e875289bf055c89b82dc84bb018412e44b781220ad2251c0d7228912863fc90aa8917097c73343cb880a0f2a241c7d521fd11fe1268680884f0c04977442586060c3c1e6441d8f96433a1fed24f29ed0fae18783d087d31fe484c43e7871a48221f0c1f922e90f7e15382a51e150f76180831105050f5697081190a810f2e1ff90f68593059c1644369885247b2134c30904d1045e1b4811687870da4a3143bb82ae1fc21c5c3df16850dfe1eb881686f31bb428543718876546a1b4c80907950d6622395ae828f133c0a343258b4645ba191c38d1731042e0858b76863b10c41f54271855a09c218dc6cf16f90bd6233853681a31f1406842dfa2c24c8a165c08d1edd0b268cb9694853f00fc941426d807e58ca134c3012cbd051e21895a4820b110ca9540eb9e7a590a053c3d72bcd00ce346946e806306a47da402d87460cac1b883cc804f14c40e0401f805a007c01381530062029c0a3401f806600b401886eb004e054c212841d07c2007c1ef967b01420bec6c180d581aa32ec73f815f1c8d03567c18f5702c638ea019c269006300cc016802702a6007c018810116a603e2053c425083a0f7c28786d3090100ce081802d805a0b2c93f402d804e00cc06a82cf0db6179c075802d0ec20b2405380d705ea13e446a84bb1341029e0a982de805b0b3c36d85e7004e054c165802d083a007c4ca875f1302041405383890e7e4c5c27c88c7097625ea082c2cb059e1b6c2f389950ebe260401383df07ba035c6bc82f509f215cc463897b0926128c4be40eb805a0c6c01382cb020a1cfc1c480eb0ec224a2082c8a3059e1b6c2f3803102a6007c3b082c912f213e407d80eb020a0a7c48140eb859e1b6c2f383891279035601381530596007c01883dd01aa040407c86d92a9603ac27c826d0ed60b244d986ed0e1201bc7db426d92fa129c4c040eb804e054c00f803102021b641ef847a81ab0b2c075895d01aa11f41f440d58596009c18e815304da26543af898109f225ec06c80d51f060d74819896e863b01bc4c4426d8e121bb41f083df1b063edc36c897b01b23e0c1ae8b1512dd03ae1ef8761064603ac134c147004d03ae0138153084a1074284826d01d63e0c1e1836306b23d8c4b6895b0ae6275a075c26901d62c5418e810512b603644b8410586b2041218ec8f701b223ea136c425083a054c28483e107be1cd406a82690dda03ac8f08d8300de330c47f814512e909a64d080d912d903561f083df19720c72019c02702a60b2c1f0801f07be00c44c6803304d213e44ce80d512d204041b180d9197232dc19240d5804e0b2c4c6803309f2267401683e107be0b3c18d897706b209b417a88d101aa32e4192cd831f050bd636d82cf02a610741f083df065e4c5c17a8d8315b2331465c815d190d09b60a9801f006209b407d431b8db61c3c1bc873a84db00cc4bb835904da3f640a28901053f07bc1fd426987be3264016873f004e09a4136c389126909a60a9801f006204040a3c153083a007c05080d68067054c212841d003e) (ReplayFast.packedGroup 6 0x4fd42e18f2700ba4d2405d81b90beb1f7446245c387f2153c7f3805b08960fe40d0827d0cc5153e1fc903a86b30fe40688075017e10ecbbb91fb083a433c4b6857b12f244141fc90cf0b860efc2a7835925764d246bf8a8c86b30d6476d45c387f20f8c776854909124aec98e8aa28b1f15240188b4a86b325cc78540bf817e26620ffc6890c4210bc2c7870d0e26194c2fa867e81a30f8c1fc8359017e03440ff86030802170a301c3f9132d170e6308c5d0b8638020ffc3f91c5a3634645842b03fd0d660688437017e0fe43108999011e021402287d52f4a433c18f8eed1db63cec3bf8f0a863f0114042808f00ba1f7430142dd8f7a5342068c621086e02fc16e8995011e1f541fc92b7017e10dc16e899507f20f8c06890cf0e6e0a544b040d187f20c7c36a80d0863f0fe47f342dd817e0fe44cc8085008a5e9486782dd00624d3c3cc883506b20c7c46082a308320a1ca9a8fb485bb0fe405f8999008a5e948678621086e023c3ea80851ffe414c16e81a102b21e5485d87ab0f9a436a1acd02106b23f4224dc3cf143d0c7e7e486d520d500c60d38030817f187c18f8909017e126c4c447e39976058c7ad449b87f218842d489410936433a30fc31f07f241d479380410c3d1f1e5b286828c3f0bdc850449b9e4e3f9c850816322750c7e18f8909017e10dc1fc83e300ba4eb441392c1237202ec8d484d109a606bc24d861f0fe24a7cb1b8d5d1aaa1d4c3758d4b091235843798aa6863f0c7c1fc903b1e4e3f9cb9990a0863f242405f843707f21884048805d0faa187c3f8831f219e40ec8828fe721421dfe2ad95668c3f0fe448480bf01265b7c3168b8908551876756842a863f10dc41384d309a2188439b829112821964a44897d12f50bde8a48096817f26244b68075017e0c7c1fc89752dd244ec0bd82f720ea433c13c88f2863f02fc18f96e88b2f20ac963431fa71a1e1c8b283f9224e3c9a13dc1b721bd02feb74898900ea011c048805d0fba1a2431093f504f625b41fc80bf05ee40ec83a94c104f21e3c3c688f324ea1ef4867856111e102fe023809100ba1f74344862127ea09ec06785db07f240ec7f381710ac20fe46958d2f271a1e348c987bd0c5a55dcacd847308e2086c15080bf033e380a10dc171271a1e343de878f0ef21f1c10480411f82592430e861f0efe1f8c41f859704360c7c234496d87f2440a03ac3f900ea440a068c4011bc101d61fc80d100ea25b40bb913b21410346068890987f25bc217bc5a920e9034603a896d1e3a1e1c8b083f91e4e3f9c52f902480eb0fe488182f7121226544c4899128d20fe4b7f90a10086016c22583f907ae522c3c087971bea0994068807492130bdc4c483f9133251a4022896d131a240c8678fe720ea2424850498d87f2016c2258fe72e3a40ea4bcd03b12f244124b6c3f91f1907861e2856703c11dce4cd890085ef0fe44c6896d133e26444cb843b07f20f5cb7f80431bea3f9c02a808b018609943b9878300ea048c81d9739219e0bdc85047738ee642824cfc99512db26341fc899908763c9c41389012e7225b24cec0df23d2517a4cdc045120610ec4b6882693330fe474649978802366a4cac3f92e0126461fc9702931b26241fc94691d190b7602d83f924820b747ff498987f25b7a478c3bf11e2525a4c2c17129821e3c3c692750f7a260e1e282c5260e07824c0c17124dd25f633b91a892f70c0c37593fd04862e8a3b8d5570ee125e62a78e3e8b1f13642c7846b00691dc6b8d84d90d4e16d22e8c3c10e4a157c37985f30ba21dc24bbcc2b0d0125d61fc8f2692e7153cab34971a3d240924b7c3c1219d25b6048805d25fe4aec02291ef055a065c8dc81af0b1e00d44b5c46b019925a623e8bc11415259e14890ec92cb05946da49638b3e377a4b0ccd31c01150e1bc8542872f360c35f831706920e5a4afc2e903024fba4aec59f1ef5256e3c487cd17192566887817b21a9255e5de91a892ab060464d82e9026257aa4a8d13b2151253e39b8d04929b11e498949498e6e063c14882e9072e0e641d18352928752244a0c2912d0923c60cf88f1058924fe23b818325c924f626595fc9273006ca1548f78c4a23da49ad4b92c1d24ce2338492924b0d0c49249319d5e39e2497cc4f1cf524b62bc8aac8953030c25449299e5e46e488b427380ba09ca493c7890f9a2e348334273aefa09ca491d23b25d61ca46e481792e89248614d8b10923f0d04995491d8ade330248dc17b2d1d246602085631981245e3fc90a4922b11f4489c475141524467578f04921f06448f7490d85463f5a485c15f142523fe6fc95531bd10bde16c80430686209c9d684c70b7223fc539805105ee4dd435386a309b1242602183d700b6230420c88fe920f374c2ca8dfc920b1594b624903830a3eca3b9c0430ee52406022843b2a72065c05048ff82be030c045820906861dd43d68ec68953016c25448fb826258046e2427ba36e09ecab648f789ae10ba1bfc16706fd0fae39b829119ea5a140c788f305d20e64639827707d523ce14894c491e30a8487148ef8ad62352475c4d70c5210ba474d5d91ce90c3e18a830f037a4a92444c2a31ce910ae21b86210d12209c9fa842b280a2222473cc4f1ce92306460912691c71eac3e696a891c3369499a8db491af188434493f50b8523561df959286d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc0ff86bd8d1218842e3921b1d7a316c15845f390e607fa2c7c67512f907fe05880bf1bea02c4b82415182a2002405a40b1817e101c6e98405080e163c0ff804103b202fc6cc84451bf63af415080970f0e459493c80510161174605f97068b1f076405f841d90e65c1a156c53b07ed0a5e243852083ff101c05f8d8883b302fc03a80c7880e37ca05fc075017e031c0ff80930e0607620ffc2ad052e07fc9d480c71fce41d488381570082099c18f809a86b3017405d883f08550c7e3c792752afd0ab60638e8c83ff0ab414b80bf018e40ec69681fe855b031c83a80bf018e0a5c746903b008255cc02e91b9275a4b0405d91a9220a42840cf8d2d1fce440c15081652c921dfc04d90cf0f1a06048c9916311450a5e2d380c7818e0ab414b41ff812255cc9d4805d03fd0ab69d48858852f01d4063907283ff4eb496091b7052e46a2063c62d017a02fc06381d9913e4bfc156831f0ee64d24022843b00ba0244310868927ea4c7c20e81b903fd031e1ac81d9017e031c9d4805d01224e343c38811080a3fb44ce9115101e086c887442b98c602e214bd72f09a60bd41a9829683b3031c9d480bf03b246e444d41d986b2031c05f938d0f0e20440ec93a9222a3fb42a8844123cd07660ec929286b325e40634297ae5e134421b862128020fdc3f783bd276a194c9cb86df052e0f24b34421b8aca2612063c0bf06b2024403a80c7101e43e403a96c51d164e343c691930f7a18b42b28171080a3f946938d23099655dcacd86c70856033c238858f0542086c84f458fa1c6067c0f0442b9e063e2a063c075017e0d64b628e8b271a1e348c9878722c2010431680bd00ba24242ed842b1fca43ec6938d23213e43e40ab93ff266a439435e91a9018e1b1c150821a86b301d405f805d23520a847458359252643f21acd2c1033e46e4310868906b23f9487d8eb71f1502fe2e880bf011e203c47780452f4a433c8828f271fce1b5485040bf91de163c9d485f3017e441a2f9c5f311de3f9c0ab8e8c817f23bc44580bf20e9222e4778f26817f163c2e880bf101e23bc9d482672142222c1519239112502fe4778f2711de3f9c74691051c4202fa2e8c5f311de163c31089a7011e10eca1c90751e4e440c2638fe70342056c2e890cf23f63e347fc92b103c117469d485d1220d26062658980934f17cc4778e8d1e4e3f9c83a9103034205c4020937f0f1a1ef48c98561255a566a2f9c8ef0be640ea4bdc7bb0f721eac8b293da91df163c4cd858f11de023c02293a90be625ecbd2880f134e10147f690d5222a40340ac85591c421ee4ad049a7888a4054820903f04ce00c49b182a3203925ee2c793a90be625ec4d2c405221e15945768fec933b11042ac93432b1923be4d2858f275223bc4ce84051fda41ec85381a102ae010404d878722ca0a8c9fc49a59336163a4d1c58d07ed26862029114933b25e42c7497ba752226a477c58f275217cc44dc4052081163e2c785a780ea43da2c7c0751e4a17cc4bd80450876023c31680bd12da1a2403a862111de0a5458790ed19a6160c2d385a1113606fc87c858f21f523be2f996c512f6023c03a899d101e427c86690fb05460a240d393f91f161e643de88ee933b01d4b62909f219a43e494d82a3077e05cca4e8fe492f701d483980750be63c9403a96c51d162476020891c92e71584092884a91130efc7dd47fd8546069ca6345f3911210ec02291ef02a6240cbbb808512e64ea42f9861fa19e3c9c13e90a122063f9c15187fc8be7023c2f990771ee6419c837861f1f8917ce23e899d11d60d444bd8fe921a2443c1ba90a304ce17ccb1c87d892f725ec4cfc40521a925ee4bd8a81080a5cfa4cec47d24e215e44ce82879fd23ca4868910d06ea0a1c851499d953225ee23a8f930ba23e0a4b9c889087647bc0a9804512065ddc042807512e642048678ff322423e6485682d90186010c23a899c92e7222421d804512065ddc0428075124b433484f90f91fca187c7c5488991123c9c4448973275241d4746910711e3099c65e90a0911322244cd8972911325cc4bd93a9111225d4aa9840520f6445402088f0911325cc4bd93a9111224944078573052e15a44954925880a41ec7f69575222a51249c648899cd23a4c73f8e4704ce22247488e75101e4fdc4924889888a06a4444936293374ea44c84997a0f2152c7b9497b92e625ec9d48063131a10147f684cb0aba4f847078f9293231014796498d880a443a4c4cc811ee525f617a83f68ba3099c2e8497b92e625e69d48975880a3a4a4b9c07521ee25cc03a8e8b1e4a41cc020938d0f12206c4ba8de321f525d67f2909f05465924aa990cc924b0a5c2dc892492e701d487b80751d163c94839891921f125b603a8961a1ee242620290fc91e3154466048c586021252460c19b0fda220a42cc40520f5187e061861e907f0174bbe8301021e09fc7c2482b86861ff2095c04f05d2060409593ec8ffb059c42c96390ff91dfe7f391051d6e3e32386c3c106dd198e43b83168c3f5c647cf424b849609fa301c08315fa0184863827e8beb0a44aad45c38e1647d220ec05d008e17d21acc0470122017496093f50fba3364ab640d187f2381a05fc7870136010483a407580ea02fca34898880eb24240688075017e10ecbbb91fb011e011c4c4868912da0fe4310841d06b2) (ReplayFast.packedGroup 6 0x13c0e193af047e0aac01582ad0b1e191c3858e36855b19cc15641c38c42192c324858f0a72070ca1c447f8e0601aa0f7c1e703d207ac058804f047208f4a16864b0c9200ac951870f2a2e163a017c0b1009e047403581ef08fe323c11c823d0c961924017802b2cb203e495194cf0bca169c1d484e30ba25c1c3eb45d1945a285a2d3c2010dca15e43a68ce721a911fe0f786210162013c204811d00d601bc23f823d237a222c0fd447f809e00bc106953a83df047403580b1009e11fc64783b5075a0e9c0db8239047a192401796590dca03e486781ef299e20fa23fc0b12ac618840278409023a01ac037847f047e08f43258649237a541c05895630b4e071c90792a30a7214b42c745a780de01a49d1867516be0fdc07e8b6d040911fe0178e1e823b0664058811d10ce11fc2d343578de255aa08ec11d05fa1bfc0cc8583079e04845048a0f0ed6285208ec621016210241ab819902391026ab9900886af0d5c4338409191e06642d3c3cf024228245088a01142a0f142f583c1206910260588357081211fe11386da88130d5c4338199079e16e40908a09142228045038a15078a25bc2f58fb5204e10221abc47f191e06641ab458facea55121abc3cf0b7204845048a05140e25bc1ab8409879e048450483c51b82102481a447f8162013c0358239047a4af43258649005e00ac106847f03320bf418689a9016111fe951806f0c4211fc80480b1079e06642dc86e50b4e433a23fc0b90b1e4e8a1d8ce0f033101ae0358e130e9509be098965a83b34b2cb1b40bf817e2fb45f940bf817e0d941af8bee817f2f941ad8be680d701ac64782fd0dfe25f2035c0b10ba2188403582e508fe2612035c0b10ba218849fa804f0e96222c3b9806b136a0ec4a16406b8c4202c402785d10ee609bc3a585b927ea222c0ec881701d221bc1589357017e01ac3a483171c6e1dfc8d5897c8eff07dc4d340bf90de16e44d589b7017d1dce17f820d08fe08f205fc5b9062e46ac05f8b75220d02fe05f8b750efe1dcc039973f13d926de1ee897c935707dc9ca89a6902f02c4027874b0ba218849fa888b03b203fca1682ab004600a423f833305fe46acbf093570a76194440b93948a772b045618767151d076605885d104de18849fa81d905ca49a40cc880107e65564a86853b1aa1200605d90f483b302c42e8862127ea1d2c44581d88ba30c1c2e841d9816220040ec93d51d620ec20ecc8010e9609bc0f485b90c4207640da89ab13673544158868293571d2471b89a78dca227e05f90ce83b309bc40080e901621d2c0f4862103b20f7423f81c724be01a41148a54907f434c2ab978083b302c4027862127ea08f419f820d03b12006058874b009e188407f942d00460324065847f05fe200415881c72e9e4d5a400d44f2e451b96ba586e506b60d94539474b833209ba2e8c2fb05065d6a1d8c9b5257a227a137c62127ea02c43db826f059e0bb42e883b12b3e200406586bf0e961a0c150883e92b32564728483f8c3e10147f690d5221e20ac8534801816209bc310880100c6013c778821f044e00d421186569003174431083b1016209bc17282ed059e4fd43db899d107e032c07186bf03f62004bb78652907f02c413786210ba20ec4176899d191e26ac41f89a703f520fe186862127ea5f7441f49ab816226ac458801e935702c417282ed0c42195440089a78b6625f2400c1fb23e626aa3ebc7d7219d1746058826f05ca0b3c31093f50ba2032462d83168ba309bc16780b105ca18849fa9269009e174445880348ba30b3c05882e50c424fd42e8447f87ba11fc14145d1805617421d2c0350242220a137c0b1009e09bc4d983a5134e433c4008a129367013c64789b284df02c431093f5133a09bc4d390cf009e1edcbb1888b1afa4fbc07e87d7004600bc065889f0b7208fc3f4848f0ca21b6438586be84df18849fa80b1009e570411e888b2bd504764db826f04ea5a445d08063009e04724dbc04f2b8208f4017820d01f256ac93549b3a57a08f4b2c889f12f9269e058804f134e2674b8383a582624fbc01783a4935b57cc41fc3a926ad0e9609880fd1afa018c310921b07e64f5441f88230e9a1a0c1d282d0935757cc34143b1876a0ec434149a9809e0a0c11e802f2e3d269e4ce80b10c5a02f431093f5009e222c9f7802f019208f4ad8970688ff454c23f448f96422c7458d8767163d0476064848f025a558c08e499d8242284a2d3c04f0b4e56acb83498590ce25f65ba8fe0921349c452748ef80c60cd4936489fa7aa0fca445cc5b0265216624883f2907f1b64ab847d3986a30c43b08c00817f02fc6f445d1809e3c842d3c31724d2123c1f94257a88252443e941d9aab249a41f940bf88124352058c0b103b2169a058c0b1011e10ec9518621017e1a242e38d4b243603d47de40bf817e07646fa80bf08163f820ecc0bf03b201d46f9941b03b302c404781d9101e10ec95182570ba114d639986be84af188434485c7184907660ec80bf016214d412b97068a6b02fc058808f08764a8c03485352e0d095e047843b2546188475e868904ad1dfe6cf8e171b7a1b546f242578b8e14d412b89768ee728cc20497668e0753549d145358b8e352c1fb87130a691b7e4bb8311092a3ac2363c3b5272907fe10482a31d5502c60ff80b10b4d17ce62d897683ff)) (q (ReplayFast.packedGroup 6 0x1d340db83490d7e1234b4343498c421cb41a481ee874b0124148957b1f5a018c1ab83a487df0bac39986e2845f2edc570411b805e00b408d822501620a4403183570c4208bc20483ee86bb0d841ae96b520a512160188f2b207e06847f5403180623ba40d28ed6867f1ad45798b0c845f01244478b2e844b00b42bc80b10522242208dc0b1005e018c024802d0c861934943811b0b06018c1ab80490522188411282f1045b169c03e422580c60124a64822d2f660e620d8c27505c20f2409b833e823700bc08d8643016200b431081b1044a08bc17883d0874b216418b422f8162012403192870c9a10ec211835705225324116822f07225aec06580c929120d24ad842578922511a112c0b1005a00bc08d81b10092018c943864d08760d5c14882ff05fa09d4a1882e10d9a0e44b5d960904ad06c60248063250e107c211835704f60e9472b874929121234758853f219608940d895b1062e0f2419f411b89aa1884321848505e20f44058802d005e1884321848505e20124031928708460d5c148811b0b4f04bc03b94932195135624280b111de00ba242c579016216b424286f90c8619349388ce4890b00bc03180b1090a4a7c2bd44858c9a190c9388e5719c910b635f848d07e5102626a8f6087df223ca1c43b1866617d211ac867236208e2112c2e1044a08d433143a58c86107c3108d510a321a0c9b3923686f3301cb3a97810ed62b221aec55b0a9a4142110c22115590cae5608ac50eb22b0a110cac50eb62b0a016c0b1237e00b20cdc405214d00b6058802d0b5a00bc0248063065608841ae864103361fb41bc929f074a0f341d48aa0874b190420443798c820f3c204435d865605aa110c5b300c638ac03d411b80c60d5c024808107e6088408d95b0865700bc19580631c1e0f3a195c02f00c602c4024802d0b5a0cac116822500f63afc4c9810b07490cae0178063076200bc058802d0b5a0d7432286430c82393437c832b0242220c1bc859a865702c4024832a86bb02c4016802f009216b46a7813113390cae0988d4e8407227444c835f117103d654788cd158501ae555806b18621d6461a402d81ea00b4460832b040602c40318049044e007c085807a865700b419580f501620d7411c91b103360fba213c57912110fbe46084270c8e1c2c83283ee884f02c411c8409243210b2204c59b075719cc94b435d805a066c07a832b005a230432583792546192403180b106ba08a423591b10b361fa418680cc86f3018c339848507ed0d7619586490c9602c407a804900de018c01687b700f608f4015847d1cba4a8c37187ed0bca10b41bc857906b9080e0cd840882d7066c1d540f5805a066c195816b191e00b446082030c8e4a8c32480b10e1647d49d780f5236246f43f68a09142a1d8450c432b805a066c195436586ca2a3a1eec4bb14950d96560876115890cae01683aa840700b40cd816b236246f401687ed07b905ae01688c10162080c0b5832b1cba109c1b2886903da138c2e18b2686cb00b40cd832b005a1fb472e83dc8657080c01680b106ca0cac3249376865700b40cd8365016200b4101816b0b4e07f4460832b0472192c9518d7b1c9610b2195cb4906560f342e1c3a90859169e058802d04060e9c1e6832b066e08e495e920b0c964a8c07a842c8a3b2aac543435d941e281c502835d155510b63f68aa086cb00b40cd80b1005a080c0b5820503f60d94204c7ed14050d9601682030fda192c44192a30a5a15e20b5c3cf02d606745048a0111060f142048427142e0d945028b490ece2852213c6490c8e170c11c44099b8209ac81a4203805a066c10143ef8fda5efa1d5c7ed14250d2e21396ae840700b410142e593be0fca10fcbf117d20d7c60542038fda3f844278b3a8403045401a411d8ac6155c88640f7965a2c2415e8b1880d72aac619402fae0e3bd47f0402d8162013c035806f023a00bc17682e510ce00b44c98d5f0262316c6588133050603dc324864723ea08ec015870a81ef03dc1f7820081ef15e43a6859a805b01ac0178867005a191c8fa870b15e61472016c06b005e219c05882e505da0474037804f0f6e188401680e7043e03dc1d5842d2ac23c841418d6707e6080c0f483cd0752437c66642038812371c101834b2a1a0fbe1da859a875702c4017802d01ce03dc08e806b10ce0b9403786210812169c93483ab0c3e0ea41f7461f8756080c1da83ef8d0e0fbc57a45a790ce007c92a88b8843f018c03d821f044e10b401a40f7805a02c401780f700d6219c176806f0f6e18842bc87fb19621afc26b851d2872192c4f484c314ad166eaa2859b2f062a4228ec8b5114a12ec43f402d816200bc17282ed023a01ac2a2851d00c600b42bc451d80d60474058802f05ca151428e85788a8b07f4a9e82048a3b0b94176806f009e1edc310802d0046008403680fb0506359c204864b254623ac8c8402d80de1edc310835706960d5c03781fb038600b40f786be88ff2b24514851d154d0d1e5208347147d0f7650a8a170ece28221a5c34b036e06c40f783170d7e123475842ad876a1412155c99f219d070e24684d507ee19cc2a2402f805e018c707811c805f02c40178c8f257a5df40e141ef89ae5732017c02f10de070eb83861e81eb19cc07a83f6805f047401780b100d607ac0f481e703de0f7423f81c72a0e) (q (ReplayFast.packedGroup 6 0x8ac18d91bd06522dd40fb8959142508aebe383648443007c010921304420c6c0db4221a42608d41b240fb83065ab406584771abe040203bd213036d008600f80210b5201dc21b86532f7610a407a80fb15862b143ac8b67158105ae7e190ce80d701ac51e4077a4e224b2035ca8f057a29aa010c06b0042061c8f5402180d610dc196801f00ee5784212822701f636140b583490042194c1108a1318e60352010c049045618f403f8021085d0d2603b806b086e0cb4212822701f636141a44227886e10a426984d12912194a0b5d1bb2a8646f41a38fe10bde21d45ef40fb8a0e07dc28740778a7601dc72b816a80ef007c035832d06e2219c21b8e570ca6227caef86e480d746fc196806b00ee089c07d435f9ac64a7a07dc0fb003e57841fc82210fae2a82113c33710ce0f341d197c3150a2b0c1af8a7a836f15e4194407780d60cb429d807702d706dc700407790ce16b437c82fd0b721b94be1406ba37e0cb400f816b2bc2392c1cf8063074a4a7c9388579079a01ac18683a300ee089c53c4077809201ec03b8a78874b0e7c024801f0b0e19521cfc01f065a05ac72591bd074a0e7c5ba43a5abc208844ac8aa0873f05ac19691bd2376007c72595e122560d1c1108aa1073e25621b8ce572362219c0248063047a0f4c37b86ff07ee1a9c462416b865a14ec2bc886702d62ab2196c32d052219542d68b7d0693007caf08fdc844307dc110432d852219542d6832d05fa1be429d432d803e1d5414886550b5a1bdc1684329955a2b043af8ac4863310a43e3431591ae187211fd731047d08d672b823485e716a44b3402d98fe00b2178c7f12c6d07be31481ee85d70e0c1e742e7811e10d43be86770e2a438a172c44d19110ac62d08b3884d302246674257809e29a2120c06f2a3d08fe0c78328845b185c71c40b18112212203ad44f2bd1007e058802d0b521a2400f82790c1e00b405885a9003e09e408192bd22d9007e03a801f2e2907ee47c81fa844b24e40738b48843f05ec86242038092219c91292bd067a01ea0ecd2bd253d071eb6290468387017405c977d012201241808315021e21dc10e8f84836f219c8d88e5d2ef505ae55583c1017e302c4eb875b181903ee07d90cd078243e43928a9315620f3c0fb8a1702f6059c724411b92724fba07dc11d21ed02fe1e0821e805b007c4b6402b86321a1200fc0b10c42007c75e86890b8e486c015802d060e21cc158402d8b8e352c38486890c42486c9fa85a90f6e00b413482410c0e040c36792bd18ea1afa016c6890c42171c300402b8c5a2e2400f86890c4202c42d48653086e108c2e38d4b0dfa486c9fa94690f6e00ac13487490482181c0818939257a0fdc24691b31e42013c0b5402b803e1a2431080b10b52194c21194530b8e352c2e3921b0ea61ad435186df0b8e486c034827107ee2e3c4ef830104525d7200fc62d1712007c017806306ae00b4015872b0e6202c43db842c805718b45c4802d003e203c058802b1172046c20a88a10ece22d2015c02d0162007c0178063253e4fdcaa983cd0385007e058802f009218b400f8309060a0c1c05e87f1165e356c6648ca70eee071c15894f2803f00bc03183570162012401684370f6e188400f80bf0e621cac39b83bd0d7e0f3c014802b253e0f344d686410c9208fc9028d5f030603ea05fc01f017e046e017806306ae02c401687b70c4208941e740bf816200bc024806306ae00b400f8437017e5cbc08d91f1253e392c1e6830d07520e9c0db84e3249201ecb8481d9044e080c15541d991b624ec869847f0eb222e20dbc063253e0f341d48e4b23e21434283851d2606080a08dc04905220f1c11640bf803e00bc03183570162012401684370f6e188426984d110f252244a0865b1c9602fc27184ef281a01ea05fc0b1005a00bc00f806306ae134c26894890092392c3108941253e0f341868495074e57cc5b281d90a2a28ac54385691e760a8c85d401f84ae007c04880bf23a2046c74481b6823700bc0318357005a02fc39880b10f6e1cac35f801f005600a412b804902361904324823f04760cb449f82f281f711dc07d411b805e018c01680bf0162095c00f91d1086e188494f84150236195c4d7850109f223ec17988ab2b2a435208dc64f111d02fe00f802d086e188405f86530162105401783ab131d02fe00f80b10b5a1bdc907401f816200bc0318357005a10dc31087b7077a50e426984d12912196c43c8257003e0b94114401f886e134c031835709a2522432d85e506e2046c15580bf003e042c45340bf8dc613dc2778479091e02fc2b487e30aa63a9a08dc4d300c60d5c268948902361bfa12bc02f00c60d5c058802d0f6e1884112c291128216b443c888f2e5d070e4078573115222843b488b8836f221c450889d078a3b3c7da83e5035247da0d8c2f11365046e353830105ce125495e83f2805b02c43db8621005a0a44017804900c60d5c08d957b036208942c181b707620f441d483a705e20d2457d81c30a6906de058858300920a44abd806306ae1edc0db874d0692095c35f848d2731095e14882eb0e660e441d68afa836f02c42c181b704ea0e920dbc0b100920a44abd80630f6e17d411c88f305d601ec09e94f70922150c12b41b1816200bc024802d0522046cabd806306ae1edc4aa822508fa08d40d883ef074a) (ReplayFast.packedGroup 6 0x1e747514427991a578c46a4415854e588a1f7d13d0aca1fe486443e58ff242c21dec04510c90be62b58ce8848f184c153845118f6399c8c3887b1d36306c8d28667048e51e402b83a105f10ec649e83af896213aa1d5c0df07531e9c27543a5853629521cfd2bb21de4d240e181c086bb00fcb084321983602c63ce80b08367185c8eb82a32b8e4a4208ec13112bd02fe05f91050642008408e835d0ade06ca08ec0bf0042007c08e913520a63a9c1e290bb057b0a944ad92f6823b0c84010811d079e0f14547411d817e0c841ae801f22323a441cf811d05220af21cfce911a7a44647f5823f02ae3e4401f851e86bb00841ae857f15590c86010903f017f0e7c05f8021003e160419043a3899a0694a5f87b88643156c88583c50e8a0c821cfc0bf004240ea0d9c58103650cb6ab98d5683670cb40d94371af761d3c389842e85cb207c1728818817f008405f435f958a53f453540bf8b0202fa196c43714f906ce1e783c5180102fe2ab8aac80d701a43a284410aae20640d9866510220a842dd8ea927ba0fda010c06b220a02fc0358021003e0cb41af90d306e23a448df808520f2231c6fc43719d724044bac818712163ec21afd73907f2587c74e432d80d6008400f811d87f251f488c90a521f6256c034885b2bb502fe035910500d6007c05f90d328fa446408e910d1fd61c942658167214a13a4a4f8824817f01acb9c8e9100d6007ca3e811d221a3faca4381651f220604509406b80d602fc2268745065a3a348df907521420d3615281d8869311342e0432d817e01ac14bc329214108ae4ad885a836701a42ab844d0e8a207c40c866510c220442dd8def07ee106414b40bf80d6155c2268021003e08ac21b832d0eaa0ebcbdd95e1242653f458582fd0366194c75483f906924d2c05f90cc86935ce41488e8b19d241ca196d54d00d50ca630d82a512b63342192c95b213d0b1e3aa94fd03661ed2115c06b0aae1d1400f8579064230d41db92130cba3392035c22b003e01ac86c83c11fe242ac1a18a8523e22a3a035c4410aae007cb9c806b19d23a5a035c01f0042155c22097391a9a41fc74b829108aa206c3c4806b222608fc92b8f9680d75ce474b845510361e241fc910100d20a446a6862d017a521c7cb82e9255637fc94f92c129264992010c06b0042441210fd38d233a4a020ecc61b03b23aba010c2c7089a1d14035862d17123c9c010821f20e90b1e035822b803e442a035c01f0c5a02f4010806b04560b1c04291191e5641e463c8df8858f08ac31680bd0042007c88c82c71e823c0422187a510361f3419242c7803e08ac88c82a704ef0ad4535422b80d618b405e80210aae11041158277010a5ce4194832d0782115440f927522a23be416382651b290cb677d8d970bbe3c12194d7390e8a11042ab82a70652115440f927510c219a430d9281010a3772194d4431ed509de115806b0c5a02f401082772e721d14220855708aa206c40f87cd24ea20c419483c129464544786432992223bea13bd739054e110436882a721a2342c7ec422b80d6007c220973921b221d4368406b80d63a4431680bd004208ac035801f04ee0af615e8f01271a1e3c3bc83259d5e3c3a15ec443003e0a9c83c938d19d21e3c93a9281058a2aac3b48737056a2f8213bd0951d723d34117c56904ed01ae31680bd0042007c11782bd00d50c8661a95e118010af62ab844119d2225a035c01f0c5a02f4010822f0e8a11042ab82bd1c4601ac153845507f2207c40c8e6b05cb218440882e4857b11042ab84551036256c77c84410aae115440c916510361e241538ea2845f11042ab907f045e155c74b827780823302124c56319d101ae56287552bc253f4b51806a845f33a4719422b8c5a02f4010801f023a51f422a881b0f1208ac748938d20f108ae08e801f0c5a02f4010822128fa115440d8789103e2184117822a846b06a4723422f803e21d46f7861b271a39d2115c9271cd1088674b8f312226246483f421fa142080e30d82a91e960766a5c8668836f1c9410f417da71a465448d40b588a206a49e494eb016903eea7593c881b307447f84021a37e008203bc4b5045d008607d8049003e008490981b701b204c403b872b0e6e1cc40c196ad02fa1afca44820f235a23ec27c91d5195615120bec42506c90366101802100ee03ec0db801f24260764908834d09b6072419484f90a0207c45098ac114f62a1455b8a9b0a2e289c3608321028a03640be42038042193c52a4077804203ec0db801f00ed076600f8021242603ec1b281b7836e080c13c917d02060762101d227040506de02485a90c9e38ac912886706bd05ae3e9816b0ed61d8c61f416b8fa630343af8c0881f706dc110804f0306008439887370e56007c15a9213045616a411a834d01f610948d786bf064a083c655816b1162145c2788d5f0a8908ae02787310e6e1cac115831b01f610948de948912f908ae37b8364844300840db8737003e484c1108ee5045508861108021003e0ad4909823586ca01ac13b917c84570ca428080d51425088601081b714aa18fc3278737003e484c110831b237a25f2110c437045506de0108213044216a4213801f242606dc2ed8ee5003e0ad4909862d0d9e01ac55b8ac514d621042858a7b15761b2c12485be8443008411082912fa21944327801f2426)))) (q (q (ReplayFast.packedGroup 6 0x114010806f00fa04dc69891031f1a46dc36840c58dca4e8a02fc1b3008a017c00f843b2a725ddc36d90ce80bf06cc01091031e4e442414b805f1f1a1bf4062949920ea428430b82a31f82465c42687a8818b440c88490cf0ac641d462090f7018a42841eb841b1fcd158e0bc872900860b642b18dc9083213ac41688030e19158e42887a301be030c7f3405fa21234c4022806f026201f4028806300c2017c87b844b0b72526439590752142139430b82090546067c7ef450f80c650847784297885a00820d9d1031d1a06cc8dc91050a1e007c14b910a8a1f3cf47c6850f221106ce7468f270e063c9c746910322121c840d9450f8dfa04221a6c745069903ee07d91de885b1a6400f8696848f1e3c1238786874b23c483a409f87820af2010c09f004246e400f82768693246454e881b10323f143c491650be65dd21a0cca901310b1e01f817525a508be72e81032362395ca14417f8c2609b20b5c5bb252d027e0bf8085058e027c0b5817f010a44442b18d491aca41f41a08f2f125201748dc84c91fde15e4117808b1362061459a90a902c20d24bbe8f95223e20041e486568683021488880a9088a0fe43d290ff103e42a413b92750c9e529a0b5c17f010a05ac163d499058d08be9388579074905ae04f817f045e05ac1de822f010a3bf479487211e0e475c42691971d5e170c4c8416b810a0d0402e91b924e215e41d2818527c65df4960931d185205ac619872121f21224886416bad3251cc9ca816a874b1ebc39f8c3286830fe4792422f810a02a411782772752050c55b85690ff2170213bc87504ed0b1e3d785be845f0fe405481c3a1f2158c2f3417f813e05fc0e1804907f243fca5982791de1070e0bf809f1d2a41f4020856919d23304220892882ff027c0bf8c850ad225d4b6486cb0c5105fe04f83f902fe08bc0248341058e4ea40e186010ad23cc409884431d8a00fcb584341845e01241a093a90c0210b40988f97007e33ca117c22f0a1e4ea41d291b92e4a1b2a1d2cefd1e6215a42218ce8845f0e949d4842d045e41fa1d2c3f9045e41ca0bfc09f07f215cc1d2817f058d070e3f881c28ae7027c28fc4450b3e066a287c3f91e4a41cc8dc82f18082338c87d42c79a523c948dc82f121f60b1caa691008a0333a48334341888a02a41fc861e86530b9422a417f880a3cb46a081c2821305dc3908f1d04da1e3420c9664813f442408480852206027c23e8f8d0dfa14040c2870f1661027e08480852206157c3908045026205fc194809f29320d0483a90a11866475c2bc884d2372465c79382a32b451406867873f0e46309a1a0c38901fa1b646a7432982fe440c867873f1682059c7f34109a21204247938d2d06521b2c2d99107028641d414d8bba86530424746832906823c9c7c691b9220a320488190a1031234c487b84890a020a6c178910b058e0a943a28c2f17c64cdc24c450199762c4a194c1091d1a04c41a081810dc23c9c69891b9165644147f385530a024284194910b05e202ec8db93ad05364b0457b88a3079213ec5da4501a20615e4287434182123a3486787231e4e46e48828fe70aa6058c14e851f16262efc280857882133a343b981b30e3a1c8408491031f1a062492b878f24ea1de485082a30b3e3a7c162844f06820edc3b49105072615cc0818ce4821306cc390871d0ee602a40c091031fce428434382a30b3e4504885844f21ee44149d485732c6a496c9fb91072a2e10844d986f302122f7c3a48c3129f21da45fa8145279d046e174811a8eef157c136841927c11dce74690cf0e4606ca3aad0f7228242823a7c2a3054e430a3a5c40522391cc6343909e8b3b11d42ae859c8e570f241e383168e2b11142cf46d18da2442a100c3f329760802387c1611fcd1c0e00f86888dfb11d47c646898d12442a1d8c72907ae132c3f98825076109be023826e836706cc85046578262195a1b3c2a70f2a1e6c91d92752ba20d9c16240b187ae02c2372c063056a21bc9e981e7049a01ea371d7770dbf0fe449246dba216440c7c686d19fce4284366c0c329d10c96192881a8d970174ab995fe8d831114b454689a1421a1e15384510c36256c43587950be51a16061815f100919a626685208ccb4d6404c466389125b8a32ed58d29a620ca1efc3df2309195e0c082048ca313242a4850a8c9f099c9d4911a8c9b167c80e4247a4ea21848b282468c973c543fc90968c8b40749e68fcc8c874f347f2464187f225e4745463faae634a2314ce290ff239d230fcf250c3b167c84f460f9e4a43347f294450f0e4fca2c2c5590b09181e16e87988beb113c26681590be9180613c965a8beb25ecad045858b0a51c22f9c001230d179e79287f9213d170e1de93a91e6117068338595214d16fe39f8ac28b7304c40bf883d245502c60588e9a8b67553c43745438b3e428a134c54304d1169eb728fe68b4301a49e9961d2bee3c822c3c5c70be515fe1df81e28a8721ec28d8c1a8433099c2ca82188a6b4c74bd8451f853a2ed228ed3190d51145e4b886a88a2b277caf781008a1f059459a450d85462eba285c17b291a179a27bd1cd0f9113c60298e82838b0714a7b44ef92461e52271c42112ed1356227859e838757e40e18a54896b167c852448f8342568223fc9171e5510b6733825f054e31ec2c986090b76588c42d88630f12) (q (ReplayFast.packedGroup 6 0x4b44b7082b287b30f648414407a8e2207c4308443054a5614a2e85e10db50f660a490ae87571ca416c84cb0086030c23a83aa8293099c33540c792f6525a035c4072406101c0358d99018e15a46ef406b80d2052420380c71bfe110c1ec8df900d6366420ec7031bc501ae20383d91bf201ac6ff43d9880e37fc20e83d90a8e1c5438786df0872061c71a871d080e366434480c68e1f101c38783d88e2b0f64203944f0e1f15ac6e143d9880e0f8c1ec8dfe883b101c6fb855d080e031c20e8d990ff2377a20ec40707c61c3c20e8dfe8e1f101c1ecc44328e2206c40f923b0f9a49d443083d91bbd1c366338d9d18ca017c6d442cd82b60b32381c81f10322184134d16504d10f6606382a528ba3abcac282c30bc2082a08ac1151e410b36221861301160b341ec81a31d911bf691d87cd10c2082a373d79902e636ba362c2a5213d082e8b991d70d8a22bcac2820b0dcd1ba603989e28dcf20e4a3a406b888601aca6b450f848e4aaa063c3f9018e101c2878dfc8dcb162c21746e39bf61b86133866b1bbd178e31c8a448a1f1b848df850f080e114c00f8d991bfe374c6ef8445189e1a5c2f146e18a1e101c229801f0dbf36646c48dff0d831a1c6ef450f8a1e52ba335c2091a31143e203850f237e114c00f8dff0886374c3358dde8a1f101c36080691b22379c1158e1b24f2143a360c453003e36246ff8ddf045708ac36046dbab7251c2327c1290c9d1b46851910d21a21b547f446cb9f6a3d8cb0791fb20591b062218cb48ad315a43fc46998aca15647a0469780a221c2344cbdd2ba119aebdb8c4e8caf0a9416581d90a364aca327c1271ee10a3637386e90cd5052693c970680130d0c0d088e30f2a4dc4005800902920a32314d3370855187e0c688cb27050e8630b83a08bff01a4437842b0232268c43b45f38122133caae867b05a517066ef8db503424aca2dfc74107e5036e061804305b2057c42187ad0f46036a2dcc1a124ee4c9a2d9c03d00763dca2d3d045203a178c80a459d8122202424694368af317fc80a43a182b6132c1d0457380d604122abd61d07ed152e99b80692ae6024415982ff04b20fdc4ef88468a871e243d595bd26fd143e2028e1889ef379c6ed84198c361dba131c71704c50e861d088bc87bf566c3d3924287b73b5c0b08ec487b3184c265844328e24f7c40d881907b60f649758ed509d24774393871f0d3d0e9623a8f7a87430d0cb334329802640b2178c01321550a5e0b08c7684e704a4931426fa6ba5052131c719085d098602e826109ee01ea10fd79d054e215c3f08c8c84070174048843b268e4bfc8f7890105664b44595825301c101660c0805883873ae44988e7083574a3c20c850a83530edc61d405f848e495a02bc0492b6201ea010c057004258ec14b402180ae017c0428021052e06a41fc8c4104e63a2a0d4c05f010a3a3479386891e4e017c0428e8d052e008400f93a90eaa02720aec639085d05462dc8f24823713340d481508217110436040598262046a02bc05f010a008403781c300ae39a402c80851d1a39d4714844502163a4c9d48e9702d6313a085ce2905460824133873b1a32027400f8e9680af070c010806f00ae0166365829680af070c010805700b2042c7838efd05e23cc2085c0210386017c02b805910ea1114085815d0d0e54a483f8455043e155c86c95532231057685590670652087c8529553212d042e01081c300ae1a5402cc01f275202740cd86170e2a3cb49b58efc80af070c0e490a120ea34ac697810b1e4e4ea465e82a32216097c131861b1e96114410192b3228a09bc3e683df07423e3442d805700b205746f781aa85e33abc3bc8d068387017c04296cd0042070c8dc83a507f20bc483943a58042070c79e8f8d237244142d392c08387070c1fc8273a13e3c94222859f0d0e0274110c01f2201070e79390f7214241d402082f682173c9c1d29106818b042c49c405f8442070c022805f04e6007c21d95392eb247bc06286de84e708840e1804500be008403785430d26143c1394543808a00840378d690a1f0fe431f443d8e5230e46e441c38442070c02280210a1e0a5a0e1c221008a017c0e1843b2a721b8a0e1c02100be02741fc81c284930fe487c422180be0084037822104923a3c1fc90f90b664e8c36590770542304a124c2212372017c010806f0a8616cc9d186cb10de0a8421e801f28fa09244ba85732526265a21ec05d012210f434986750ce20fdc17a94388a8708848dc805f1e7a5b241fc90fb1f1611042a5424980ba5df49d192d12ad908861108e8f1e52092488986872145092602f82211e5211147478021003e150c04e422180be0fe41108e291d1611141248e970f4a207c43092970a3f16ec1a4d5851ce9092602f86410443017c28f82211e6215e422183f91e4a011c09889910c02092477e42218a3e017c11083490d0e16747bd43498b3a3e5a110c51f00be011c09882970b7e18041a482208b7f0fe42dcc7312201147e02f83f90a3e266c79245798b3a3b1228fc021003e027402f83f9088a147c9d4861e8ae716747c9451f8042007c04e851f00bd0ca62ab83288ac7091c04b441b816606ce15182a71cf9017e0d9804500be3cf420d90cf2932240c88490a125fe440c7f38f8d20ea0824150933d25821f440cf8b28883706cc02f8f3d00ba) (ReplayFast.packedGroup 6 0x8ac177819b833651c2177c56b05990b961fc90fd0ad6101c84f42cd80d6114c01096c5059a4ea4822826f845640720b5c00d07f2042c124863f00d60174229802103a609bc17783e52752523c2e5834902d64e342b5878f0f1a33a493a87790f7a51f41728f9717724c3c754864121550f96177800d02160924137834907ca00341fc863f00d60174229802103a615ac202907b1f2644749c68ce9008e1e3c2209275222a5664a1b8c5b09220c5c09a808104be55fa1f2c00d02160924137839f812a1e343de878f24ea0b921a4c2ef001a042c124826f0456110c006856b0a010bbe006810b049209bc035805d07f241cc9c6856b0f1e1e3493a87bd1fca055c4c142e58ad601ac02e8169130509be035845300424054b62889b271a4ea43c490451036110cbcd424987f201ac792824918822642124c45300d6008477483f91e4a3bf492c806b132215ac9d494711e61082e035845300425b12085c00d021615ac0358453004211142cf84550337206c3c48644821701ac2298021088a1932006c06b08a6066c1a4839f004209bc0068249077a3cac7838ee90d3251fc2e182a505c90036137800d0336114c0358021073e0d247fd824907c64ea41de810b1e6a3bdc7918f1311a63b82085c06b077a4ea408583e31ff6084c2ed82ef07ca1564a3f881b103e208491d87cd10c21f041058f052b4e3b4a1f2cffb21a63c3caeb8ede85df15740354249873e00340cd824884df01ac1a484530042066c05483f904de0fa417784a105de01ac1f293a907dd0bbe03596c52752417483182ef20550fa60358453004210742c283e507d215bc3fc43e980d6018c2c28445217e52b440f886110e210521f2c3f9224a24141f2426f801a066c035839f008a0d247fd851f0b4e09bc2ac81a728fe1fe441087c107d24ea4300909d023e15fa1f4c5590ff2069c1fc83e90bea3f3a137c5a71ff60fe403590d304de42c49d490c88b4f3fec229806b00425b149d4903720c640ac2a8c6d51f69147e1cf800d1ff611140cd82a70a3e161486983bf04de531c0d08fd48a3f066c20ec45300d6008481f8445083900360cd839f06920034229806b0042169c1fc851f0aa251fc40d87cd0bce170c792909f25fe190630b96888bcf0fe428f947f10361f340358eaf1e0e0ef484f45a780d65b142aec3bd1dd115460358efd077a41ca28fc06b1e560ef487d416b80d641cc9d4907e801b05ac054834907f20034250c559034e51fc40c916527f201ac43a93a90bcd11fe32f8874801b01ac229802106925b149d4904500d60d2422980212d8a4ea40b5844508a601ac010901d202a169c006865682d7066c1a4845300d6008481f83f921f64ea40b59118873f0d240cd806b1d2211043358e5b28fe0fe440f88191d1621849d48e9704d238a41b0c51f291d0aae23e8c168493114c03580212d8a0fe487d947f10361eac1b0824905564334adb8f8b266a3f921b0c45300d60084b62947f10421f042ac83f91ff64334ad38fe486b35f2c8684349833601ac229802103a625d41fc834906c215441a4845300d600841ac4349869201ac229802103a610e41cf83491ff611fc16685590c9651fc41087c10ab2114c0358021077e569c2428fcd20c23b5a23fc45300d6008481f856b08fd0d26229806b0042074c1fc834906c212842a8c63f125a224434944a188a601ac010834906b30d84250434987f201ac02284530042074c21c83490c7e47bc1ac819104c21a4c1fd8a8e84331f0c10c43499342154425042cd80d6114c32042ab8aca1b9a0cdc2ab0336114c035802103a61c5c2ae82cd07f218fcac083f900d63a2c9d48e97291e110ca3885bb103e21841a446df80d6396c1de96c4859b114c03580210aba1c6438a86df00c64ea41fa85bb0e36170c22194712f32207c430958528e2206c3d5881919420b3476b471b888a1fe422a881f10c21054855471580d65b147748063275211141fa904508aa16ec38a471980d65b249d4871b1d2d1c5e229806b00423a3c94c83f921f2018c9d483bd07ea444c79485bb28e21c56aa884148dbf0fe42f342ab80d60aac024845307f21b7c43289608dbf066c4c6855d09411906010889a85570aac4ba44a1880a3d52155c06b008a114c1fc896100c601fc1fa825122f1075623a96f8833719ac0ea84a1087201ac487808f08721f54267806b008a074c320806327520d5c0cd89912b3243bc8f792bb25fe02ec0dc826105324c3c33d867100ae0cf41b2419b80d610e404787d50c824ea444d819b08a609bc155464187f201ac02296c5219a427c1df826f1e4a47bc97f82610ce22a3a137c2a304dd12860ea864100d5075633581d50dbd09be646826f0fb107560ea806b208a2114798856b09411c0e85990e10e065762387cc8d0e074d7c3ec41d5887201ac487870282d705ac0ea470380d61c3c1de92970b761c0c0ea8f150ad651c440d923b2cdd075622182a7082a218c43087e10f3a207c1628c1b03aa1152381d02d0e063ba2387c3f9219a0fe403588451e4a1c0e5ee966e8dbf01ac36f96c918821c0a37ec6fd1ce91c0e381874a8dbf5b2436f8e968e0719ac94e8e93080e39d236fc44300d64a5c2dd88e71cd109be8b2919704dd1b6e880805b1e611a2677e94091e2919ae0358453004117860d0963e8ad3017405c81bb2352))) (q (ReplayFast.packedGroup 6 0x206c0b58789012a001c006806b20ce3dec2d4827911e6105211fc16b08a601ac01082ef2d89041611f816b0476256c40d8104847f08ec1fc820f047e15cc84f423f847605ac22182f9041e01ac003816b04760fe484f94370c7e003421b80910c5a02f485290670ad6167447b848d009209e4a38881b047e105211dc45300d6083c010816b04de5b12107c0ed00d60fe4792806307ea16ec07683f91e4a3c1c221800700d631046278efc82d705ac229806b041e0084006801f0dbe0e7c11d8045087647bc1de82032a7209842bd83f9151a0efc866423b82d6083c229806b00421b7c2218e8f295a0fe41b0416b847601ac107800d02d601141de97a507f20fba0b5c23b02d615ac035820f08863a441fc8e8b0a22523c24385bb1cea561442e88352b1a391a0b5c23b001a10dc229806b041e00840488443000e18b405e801f108a23dc6438e75054a0fe474585110b3a523c24685bb02d65614024827910c61f84202823f85224d4a11dc45300d6083c01086de841f03b4714820f1e52110c076845300d6008477494ad103e21841fc8f2500c60fd42dd95851e0d083e076806b001a114c0108ee9008a5e9478a8f072bae3b5a003c0070475074e83890692bae3f1a0d1d0730292427a003c443041e024c16681d3073e115440d878925d61eac4ad8325082a026c1aa8003000e428c67e8d011f9a150cacd957721ce22340d1847308e2477438386190d3d074e10783f903a618fc166800d08a6101c20e881b0f12256c20a809505223dec216823e883b041416644158f12256cba19096880f101c10783f903a641cc1159066880f0b34107844305f10b36107845300d6008407696c504de3ba2107c407059a083c1cf845300d60084006801f0692011421d81d3040647bc2bd953904c22a341df906f21aa10460a49096841f114c035802101da003400f96c51dd2396c0488203008a083c2ff42cd859a101e107897486c33a2c40f886106c110164748e7e859b0b341fc845300d60084006801f0692023c02297a503a621142ff83ef8d8a0fa21a4ce691d26052473a42cd88a601ac01080ed001a007c7748e5b108a2342107d1bf0019074e4c880ed801a01ac0e9820f07f203b4229801f1882440211dc453001a007c3a5420f88a6003400f874b01db01ac0e983490152114c0768c41001a0fe400f815081db01ac0e9834904f200342d482cd039201241f791eb052608e407681d3001a0d242d4806b04f201241f782930476083c11c8fad08a6007c2ec81030c1503b6300832f01da04f4088851087df01ac0e9834918825b221f4d09f219a2f247f24349880a0d241f2c687214d0d26166834913490e7e0e4856525310d26166806b03a600342028e93054e0a4c7df90d51fda2f24853432583920b960b884dc859b19acb6281d300d6310444d42498d964072110c5f914b9074e110824903a6114c006801f22263ff47f84221859a11140e98249044202a4229800d003e01ac74b9119008a5e940d390d9077e21d4a63422184420b3612481d308a6003400f891d20fd08860e98249099e02a4035822100c60d5c00684370c5a02f4229801f00d63a5c43a856b011e0114bd2842f21b2187c2138f9684430fe42298221001909c60d08fce8493092413881d3059a01ac031844507ea16ec62790a31ffa3f32166c3f9088a43e484f86c9295909c613881d28493074c166891d04910b360e981c90152114c006801f00d60b341728325008a5e942b582b510ea0f3c1e2858117950c962c28e9085cb01ac0318357001a10dc22280a90c5a02f4229801f099e21d428883f5092212342dd858d02d6023c022842f006a187c06642cd87f200340358e8b008a5e942b582a7219a109c1448f8a8493074c222856b04921152138d0771ffa3f12124c81922ca074c83385ab03423f12105c4192039074e222820b00d6018c1fa85bb0cd6114c006801f208a40540cdcc4f203905ae229800d003e39a473a94851d2d042e820814920390036006806b02163a541fc90ff02d63cbc202911b2752447c11590a882d70034229806b0042410c2b5810b1d2a111422a881b10321e243e69165172e42a2085c00d00d60fe487f810b077a3cba085c00d08a601ac01090430ad6111422a800d08a601ac010904310421f040858ffd1fdd042e006845300d60084821856b021644447fd90d7091e3fba085c00d00d60fe487f804502162194797410b888a0034035907d07f243fc031840522364ea488f83f50b76313c854400d88a601ac01081d3001a0fe408582490c7e05ac02482cd05ca09e40cd827127521804288948f023e04442b585cb064a3e5c8f183490f1e1e343c492610ef21ef440d947f08aa446420881bb0c5e42ac75485931fe20a84459933d21b2081c4ed4349a79a3fc2192c56b023e114c0358021019e5eb409e819f05fa0acc7544271833601ac13c82cd00920fe431f805d08a600840e9910104e20e7c7c583250f12206ca3f90fb2b32020427f926a864b0fe4321419b859a0bbc2b5806b0456114c010819a85df0fe42b5832528e10b96006810b049205ac172806b00ba0fe431f82cd2dba0bbc229802103a60d243c4881b28fe10143a58f93222a50dc62d84ff2b32592a1a4c00d0216092416693cd19ad0bbe1cf82cc85cb00340858249059a01ac229802105ca) (q (ReplayFast.packedGroup 6 0x16ec94b859c82b3074c0ac8f2d02b215fc333804d011e197c2e2415984020fa47fd8dfb21aa04a47f683bf0342056439343e984020fa2364c70f1bbd0fa67fd8451054e102c6da87151bd108067fd804d011e197c10091bf0d920fa488d8703117643521f4c2a707fe0fa2100c5850e321c7c8f5818d00c60134047865f04011c9e5fc8c1a8e3f3fec32082a70b4e1c6e64687d926be02f238cc3ff12c11c560d097ae8dc31554b8741d383a63cb43338f2d008a023c32f857f0b8b1b241ff8f2484e3112462841d383a609c483d854f1bca4acc0d08dbc84e3171420586e083a7023c32f80450e2a5e9438c86c903a641ec13887951d36306c0d08ff684e31f3475790a683a7074c22882a707fe099c0a4827126c5074e1ff81d28e3316141f7814901791c5638a944b2b76529238ac58507de002c2d34607834e181cbe2466788163662304d07b0b8b102c6e941c383863a3a1a4c2a92309070e05a823b03860d24a3685c4869338a41a492ed0c12192e0298e950c963a42304cd911b1e184c15396552f8918060cf80a48bef0c442e993f08b8b09bc1a4c3491c510f4e28880632a810d261e983490b5209e434786090b76544438f8e9086930f4c38a92970b8a012430085110862072432f82a70bee38c435a84d1056a18ac2178e89069117de15385c50b7610c432f85712a2217dc33384b712a612f44a54667854e114432f87d50c22199c431879d1836067cb7b92ce87a738a402481c90cbe5b5c288929707a60ad497688231d120a9c1a4c8f5034e0d2238bc94b096212fc25e89451186533c4a941c3847602d40e1871728da09ba38bce290e2e014c9768c791ce65c4c82a471788a20a9c97687191b1d0d260d08e4e8013056400441c3847602d4714834908a21c5c347951103864a5c2dd871b0e3e313c73c471b8e3e39c20e1c3490e2e1a3ca8882a708a2070c74e8719834e149e1e294c683870a9c32f8e850f2a1e643e688350386069c29347178e2a0a9c22892970b761c6438b871a8e3f5f149968c6a8e3711444974719854e114473987178c26199c43187e129951c5674582a71889002e133800b00022a0a383c69108b9002e13382a700151b9e2b88e348dbf011c288929700c63bc470692ed0d972d3472146c98a224a5ca5d92ed10451b1671d8e912dc6391a2a7c0531ed604a401e82650f2503b60d08e46816b003481e80ed001a153c0b58f29016a1984b158286816b41dc05a8c791bed02d6b1591f929ca1b147cd8fa9016a3d72362d44b030a58ac3629076816b0a9c02d855301691b1688690d1214652847f4469d880243e22a7ce8f001b03b40068e5b0d3a153a34fc571063a220471a469d9dd208648fc86991ff60a9c6e18f6b07f652a234cd01518f2370a2a7ce5b0a9e3ba2035c31d1c6a1b643a0806a8a9f1a142a792ed0512512c0a98fb520723d8c5d3903e8d0b5bcc81c454f8a9e071a006c685210e15fc0068f6b0f2a1f3463c83ef1ff61904349c0bd2c1e11ca342d087047519163228d888cd7583c229465d84121a7232bc3ef08e6528405e406b80d614fa325c2a70c2631ba322c4011d15001e003931084fb001c13e4643800e55e2320c007219d18fe00390568c5f001c6c6461f800e397a206c007081918660038ea48bff001c89745f5800e44b22f3c0071c11172e0038df48b87001c69545ab800e34ba2d3c0072211167600390f68b1b001c8824585800e441a2bfc0071e4d15ce0038f8c8adf001c696456b800e34c22b2c0071efd15760038fa28ab3001c7d3451f800e3e82280c0071b4d13fe0038e3c8953001c7b344a1800e442a247c007226111ce0038fe688e3001c7e84455800e400a229c0071f9111160038ffe8887001c6dc4441800e3fca213c0071bc1107600390b8882b001c8564407800e42ea202c0071f310fe60038e9887eb001c89043ef800e41d21dec00721150e7e0038dd486c3001c80b432d800e41aa192c00721110be60038f76859b001c736423f800e4232107c0071e7d04160038f3881db0414076903c81c301f4a5d80e081db041488780ed020a083a076c10501da3a3ca72944b2c56061411f8f431f56401c89c868521d108fe32f94e504560ffc87c410581da08fc72d82cd02090bbe2058dc2859b512c14492ed02a63ed493382cd209a3bcc7b684a920bd0b3614492671f6a512c0c892ed059a0ffc77542cd854e0ffc7b2904b27ca40ba137ce930816362207dc55301f508fe84380ed82d603b410cc007207503b6076823a80172a0c161800b04321f6a11dc0071d1908ae047804500c6080210dd10f041f102c6fb416b800e440a082cdc308164102076c0851fc2102c00640bd800e4282035c8dd0a79003600380851be9001e035816b00ba114c006801f020a03b410780070436444a003c16b08a6003400f810501da0fe48809437090e083c2b5800728fa44647f881570cb9001e0038453001a007c08283f9220201ac0b5948f0b961714a1b832d00ba024410784370c5a02f426788f7091a42ac35f822b1f2e2ee4918930f1fe2063c75495cf21b108ae107856b01da05a404a81250f1a1ef4b18420f88a601ac0108105001a007c82240ed87f2041400380ed08a6003400f806b1d2e170c880416b820a114c006801f01da3cc2082c20f047e04140b5844304760e7c115947119d2) (ReplayFast.packedGroup 6 0x132405885c084db09b47c841a98c26136c7488e8b1782157c0d44367839202a40068049003a197c1b3848b80c6144494b8ef10d9601f21b3c059039202a400696d7094e122a117c56321f5016628787ad0152072405a800d003a184c28d805922da01441538c6e80b30724054800d016a0d9c1178c7b1cce122c2c9825f00b1146e22884b486cf0724054800d016a08bc00e87b70c1e54fc8b6813100a20d9c6888d1500be3e0a1b3c613054e17040588e85297a0d9c28d8664845f0124117460f8c1e13342eb460f815202c430747b78e3e44323d6d1110edb02749d2456387fe4452287c0a90392143c04980b5003a00842c685a70b96014c74180bc8a1f00842d3823b0b56170c28785ca803b158cb15801c8cd755bc518401d8eda158c00e866b23f65d942e587418ae61d041f7466b8eda158c32087ad1ed61e543e691bf017a3abc33547ad803a172a3c9c0c329d2109a3b6c5632c561db23bfd79d0e5259ca3b6c01d0b96169c7b587950f3648ec93a8861054e184c43d86310eba0b123aac0130179158e0e480a90ac60a9c00e845104221b02398c687017900760e480a9003a58ac01042618702098238cc12b28ed046e227811a8e03058c86d4179878205e22a7c55b0ed9066e72e819a85e7153c17946fd8a9e4a8a345c54f104d191ebd3801e896745ac00f436f8d16007a158c2b1174905e60bc836e8483191c120412f855202f200ec5630416012415380210aea04bc13c90dd08b60074b4082bb14da12f453344b189620082253c61318f6399c947859304be0164b68448b8c5a17041ff8d431f2600fc398412f809204bc117c48b1de104be0108575054e012432f822f056a29b453384c1094e12cc4f58a6514c604bc89145c19a4e348c02f8f8a8ac7082c2b185c10c8a08ec2ba939307c6176c10984511b123a547b587950dfa1e6a2e0c26f0ac70a9c0e184db009200842ba856304f254fc00e90dd08b65a0409882bb178211f45e784bd17a5158eb6b8c410cbe08ec258cc5f064e10cc34843618e161ce21afc475024e1ca40bc84eb104a20a43f987a3002203721a4c401203d09a6228834884170034085820b2029076634390228217396c006c10b001a0d8425881d906be1a1c153845104d208446ef4269854e11442b1938d0f1e1e1c930886122ca461c0288e0f0b823204134946d1f291706a3687008ac741e407d8fc486bf41dc02082a71a6634dc2b191110d1e443432f874506bd076673482a708a23a443a281d91ce912c638c84b1097e1704610938d0f0e459474d873ba22a43f46408e131f25170625f907b20f217044c444bfa21e308483b44b183860a9c74884c90a925b5c28885d5252d0d86085800d0aea0d8425884bf054e114439d804104224e4c3bf473b9ba600e49c9873a897f39a463c8d8889630a9c2ba845b0576299c25884bf14c627ac098847c86c3042c00683610e3309bc30482a708a230841088dfa86c30d843aa8e130f261c623d3c43318bd1e4e9c68c210f0e24dc87e47558aea1d543438c21214d1d56b608ecb0e750d861b085751d9611f45e082a71cd2050c74a940b17a20aec62f4701acd6445a300c401210515e6205910e8833132442688531022464c290849f19290d8670996d6849f51b474941a987ae1c84641410b8216187c1058360821711441f7823b004210649c6878722ca3dac213400d8216093c2bc81a909b6003480a80410eaa1a3ca8886010f2a121460d46018e0240520d4c60109b600340d48c790f251e9604e84588f2700e439d41a98aee4e4c3b781a900821dfe6298c570ac637f23b7c577030610c4023813123aa01f4b568b332ad23ebc57a41a98aee374c1538e1323aa06a48394579849e042c3b785792082197c6e1877d8dbe5b623b7d087049d170670985c08e9700842e5419b90ce545c07e410b8336042c6d284f798f23dca085c4db001a5b04127810b09ee049c01e90150e7618062bb939289ef136c00696c1049e066c08584f70e961dbc6e644f7ad8210c42bb860109ee1a3c22c44f788a213da300c0970f1e1e1c43086008e1b10047ba4601a2ca114443d826918361d0c300870c8ee71004839424f8336136c00683ef0ee6093c05e477387de114420c842683371c9c2289087202a1dcc94b85bb03351dce81c8e9b0e021e523b7c68f0cbe09da3aad0430e97337c66d85628e7733bc675856320f91c9e010821884171144105410b89b60034085872720f61cec6d5940710bd1cee39d8741824e00f239dc0411b9631b463482a70ac6386439d8df12aa6385c65d91471b791cee0ba91451bc91c9e08584db001a1c9c2058c211b411c9e20584db001a042c3938c211b7e0a9c39d95531bb232ec9f38db08e7737441e082c68e4f102c01f872718fa05246f347279bb63134624856282171c9c38f810a8e6334fc2b1911a8e4f405438fd08700411c662e0907a8e2b421c2c245c187fe41ca2a7c433003d0df605a81c306fa1c542a7837d0b821c566e9870f854e2d847b5403d807a014c132917e8b7304a42dc879e8e0712144f246638aaa198a004c473001202f22dcc4b10b71171609481250a010df61be8527a5da0a9c0e48451090a149a1bec04503a60df21f4c3550392068450e8d5314c10df622885a7040302f4bd2861b0c82002423941d388a20fbc05e8c4f06fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c7258bd6834702a40a882470386068c1ff83e483470544123800b04d22eac05481a30386114484f90fb043e1ff414882e9031e1cdc40e426984d2054494b82e50b76428c30d932f1fd1068e0a882470152070c25f82e503460ffc83d86ad214d068e0d190fc85cb09a407d82470cbe1b7a134c00b048e02a4153803d001a197c3718dd3056a29141488249878a0f3c530424781f651b4005421f8aaa069cbe287990f7a2224343909682a31584153815104d2391a0a8c2a702e21a1c1e2949d1f9903ee00580a90492024c07d816b18960df207dc00b049247ec32083bf054e15840b9949d08e5031e25b8892801700f422882e502a2002c6fe944b02a6062c0c68fef21ae44440d084cb0ac2031a005c2e502a210d4153803d043e002c65680fb289606348518fe91792434207dccad054e1b246f4400b843e054404982e5007a03ec83b8df70016512c887818b23f2434445d90f8843f0b940a88435054e00f432f80a90ac2087c1238cad056a3f6444a81a109960c82123c21f054e091ca25818b1fb209a61e294f4848f11446e98ddf0d5a09a462786971be505461728005807a02a412381c3000a4444a558c1b0f2a1f343d5809d054e544488b90a90c36466400796271fdd001605481c3054e114432f800506b2582c2dd8ddf252e02a4622815086b3216c43188610f121f849dc93650131091e123828d9d2a480473a4247807a0a34343824721510a363608d88848f0a9c22894c10f1e1e1c4309165051a582c74d82470b764a5c69142e5854e02a412480930b4e0b940b5837d1ff61c6c32042e5807a172c10f86412b6e074a124c731047500f6038800d0cbe02a4172870f016a136c153803d02763d8c23e812708ea0ad4573403d807a00343878f6b0f2a1f341728e5b019e092201ec00d0e1e3dac3ca87a1247600f41728e5b086a02a405a807120861a64bce902d195a3d8c3548fb481f702a426d837c807b003410c812900e20034172823b054e3dac01e879b07de49d464686411ff656dc07d42e58072014c5e242dd813a1172154c13b056a27aa14bc169012a069c16e878c850f024c17240fb82d604ec07d400588a20012136c15708e5001615480052c99093eb4f808283ab068423941d1ad0a2534818417980e21a1208dc40b08024132085c4750ae503ee23e96f50ae5036e006821881ab100420240b183aa4a245d8405988ea509a00ed339105a4984b35400d815202c4228865f10ea084400686c1016100360e480a90162024c3a5800d00b2007432f808928da1a1c0a883ff214d032e3438f7a8163016406a80b1019646fc638824e8197197c054805901aa0ad4058807128da0a04153866a8163016405891bf0162362402c80d5003a197c044946d2dad02c60e880b10152016406a81c902165ce4a7280cb1ba6046c6f440cb9bba36cc6e780db1b4502c632f80a900b203540e4810b2e72539405880cb01f609b408d90cd1f06457c7ec411b9d5e1de43cd87d1035a0a9c06581791eae0d0c08d41799d5e1f4495c817884db41cc7e2915f1ee5074632f80a90392042c06a801d29ca032c26d847d056a3e4443a94c281ab016406a81d084571574354844483a31d2c11d80592eb21d02097c4011f1503ee84f8f7b22be3f3206ad1bf0475032e02c80d528da032c097865f015221d40e8840b01f63fb20e8c65f015221d407d8db4835337ec1ff8df2825f03540658059003a44346fc8577081606a206ac01d0b1a04bc07d84728197072405480b50126003402c801d0042035409881d105220474174812b12aa21f40c082d50196524c07e85a50b5a09d423d83970d5625220e8c13101520a1c2bb818303fa49742a240d580b2072405480b501260034010946d0cbe035414882a7056a291206ac65f015200740e480b5012600340e88089054e024c06a91470bad07460e480a9016a024c0068059003a197c2c6910d011215dc87d83ff03534e4c88a40b1a3f208aa044c0491882122a02cc50f003a072405480590162024ca7280b5011237f488b8f95052e3fba044c0a9039202c404980b509b6143ca728059003a114432f847d0112198415a88750352530c27b41a989b611f46fc8da51ba6377c2648475128e0b2a044c0a90392024c05a94e5003a11440d4805306b213242a48089234e054c1368fa5212d02263098451011216cc27b835f03a10d668698f911ed611d427741a98c2637e46f48da5099215240d4426d89921ca4274882d24c25e720e8cc7920dd06a623a843c816302c400e91171d2a01646fe850f0eda444401c805303a23fba058c0b100b211440d482a7042106a622889628163016400e864b1b110166287801d039202a402c809329ca02d4058826d23f206a2136c0b100b2143c05481c9012602d4a72801d0cbe08ac0d4d1171f2a3fbc8af90fe8163143c02c944b02a601147f180a90392024c05a808529ca00742288613016247e40d484c904da43347c584750efd09b6264861308a202241eb95152bca20941ac41a9811243ec7f583b121a502c605481c900b2024c05a850f008a3f8ca72801d0cbe08ac309944b02a602c426485491b0e5b42058d0fb1fd6434c1bf90a480b300740e480a9001a01640588e95222e32047ca81311c2654fca5a40b180b20724054800d003a02243098367188254fc09881a904da) (q (ReplayFast.packedGroup 6 0x7560c78047252e14449d486ef0b9e17340cd81c50286075421886e7091a54440378d8283ab063c05481bf0a2a0b8c13f8591201a0a6c57f41c5831e0ba428a951100de0aa2019c2650f023842004c033001205ac2b084730342160c51240ed8702286a065c047025a56cc8e59570806702a492780330ada48843f240338b06002600481d5287a0f1483080bc80130024144802a8013169c01983c5001203b48308e74806700ac2b680631c1a4ea403183f3085a39741e28a8f155a29541e7838327660caa015c02b1f2a00cc7c792011ef500ce01581c50066032c7bd81e31b4a04a41e941e3a8960d7ca5241c5819600cc01584351f2215540d381c51b4a014c0949521264a1e5c3cc81530f0a1ef40f183bf1f062b647b982651c2107165ed92672da9032e065803300563e5471d81c52c8a3e3a0e2c4310ae23dec15191411f164b747c9927b1b4a4a5c22c83290b9a4ed43ea856d1295032e0158f951c763e44227895c806715cc015c02b054e44442b0812510963fba015c1c501960a9c092847d043e10d4134813b2dea04940548df70d3a37dc1e2840b18b6443c34685c7006600ac5754269854e11f4a2594a517b6499ca718bab08ea0f14545421f854e1abc13482970ac20494425821f1c8d0a5eb228e7484d304941be8e8e848f43e48a090a2843f4f84207859e838b0a9c092824702d5032e15380cb2222087c88b40cb854e071409d8125015211f406581bf090a2b5423a910d1fd2055499241c5854e0a5c092847d04d22f6c93381c513e211d45d541c5824a5b3c0e2910d0ac2212c7f541c5824a087c0e290f884d302a42c6816b034e09a214bc2a7052e4434748856127c2103c25a4297843e0a5c74743d38862023c3ea813b054627ac1bfc6712a210a9e153837f027604941e985710ada27d21e9c37f015204ec09281bf0e050a9e1bf82a6872f100420a437f86fe0e5c1e98bdb24ce52d21e9c39708620dfc1e985710f490f4e1bf9117052e3a521cbc5a706ff02a41cb837f2896529497694e3037e12141d8c3c5143d0dfe1cb812501520ec40ec83d306fd0f962b884cf25b602921bfc12506fe5b5a1e9d5110ae207642189297065219cc3ea80a507fa493c46486ff119d0ec609283b107ca016c09283d307d63a421e9c1a724821e643de962c8763144424380a91af212141d8979321490ec62aa844f2e1e1b142cf8fcc872f0e5c047843907621f541e99297017a19b433c82a314d50ec61cb83b10b1a16742aa844f09125b8c23943b1a7520ec20e2c0a9034e122451181c513e50fae8a090a487cb3a2c14b90fa87a7167405e82a318890ec62c68585089e069c05e82a30ffa4d8c1df82670c823fec1f74397824a08ec1bfc16906fb495c3c683678f7a51621afc57129c60f142b68a8c86b31c5c3ea4329a52e19b422c43218862460a172d10107fe447215cc0051d2d0aa6218818f1716360c373428597660a12153c5cb0ae611cc0d081550b721e7c95792b11c0909de2be92f084d315ec2b0857308fa049423a8aef038a2d52124cc3129fe30ca105d277269d080600284a083b31a34a8841d382a215842bc417597d605460ab8129007259e42f0400d800a15842cc800d2202047c0318e0c81c3568c85140dba3fe0262063c64f024a36b201ec40b223900360d085430f761782005d195298100262ce84df08e5001606d80050152002405a80930416031c005800d054e00f4228903d01c241041ff9039252e16ec80e861b2b0a216c43187cd0f3a1b0c8cc40e19ec600fc024868f0b5209e49c5894f203a2d24816823d02ea081c8a1403d801a001400480a9016a00f4049820b01b6197c10c81d91b8603843be904081c3407466e868f0b5254441f5903f0aa240b206dc0050152002405a800d08a2193482140098012136c23e800d0cbe02a415a8005054e530c7b14009800a0034153800901b647ec7da901d105640b206dc00b001200140068451018e512c0c58fb5203a0ca482140c7800a00f40068dc280bf512c025808f23f2018c070400b800a036a004c005001a396c343901c800b00240548527054e0014005803d001a197c05480c7024a0544933805f188a43e20a8c1250cbe017c6fb40cb9bee087c6fc40c7854e0014005803d001a36949338c451f15001600480cb25da02a432f800d00160024002815103860a9c06580c7024a05a430382a9007e11440e9911507fe43ec94b85bb214a4f14ac241d382d242948a2913b20f20f4c87d40cb815205440e180050012002c01e800d08a21abc6fb8f8f024a032c5d592970b76428c1e2856d2b0a07943e0886281973e3c01f93930a8e0f14b3c81e4818f002c0658e3a800b0014004c03d08a2172c00485a7018e0114124820102d5031e00485a7001615cc09282a7001a197c054823b018e05a402f816b086e181c2c687d5056a178c13b405f89b611d423e8a6301f627c2004c24902d6002c2b985c30b56017c11d8613007a172c22881d31ff600243204249801615cc09282478ac2212c239421f88ea05b4092928d00020494a9b41a3824a47f423440fbad3e0ae418682fd0279002e00580fb23f60a9c006865f01520ad412440fb801603ec21982a70cbe02a40a881c3048e0ad41348bab034615c410f83ff214e44ec0a9816f1c6a1cdc86a421f8ae243f41e2856d0de6) (ReplayFast.packedGroup 6 0x2204ac6f3139d00360008095001210c4000800d015a15c4015901d252e116419482a30cea0d62056c00d0002410c81f844f0c9902569d4800d005740748219141207100360008e5a80130864000c095001a000400280a90056002405691fb222643642b083bf10ea53d2056c095000a00ac0568ff11d2e0714889402b800a0254000800d01da0804054802b1fe243648558875179103eea5d810681db025400281a7015206fc15a88751439031e14896508167007c219836f0c4214b4299842f12fe4d5a035c01f08660dbc2be8458805710cca78400d812a0034015800500123e5c002828512e61e7c70a402b800a0254059800d0056064409d80c701520ad41e783c510ea2b92006c0b3005602540008005001a065c14a94a500d5003605980010876023c04a8201294a0034267815d2a21003604a802b0166064400280a9037e069c00640b3812a02cc015819504024bb407d40b3800200ac0ca81930e6e025400280a9040202cc98580ed1f2e001415c803f1fe248cc88040ed8ae24e4c288929700c616fc24886a30d4a174c1858751037a0292059c095000a3e5c04a80010056080400281a7015206fc0a9812501da144494b82b5028e5a7c71881110d725abc09e85d306721a3c0e6406b8ab2123c4b984548057025400280b30402512c09d806b00560c3c7cb402b80563e5a035c005012a000405982012896031c09d80a900d609a20a3c87515a502ce0008095040202cc035847d0d5e001414b8f9680d710cc03540b3812a02a40df8005034e02cc4ff814724590546310801f0866023c217944b09e6191a096c8e5095623b208fc223085d041e2888823252d00ce01990aa81f7001415c91191bfe544c7cb40ed800a02a409291190db64a8204ac4b3000100260028ff0800300040048005012a0efc05482b51fe221d41f440b3800a07847204095800a4362015c125055100361e2849a800300ac07d81d3001202540028001054e1584076800d02a237fa006c0052c8a404a000c0050012025400080fb008e416405980ed001a3fc2076c0051d76394c0d0810681673ad480584df225102b6056815b02e2394a056d6bd1d69000604a800901520004a199501000a03b40594001800203ec0048005025a047c05680ed9fe2068407683b0815b03ec000812d0159047e04a8009000a02b4059c0b3034217c44ff815b1d6902ce809900b2c8a394a056c35500120014054867d037a0e6c1da83a7075a144c66382a3078a29fc54a870507d900060028009012a0a340d3811f0366054c10581dd0f72000415190b70e9e4d1486440018f7245943dd8789016602b42278001202244f4bba8eb8836700140048095034e02a40df89ff01520ad450e81b302e21d3a153c005222503ee00480051f2e00140048095024a0a9c04a800901520ff407d800508fa0a145108a6303422432187c16d02aa402a154c47d050a2b3a153c47d050a27c214bc28514150a362aa856122790a1623a9112812b00ac04a8285086206448e14285805602540c8843100120a14035c4cf00d50a1601580950322512c09d80050012031c0548269837e069c4f2409580560024054809525da06fc002818f1d2e17c47f84095878a02520f0c005028e049472986e11d71025600480051f2e00240028125028e078404a878d0f7a076c0d08ff083c300140a381251ca606840ed87bb0f721eac8b28e050835069e0d081a72021051e0b481551ca501ae2b8806a80570014250800980120f3c0a3800903c200aa10fc435011e063434f41e1878a0a2439f81e083c710d404792f1252e144422e85290cda50e20a3c009028d07863d78a92824304840cc83c51ef907560cc81211411051e14e83c50fd500ce02980328013051c015800903a710d4bcf41cb9b123a442788e7483373f948a08fcc828f051c0cd81712c8a3fbc0e2c1a10a861eec0f0419b851a051a083c15b1d42041c0f041758afa116a0a3c0090336051c7478df71fd205440e985470d1a11820a3c0090056063c0a392ed015206fc24289ff0c8a055c5e38db4828f00ac00480a9031e072c21881c503aa06840ba815718aa316444189ff037e133c0a388eb17fd07566598db48397076414241c5831e0714142826e838b10c405484cf0ae2051ca88830f08f211dc03792450ada22a20cdc19b2222002401581c51d2a43fc7f7815712a1066e0cd8e8f01523fa49e6878f0f0e1de41dd90a306ea4cf20cdc56d005600240e280a9031e10c40cd84cf0ae2051c373830f08ee1cbc1f2874d03aa14fc0f1954b22462c8c0e541d5886207520f1c477099e011c29f88fd1f5e1f745ff41d58e5e063c023924f037a0c24064812d17fe03e449582e90b6d066e0158047031e00240e2821f015206fc218819b0d1a07540d08b59095a127c2558ad716ae2d4c5ad41d5815206fc72383c5090a4f3c5a88b59054212ac18c956916b5066e0158009038a066c0ea802b001207142eb41d582ae5b5a0e2c047252e144403193a90dde173c2e681c522f1066e015800903aa063c0f1819b0ae224820cdc0090056011c05481bf0336087e24996cf2d59078e0158009031e078c2b88a0e83c700ac174800903aa02a40c78047037e14540cdc19b0d1a078c0d08b0283c7078c723419b815206fc01584851602066c2558b0483c702a424286651fc9))) (q (ReplayFast.packedGroup 6 0x1ac00494a501620a640f0c009000201aca728145016210d40c28fe3289600dc8c1802b89b611f41408609005655bc51b84750a1a3dea015cddf1bf6241c133802a828b02c40358009086a05140f091830e7e050c0fd82811bae351c3d78b7883f700045d581e3808a512c82c81f525e107860a280b10012507c0004145816200240358435000206147f1944b006e05148c18dd71a8e41dc01590a2828b051c03540b18012023c03584350002198402681cd1b6e1cfc8d3815329ca11f40f081e30aea07ec0588729028a0e9454f41e383c61ca454f84751f223dec36a8f5681633f347ab855f016107ee390855f183a11d47c141e3a1a65f2c390882d24c2475c84b41e1800200240358661009a36dcb1586d0839b577c2f2842e839711d41d486a8828b1ca496f406b80d605141f780bd04ca14320a2c009000201340a28db702d6190423980bd054620aa0a2c0091ff601ac0b58473099602f430b855f0e421ea44268853028a4b520e2c5850b2a0fba0a2d19722ca0a8c74f814515f106860bb847509d9066e353966082eb157c571415d82ca132c1d79576825700842f340d18c2e4a4204ac401088101de4ca83f880b703441fa4009800200240d0805b0aea01dc04a8dfd00720714888855f025602a4854819305ee43fa095c09d22361bcc13581e0812b068403b805b0012000404a868d025605d43468575039a37ea095c00102564aac3c792610002102c88790a7099e167c8eb8d6b0e3a59c486a412b9bee10c42678ddf054605743c79261033604aa0aec099045a054c8cb925b109a586204ac1a100ee0024000805b0aea057404a81cb25561e3c93080010aea072c0f184010e42475c84f41e3800215d405481928397157c3908bb5035630cc6f4838d12ca2cd204ac15d034201dc004800100b615d404a8175a5561e348c9840b0395057602d8009000215d40d080a902ea05740c982468337475c0c18cbe82eb01dc10d815d82ea0022095cddf1b4a185c8eb829f0e3a59c46f44095812a37ea03bc0090002016c2ba8077013a4e94888855f155901de000800900b605742ba81a1038a078c03b824703361e3c930855f0e42475c09590a683373d440cd41cd8abe1c84095c6f3039901de037815d0aea384c031851108fa0d5c62d812b29da12448658057053601da0f1c00100120c9c02d41cbaf9a3fb204ac55f0401016e0d081ff00b6025411a9116812b120c11184010395016e00480950d1a06840009183183e108415d84610d06151c02d9117221a1c840d58a551586434c38487390bf61b1c1c6941d03f64e74552405b812a0024000918308421a3415d86830e861a042dd84610a8e307c0ff844f041643fc888805b091213240f1420b889e000404a80092306108434682bb0d06275c3a186810b7611842a38c1f00e2176c0ff81a10416016c24482db101620d429084c9048d082e22790f9081a167c4068721083206ac3188a8514d61fdc30a8344823b32046d2409583fe52d40ff81a100124ef411781cb0002421c5d580010992152404a83ff1902142c7c990d50262383c08381810c0502562a484c90002082c09880471c1e142c0418afd00c2433408e809504fd08d61f590fa8447113c30e420b99023e2a0ffc1a1001203b4000814703fe445c88d91110992152420593e11bfa384c7ca41ff828e07fc0e5805308164454105910e83ff051c1f180011c264a5c0ff82230cea53b411a82490eee3e42124c44f1902257211ac0a90de60dd4536422387c607fca768e1c81db1a34076420b9d06429a100c7210de609220ffc0010e76443a0e5cdf909aa377a0d0c0090002072c0d08e8b089602a4bdc80011d22122432296d723061a34843842105763a3c2af86810d0613242dd874303c75bec16d41cb9d2a002400081c51d1e072c2ba81e30d1a171c96e84210cfe1d242af872118661ce436786d70c09078e2ba8e8f04de3a4c709847d178253b485a41e196e246c461841cb9d2a071474781cb1d2213242a4844f0a22121c73a8f9d106608d429141cd956253fc55741c5828e0022067c0cf08ea0aaa0d9cc5b0b8e1a347af917b0c09069e21887d483430574b6b4193a5ba1a34210858682eb4e94000415d8d1a0c9a0a3d087000104ae2ba8b3304f5041e098804f030204ac174895f2ec603f46a780232d061b6402b83c72b521392076c45d08423352004c06b047600242d3409583024eea004c039012e1e3c93a926100e202f48a081ff0b3a0fbc01792790b8e45cca53859304be0022035c74b00010026305810325790006002800100124112015c20926de549499f400d84ce262a004c0010056041c00082ef00020034015800900d65b62036c855105901ae21a81e302e900ae004800d000202a472d903d00d64104036901d207200ac17b913b008205ec80a82f3205901ae00082ef0002396c006903d203a03b403590390eae44ea035c00908660dbc2ed851108b201ac294802d012a1bf2035c00d00d503b60008e5b001a40f480e82a3208600ac30b936b202a0124031807f04be03b2036c68d0b8e49e422e806d09c5044623a8f6281db3ed40b2919e801b0014000904501da0004006810784322f6c82040ed801a000400496d905de02b6a25818d24cd00360028001208a00341908008801b0004820800d00020bba006c00d22d6) (q (ReplayFast.packedGroup 6 0x72426d8b9c83c71ad426b81e107aa14f20f0c4d70e2210ba02fc6b90c560e2a002c05f000907761eb8df2836f144c3a2854d17a906ae3098dee82bb01c42b9812302b9068604c915b2ba106764b2809883270f14820416385d219020a7d33307e505162188506821746ecaf840c18ac20e8204ac5612b35000e001857e80ef158497d4003800605aa02dc5bb22d1000e02d800300ee08642b0810b0ae611ccacd8825105e45843c89025279a067c95d823a80ef000c0a2813b08fa086408585c50d2a2bc2001c219028a02542b780030b4e11cc05e84a10ad6011c02e809102b601dc11d95b725fe0fbc99b8eaf01725df43e8819f056606b4a3082ff0182211a03bc07705d2051e04c81870f1d025600182190942172c04a95b7029d05160a38219028a000c0b197970475058e085847d0276171456f82950475051e0a28219028e132c23941478ac24f842b94145800608648fd823b0942533405e407782e201da04ac23b0ac205c42e5812927021e343de840103ba581c2ce40038c82000c10c85a7017a051425040038006190410c8561077e051c04a8163087643bc022820323de09842bd847d02162fda0b1c641077e05cc0ce84ff08ea049423e8acf06962c9204ac219028e19040b985c5077e15840f287bb0b9615cc25080bd007611d404a415d82ba172a0a3c64104320efc2b08003028e011c11d843b21de080c8f7857b04c22a320a3c4a10432000c11d85cb0c82346c3dd87cd0816051ca0d415d87de167413280551c21051e03480910b0a02f4757874707de081c8f582930b521eca04ac61b054a025206ec1270951000e32080dd094202f400191a081bb1904321821901321e343de856110de067c444405b82d6016c06e814702ba1d2c11d8021030a526423e857307de11cc093847504ca05845678837160d05763a584a102ba169c0b1814f05d252643098e4707f239d404584cb07ae11243fa8187854a498493a877926360b0c3a3859319f5058e0ae92cb00d2513c0d0415d809608ea0a7c3ef0297177c05e414781ba12842d3874b0c2622b206ec05b01ba5ce411d40dd8942016c06e81470e9600e40958472828f00843a582e9052211cc01c818109960594bba878d2326157cabb84e70e3a11bc200839901fa16748e0886e82575dd43c586bb0ae50376239816500ef0fbc8a280bc80b7016c03b40d582c6053c0a5835b033e3cdc1a040778c8205ac25085a72f3a1ca4239884d10a6022c265816723264214274859d0a92513c2c6405b80b646fc03b823a812b1e843e6933b01b901de25080770e95000e15294e90006592203bc64125561e3c3bc869280b71284320814700b60c94166975908a60be406194e90659016e095802100b604ac320802100ee02542808793088502563208397012a551c3e787a30d52035203bc12b00425d6403b412b8c8204ac19282cd2eb2114c17c86cd030d04ae320812b0c32513cbac8fe90bea147ca50841c82571904010815d0c5e513cbac844302561404a50818682bb19040c9815c83434e8cbbe854a8327186c11d944f2eb24e8c1508fc10f9e1e8c11586570ae505760ae818780d2513cb0e8471080e21bc1fb8565089a15240cf883a82bb5d6473a41478c8202f40a38021073e0a9401c964908a5051e320816b17261e3c3bc8eae828b5e74ac595d881db284c1c68ac2807b00f407640d986de0272057c01f0b4d02a6b228dc28113024c26e82870ead014e0b88756802711cc3208729017a09f434d8012807b15d40c94033877e1ca41b640098b920972002c1e324cd0006004800501b2014c0f08033000202a443a8211089e44642ba93930079014e00480051bfe022402981e10012000400280a91c2604c40a280d920fe1b6c880804108964e343c39165015e067c7f884cb2d3644642ba81fd0302157c0db90d8828b014c00081e1001200143b7911281b30784000805329ca0512029c05309b611f40048005015203647cb4089801200146ff800100660784004800528da0b94258808880a700240028147222500ce0048001000a02a402984a129ca3e5c019847d01b30a1415a887514c500ce004800500a6000425094e51f2e447c06c8dff024e061c8d3803320fd0366004800500021284042804503c6444c7f191011fe2436422582f080a7002400280530e3a05140a380d91bfe444c955878d232605747f840d9828a0024002911f0356051c0028009222612840a280530e3a00047098f9701b211842a381a0828f000484381e080a707840298145013a00240028147035744040048005228242aa0a3c09d001200040028147222603647098dff25561e3c930872123ae42aa06cc09d001200148898f97050a0422065c1312a7d014e029846103c1014e0048001000a151c02980d9094215dc2ba81452226027488c91010e4212240d58c81155243647cb89df093210040c080cb1bfd03660048001000a12842bb80d8828b002415c40d9a226595c88f405383c200042bb8005001205140fd8e97222644646ff8053007203620fdce131d2e3e5c8898c81223107860028009094105162ba84a080d71b64232402b81ae0e72004c4b30056002403580b1886a0b72035c5a7005701ac0048435230602c40fd828103c200040358009028a539426d873f0c1207fc021802a83ff501c3908a4083f7) (ReplayFast.packedGroup 6 0x1b6320816f094202f413e91712755003e10c809507de001c250801300da18b40b1800f0c820efc163400f8c5a11bc14880bd02c600fc0b480490c36026c3c7878b24ea1de43d181db2332097c007820701bd01b601f821902d202541f78049000e1284009846f0b4e495c3c7878b0ef21e8c05e81870e8e0b5cace4007802611bc04a83ef00da03542b98219000e08ec92b878b0f4600fc0b492e3018611ca003c0071ff611f206ac06d012a0fbc06a823b2b6e001a06ac21901ca03543c740e5a79a11ca06ac06d043249d40e1805d08e6055c9e6832b0f1901b6057809507de004c23781c3012208642b5856f0b9602f406a806d1ff608ec01c80970f1e1e2c3c687790f461ef40a584732a3215cc0c7847708f2013c313812925fa10042c6859d0faa01a4281815d01ca278a0aed62f006a1afc103891f03dd052e7fd826d047501b606a809507de08640b5806d02e205b411d95b70ae501b6009821902d602bc05e861708de01b499c40d5857e02bc32085cb043208ec0b794190f1e200c13e96a6812b004c2378219012a15cc02180d5047605a404d878b0f46049411a40d5843202542b980d5017a010c0a581e50b96048c13280af003e084c009846f02ba07140a1828102762b6a0aec573024605743c187a1046b490c239415d838621cc0ae41e5815e070c97f82a12b461f440d682488297052c2e5825d0005052e0a584a0812b0354009846f0432079414480bd02d608d4416809508e508d68fd85a70c2e21520f2c0bd01aa084c009846f043208ec2398157046a007c14d81e5031e280a0f2c98102d503561a082190c8208ec0b7804101361e343de878722c21e3c3bc83bf038611cc1a2856d03ca04a42e587b5054203521a2c23b0c82067c38080bc868308643208473017a0afcaeb84a0857f190405e8219077e11cc05782bf018205aa15fc27d0386024421c81cd2601091e30b8bb1099659da06ac355017a11cc13e90bc802345842669617002203520edc163078a0afa0b1c0af09420a9405e409983861e343de932103b5004e0098098828f1284aec8163028d02662e581c308025c54ac4802e8027070c02e80210026086411d824701321e3c3c6927506571ef42b6898280030004333432980021a22192c00107b50c860008b908633000476e430f80023b5a17cc0011db10bde0008ed085e7000476f42f180023c12177c0011e0d0bb60008efc85cb000477c42dd80023bea16dc0011b250b360008ec0858700047a142bb800238a215cc0011d890aae0008ecc855300047a3420f8002083a153c0011e2d0a8e0008f1e853f000478a429780023bba147c0011e610a360008d98850f0004788428580023c2213fc0011e9109ee0008d9e84df0004796426980023bca130c0011dc5091e009823b004209b410c40dfac82037a11ac3ef228a12820b9c44d0699004e0098173004208641f784a1048e08d41448153032215cc239864105b20efc1b580bc848f000c009c1730386008400f92bb033e08642d382470c820a641df90ef245610e40a9801302d5091e0b981c3003e0fbc2d380bd25fe0a84ad187d1035a15ac9a480bb00ba024402287dd048e15cc124c24902d6097621c890e8493070c95d819f204a11ca123c18b114505ce0e1805d012201143ee91bf0ad6169c0b992bb25fe001c9a480bd033e0a847fd828f2b6e05ac123857310ee11cc10390250ffe4cf20b9c59302e5000e000800282e7070c8df85a7257602f40cf80071ff656dc0b5857308e640943d8926122e5001e0e191bf0b4e02f430b92ff05424aec0cf8021043219040b9816b051211cc003827d0c1a15ca0b9c1c30042086432083bf237e169c95d819f02e6004a123d5b11f5a58a411c42378d4e24e417680cc846b10e48f7422f8ac20494021822d88ea0f7a019c1730066200c95c882d10a63c62115c745089a156c292421b8002136c11541c3800215fa03bd3810f1a1ef403b41498046005c07c411781361e348c997ca820b000400f800281c7136c07181c3274a5444a52944b29c606fc1e2848516a1038e26d80b481c3000477440d180023caa062c0011e49027e0008f2e80f74b0402e944b008a079c68f807a80af37dc02b822300ba027c024865f1a3e01fa04fc22300ba184c32f92ff1a3e587c150807f251600dc04f906d1cde420c068895b057a11243ae9548813f3a3c9c6878f0ef2038202bcdf7020a015c89f809f21220524860409f813e015c2ff8d711ade086a02bc0010cbe000c04f805d0cbe4bfc68f977d266e0acc12c929700ae0314529910f0b7a0f62062c4332f42197c97f805d2efa0acc12c929705fe347c88783d90b7a28ec55a85eb0dfe2af202bd2ff04a60c1c189805d2efa10cc96080910092015c01a80e30522045c217863d0189045e02b846b018a03342048ebf06ed038e0248a55046e3eb431a80e312d610ba04fc0011e8a00047a1865f1e1a0ad40a48eff022e0a441498f1b013e38ba08bc2a5148904160008117020a3d1434780010cbe3c3415a95c2822f08b46fb946d2c7635bc6b8811721220114759938d0f1e1de445b4203a66e080c215422d800208ae32f800284470004794421b8092045a0fec1fd085d08460e480b484171974213415982b202d2100c6b90d4a169467c41ff86c21c2cb5941fd86d2078429e41fb8c5a)))) (q (q (ReplayFast.packedGroup 6 0x250c6e9416f854a186c2e5828d02de4b0c6fc8db5126a37ba0b7c2a51b862f246da4163862201944ab415bac3e37ca0a7c5531c4d042e0a7810b1b11053e6da8dc3029e015c036843502a25e7c6f481599bbe0a9441541519b6a370c0ad806d1b4a04ec23e8475024a2b3c0cb8661045e374a0a7c06d0ae20a246fc822b1b49042e6da85471b8601b408580570ae237e422695970e8a0e8a085cdc3299a377a082c25b0b7a2afa072c4352f3e012cb4940e3aa16475a05bc75103760392042c343048d010e00f8003051246fc0038573003e010c1968003001e114c1a1815f003e08fc00292d9077a1334b7393aa808702f42b98043001e0b6400f8105010a128410487470f9e1f1410b82650415023e038813a80f74cdc05b842a80370ecc282400f800a10ec047800f0d461acc312801b11ee053c32090d3237e1c2c217871302a213841b7868f00f60a04a7080e321b21d145bd8159021646ec5be93a30bb22e0c2ee8b7e82b32dac5c286f717050546007801b029e19048df946d2aad053e31286b70d6a1aac21d82950e5a196c0a791bf0562555a0a7c43b0e5a189414a865906de000a00dc00f0d661a8c35b86b50d56023c3f7400f801e006c53886408037001400782890036011402e8151010a15a405a401ba8da003c53891bf0502538400d836f1479006e8df800f14e24bb400d40b58c5246a200dd0d3029e038a007c00f0c42006c05a90d5237e053e837841121b102d6a3680b481cb0ecc871401b800a003c31097392a72005c8d48629000a02d421d9791016a0014a9c80172352003ca7c80052a72005c8d486230c423914bbe979723f65ce414a91bf12ae4b44189830705fe039400d868f0c6e090c1c88b3f16e65bf200dc0052a72005c05c801b23f60a5421d84970caa14c439997bd08d9039600286212a72005c4ab82ff017247ecb9c8295237e18ec8f29221072102d600786210005003e082843b011e10bc007838b016a039422e414780d2155a072d0d308ce1ae43538005237e0dbc347807b050216d4071814f04b61bdc5b940e3a0f6426c0b990f281bf255c03281c1080502d600297392a72005c2158311016a5ce42be8496816b0dbc4ab400f8876023c217800f21a251b48b580b500f7001402e92ff00f6080a05ac43b011e10bc00791bf0502538405a80df079e40b41e2856716d1037e002843b00ea136205ac43b011e10bc8b5800f016a15d426c40b58876023c002842f2ca6476c8df94e1050215f429680b921c65f4c00b82b327a2456417e83230dfe0d1a007c005087654e400b84d90b6202e2002c00f000a0a3a007c36f000a4c2400f820e800b001406f828d000a003c21a865f011e02d4a7291fb056a21d417780e1053e0c3cac7834301a22e1c47b8350816b197c15a91bf000a037c0078435057221d41768265024e2d748e38adc800b038c0e48093016a038c0e48293052a039400780e32c560014007816f0d1e00040a34005801e038ca72865f056a0a4c14a944b000a4e4c2fc81f702b2058c1e082f082c70a94194822081cb003c07282dc800b038c007865f000a0724149829502c60634072c2e501ca1b3417b418d852a0a4c007865f000a058c071962b028e06341ff8284831b0a94138882b05f1051e143817304fd038e070814700e2038c02b800f0cbe0014149829502de1a3c32483cf078a058c39282b510ea2f320b1c16305b905be984800e82c70bc41518271054d05661948a7481c7003c0a3809302b21a3c071415989b6024c0ac41478cbe0ad41498295001e051c13082dd05ca0b6c1df82a514c2324c518946d2add051e14a829f001e051c133826528da09ea0a3c47f0cbe0ad414982951462324c53083bf01c1003e32f800f028d052e00e821b003a051e0498211000d00760a5816302de051c21a801d05da2b646568153051a0ae4187812309961c842b383c50489062e000826e830f102c134416f82de0384a7282b882df05bc0c382ed053e0c3c0a381610755061e0a3865f09b60ad407094e5030a0ae4192847d10ea11d458b416f8cc2058e14f81472f3a213417782c9061d051e00e828d012602d4111814702960bb20a3c1291ff60a7c1df81c9003a18b41e794df1ff60a7c10f830f028e03420aec40b00ad052e00e828d0bbe0bba0a3d58f05dd007600e8071028e015c0e1944b0cbe00140c580c5053e0c3c1eb84492c0900760a381c32896054c0a5962b01c201c402b82b908ea00720a5c14700e2015c0e1944b02a6197c0028613018a034415c8fb9104a51ac18741478386512c32f80050126136c0c680b525da031406882b9061e112433140e581ca0982074c18b28950396a7282cc81bf52940e140d5886214241c28144818f0af41774099881609ba04ac20103a22e2c2d687ee80db07240034035a66a06942ad81de801f136c0014007800e000c007823b012a0fbc7fd8340801f086401a8169001e172c01c801308de3b0c3c587a32a3211ca01ac00f0b964aac2b9821904da1e3c93a809507de00d43208219000e01b4501818f000501b602782910b4e051c05e40358432003c2e594190f1e49d41df816f058a0a840948098801f001c04a83ef00260864007857300da070c024805d0942024405e861b054a03943c792750ef24664103803501e611cc0748157028e169c0ed825f018d) (q (ReplayFast.packedGroup 6 0x18492382bb0012096412a84db08fa011c0298081299e03bc07988d9025a23b446f954b0bde316c92540098386056c0a8806104a2491c12a825900120384707808301ee1a3c15d828f013a05fc15c40f788c207d40fc832501ed056e0e1807104aa0964128800902aa054484380e082a309440e4815082b3591404f415580ae0aa20a8c30b060e0c4c1888597049d052e070801f01a1051e0e192ed028b088c08ac28f023a1c84309800d022a10fc15d407782e201da099c165061d047608e809e82571004006411d8316136ca368002822b0a3c084c0050296027a082d77d0f9646a2071cdc7275a02ec05340cb84c60d4a005c171001613a2057c70b231d02ae23e8ace81534f4c08a8146810b007c070800505760a3c03ad4cd05dd007e00f87a700e9007e00f830f00ea021400f80a929ca0aec05580af25561e348c997cc815f007c146801f00ea02a470980c5010a539415d816507fe0c9c137868d01960a3c176914505dd02ae00f809e8153007c04f801f0572021403a801f08ea58ac08482ba8143132c0e5408787fe0312042c01f04464bb403a40658862133c0fe81e300be019203ac01f0385019697083e5061a1d4200fc065037215d4a27801f036a01d420f8519010a14fa032d44f003e000c0328deb003e06e4042cf4f016d019600f82d30005007e03291b9010a107c26380870b9611cc057816b003e471411d92ab02ca004c3c6846f23261c84275401f80ca021c0b59375010a11cc8dc85cb083e005c00f80a90476061405040a98ae600ec095401f810e007c057806502d611cc9ba80690c8202ac3aa4087810a107c03a4085810e15d4042408780ca4dd403491b90b9602bc2ce816b07ae1c84aae82a1017a023430b91d708e6213426582df232e1fcc32095a3257e0fbca4c823a810b06d41dc832680cb4dd40328069258637ac891801280b71b3c39c403f809a02442d0402780d221bca1b977d0232009a019c03f054a5922007c09104820512006cc5518b20a3402d8dff006637e4042835501c61a2c0078d89001a37dc0438dc3275a371c05d8c811b4a060409982e32ed603f2043c0e3010a0d5400780a8801b02141aa80e3001e362402d8dff051a1a2c31085cb0866021c62c8c55062a1cdc6fd8653044e00346ef40e3810a00cc6fc85cb1b6a038c0e98da5020a370c085c155006b04941e28034820b172c04280e303a636946da8087274a06146fb847d02c211d459840e3810a021c0198df900b637fc2e5828d18b231546c480a91b864e949d68dc7017637dc053811c815336240198df91b6a026e9e6878d0f7a565a042cde90b96026c21a8433086236246fe8df702f602146ef409b8b961174043c5cb010e37a404d90871b8602a43c787b101c65d0c6c440e3806637e414488e08153172c02d8dff006637e404d90871b86156c0438de907820364391868d1bf620c4b88409b80b637fc0438de901b237dc04d882d24c22ec46ef409b806637e402d8dff0a9a036449e8db4810f016c6ff80d906de00cc6fc828d18b231540438df70e42026c6e193ad1b8e02ec0538da50152214c8c98f5902c236d2054c05b1bfe036439091d71bbd029e1e4818102660b8c10280fd02922bcc8d4941d29f5026e02d8dff0b961a346fd80d906de00cc6fc96451b1219840e989071b4a05b431940878b96016c6ff84310d1a0a34a0881a88067172c0198de925da37dc0438dfd0136370cb228d8903a6054204dc28d0372016c6ff80bb006637a40438dfd0b96316462a92c3036a4dd49d6872b1bee005caaa87211bbe3f8c06b80e31b1100ce0438dfd00b637fc2e5828d06aa026c6fb8033036a15d49d68b271bbe054c042c0851b6900ce043809b1bee37f46e18567242e00ca04dc5cb00b637fc04d83c106aa0a340488431034e17cc2b884cf046219bc1e78541069e377c5cf8db48137377c6da80871bfa172ca888df7012b059c042400d8b2600346e9408780b612cc6ff405b812a015c02d81591b69016e02d85cb08660a34a3680871bf25e440d440878b960a3422d854708ba025402b865f0122144c264874506e2021c9d1948f286e0a842ea40879bf6197c14681051be5016e04a80571bfa026c6fc80a71b12021c02d87870339016e04a80570c260a3440995151be64e8ca4782a100b5029e04a80571bd2026c6fc84c9089a197c2e5828d0cc2374c6ef961f03ba0b2a04dc5cb0136362421a962b0216116a04dc09500ae37f430985cb051a021c04d8b331b6a132c0548dc32aba513c9b382a11be61d0c22480a72a9102a604a8057099637f4043865f051a4f343c3908502b5026e04a80570b9615d405440958b9602549768df8812b377c04d83551b6a172c04a8d8905123694ac794a11b86374c8df8f328137172c04a8d891bd219846ef81731ba502566da809b1bd2172c14680951bf24b0c6e195d71bbd025604a8dfd0c2605bc6e193cd2e1a1e1a0b7d0870b95026e2e59087012a37f43098dc31b6a4f343c3809b2e1a37e204dcdc3012a37f46da93cd0f161e8c0ab81a10e3a172c218930b0dce11bc0c7835d1b4902566ef85cb051a024462c8c5502de37a439b818d1b8636d40ab91451ba60a4404a8da5007e030c04d87870f1645843d192e91bf24c2c2379610831b37a439b85cb18b2315447f81892cba05cc21484d309a2) (ReplayFast.packedGroup 6 0x523c9d1886f05ea1b9203ac0050ae2133c0fe4065ab461f440b58b290ae5018e30b8343099a0a2c3e881ad029a057c2b9406186024c1202fc0010c2601a43a2814e80b3523c000405399ca014c3b487651811014e605876b187901462e280dc8083278c4fa81d713dd00f63748a00806315242648030807350dc000403582f600c601c90c4805b007c0ca402b800200ac0168045078500b6000802b086a007c006813b005a02e4871801727a2065c3308035006200f4b51828123064b4201ec00110de01044f3826500790106386826513cd00f6000886f007a10047e3403d800200ec43780610c0100c6000801f00560034016886f21c60a8405c801722b24f440cb8661052a054c0288fb5011600c401d80c3007a416c827901b20521aa41eb8209002900f600f803d20321c84050403d8692030c01d808b0412568c3e787a30eea1aa41eb9048806b04a42fe402d805610d422d802d0002007c0068129024e009c018c4011ec900b600f813b08fa00b44f8801f0a6204ec24f89f2805b4bc4015c01f032a1abc4b480010056007c7da802d001a4b040cf903d082e3d8a016c01f005617f400f802b207a007c0158111003e201c049819500e204ec055402b8126007c0158195006200b40064031803e024c0ca802b02e2245400092c1033e05c42b08f570996513425c80da805b05c400f807104e500ae0008f8f024a007c0498195100e00ac03883c300ae06e44f1804900f2444cb5790771402284c50482670d1a064a015cf8f024a007c0498195100e498a014c12906cd0076088903c803306e4970400b800a1ad402f4009800a15c40324005812200060e1801d28da09bc1ff800104de031400e86bd018a002400c80051c260512002c001003a070c1379393001215f4004814700e2055414780e1003a001403a82ba8013000414781c3210e070c00e946d003a001415d803504d10006004828f03860074000836f0bb64e94a88802d037e12143798b5a800300241478223018a00040e1801d06de188421980191c26144422c80e10052002c294852f0dfa06c41e289868017070c00e843308b2151c00c8e1301c2144402380050576014c005871d0ca61964119829103321452014c01d000a0aec176938d04ce0c7a004c02b02ba0314018802b0cbe176c00e862d00320474042804701f6144403192970052002400c8047003a00142e986b92e2e38c424a808104ae56fa018c0190002384c062402b80561c7c000402b818a102c0068511252e1bc432f85db0d62007400282bb0012174c070830f05de055caeb9145053e0804176401d803a00640158289057500ae015826f013e00740e18041001a4aac3c7878d10c21ef401881c902961004062803d051e21d40d54031801a070c070812925da0344018962c808300640e1876f01c2010414783c5018d01060e180190ede03840ec830f0136034201ac3c5057a0a1a00ec01d044500ae01a801d0056088a01ac01d0446027c0e4800107fe031418781c3015a0aec9e6878f24ea498401a85ed2afd00d68b982ee803b0074000809f00820aec0e18019006a5394070829f061e0304177401d813e09bc020801d057501060ac809f00b2052c17681330082045a02cc15901c2136c0e18059010e003408a8401018a00f404c4087820e006202cc159013e052c328829e80a7132426582f2806b006407481c28033006401a82228033014c00681c3003211742198087013d014e029809880330064052814706de0034029801f0572061c091816d013e01641778469269a475a052c0a506de021400c40a5813a021e15c8475010e014c00c8513029609bc2b0812526721bcc41483ff102a031429b84c480b31c8404f40538032007c07082b9014a0aec02c808700a50296002801d013d016600c801f02760ae400c8513006a11f402c814a803300d400c8222810f070c0a9817728960aea00cc03500320ae4052828f01a215242648109010d029615c80d1006a00640e180a50c5a320415d8435019e054c27e944b001a310c2c98321080206cc06240cf81a20ae40528fb9105a498439091d705dd0296068854909920ae401a8019013e0014043d3d7057500d601a802b8056038201ac087014a0ae404f80d1000a00d2043c2b9014a0344043826f003a00d601a82ba803b070c00e8bdb051d021e06782bb000207240e180ad010d033e15c80a501a200d60b48035061d029697681c280c31584116405383463c72004c00904a20c2c1898307258d002600480a4803303cc11140098386014c004825100c20bfc18880712d3e007c00c807f009200ac07b8e3109321a9c35c845b18b616d437c843302aa0c8415c8475019e12f461140f78dfe0ae46088475044503ce23a82b88057421c0e1401983865a7c0fa944b001239742bb801f00320944030802b08ae01fc02480d701e6164413740f3828618d43b8842e8057070cb4f81f528960aec0048e5d0aee094401582c3055605dc509401984a2018400c807e80a701840e180531c1e421c23e40ef8d721a942404053814a014cb4f40a584a2020a029c0530386094403092470576002412a830b062201c402381bd0102533c07780f3084603dc096851118b6473c05282b70dcd04b6891812d02a2055c2eb4151adb209a207bc311052e055418c85cf02ae448c096405384a2))) (q (ReplayFast.packedGroup 6 0x10d49e880a300ce002c0498099031a06440158f81218642fc1158fd2813300fc03f8067002a02449e88435014604ac1e783c5151e04a42b689ef151a050419e83230b35024e05781fa801700fc03f8067001610d405193d1002a02c404c8093015202be1c0838d0fcd02a600a803f00fe4f4400580670132024c0fd80b081330a240c8808f079e0f144f78a61054a193a049c03f00fe019c0058435002a024c0ae83cf078a29fc53082a521d60d0c80540938cc20634015809901263f2a04cc5df2225024e847909304563de2033c067002a00fc0c9903880cf00fc200807e801700fc03f8193002a05e401f800b00ce57c40d0809100fe00540a0807b878a4c32005c1a127a210d40518091007e0054055812302e6037403d946725a20c4c129800b0132033407280932c8e168c057816f2d02166a03fc43500ba04e40228123230601f6968807e807f005421a803f00fa017409c804501564f44051810d0322053405c81592a2202a4338800880fb00fc00a807d018e046c054d1a7009a0a2403480f3019e02a4091812d0266070424b811901f6162c1f840c7802a00fc03e8661234e0a24047843525da4c2422d84f324921a441e280c70176027c030819c80fb00fc144801500fa55bc0a1808f01be30142fe8ada81bf01f406f403f802a0384072802b007e55bc03e8107025211f40a1801d180a2dba083c08f13cd038600a804d234e19840ab827700564c240a881070e7e0f3c2cd40b9853245640cc8044807f10d402e80450156048c051810d0381005621a91c5210e005401f80b9002e0114055819f21463dec28b8fcc817310d4097403f886a471400f803f0172428c7bd814521490056843801f016210d4070801509fa054c05c869d032e058426484cb1fd5065e21a8bea82c31c8496b91d6817310d427e804d00ba04e40cb80ab024602e40d44015a10e038421a91c5003e0054022812f81463f8c14c40158b661dcc04682090d3a04bc0a28feb21f6030c35483d700aa00520a2c475080215242648fe502c21472070c43501c100fe00f8435007d03860c98078807f13f401f80e1028906a696881e7010102e621a80bb239213f402691c500ba04e405580a103ce07ac0408497017225ac0d44199aade01f45174157886a1c1a09ac135033202020a2c133092d04de02481370019044e19e814081f710c427980fa821b0c04089810d028a020410e81568353031400886710d21069619e833101fd04860d28121003e396a0d2c01f25da06920d3c29d14050696036861e83470cd40a041a185fe0bf415941978092065c03f413980ba0292038c071027104fe038813e833b01c4141407d80e20a02006c07d001901fe03f800c8103020400640838106003209bc137001904d609a800c833309d4006419784f20032098c13100190116022800c808f011c00640498092003202ec05d00190196001806482430724090415b8cbe06da04dc6d901350556218815a825704ac0aa4075886201d2072c0e50005064e07481148167007c059406b89ea01aa03ec05d00f901fe02e807e831b074c001418b8e96001a0c3c0030ae5060e00184a882f75394001408180ba020209dc33307a10146001807100a104ce079867500b104b6079843106fe0562064c02301920532095c16f016d04162958533020a02b2083c8672a2e3974bc69507044a03fa075cb9529fa02b2017c431025a0452010c0eb0019004609981728007000c095859c8007001c01780e900060084006801f00d204ec0c185a70b1a128411d801308e6184c955817b0f0e004432083f313be515c8e7895f020e3fd41f741838306007c03480bf07e6061c0509337020d061e21b90f1092a516c23380c4817f007c05f4185872a0e4c174829a82ff00141c9402f80da1c9c017412b8256001a0bdc021087e003209dc04b1b6d04ae010812a81cf072409d81cf151a039c4fa413b943e2794073c14722e9024e04880a502e6048c968831305fe024c073813a81bf55bc56640a7899e24ca000c0a70001032e06f8000804f009c000407b80f6000205ac0b50001001600280ca816f02dc0004011802200020b9c957000102a600280a90001038e0718000815f0014057403f807e00020b8c00511ed003e007800082df00140f04169800a07fa0b1c5350001057e002836082bb00140e6411f800a047a0adc0050d3d056600287d482af00141254155800a0dc20a8c2e70001053e6e38000829b10ac000414b800a22120a3cd770001051600288768277001442341338d160002096d4110001049ebd88000824b5f4c000410f821e0002091d77d000104760dc800081d703ac0004117a62a000208ad61f000104469e98000821343d400041079d520002082c0050cf503ee002943881ef3e2400040f3a7460002074c87300010386a41800081bb00143ee40db800a1c2a068d3ad0001033e4378000817702ec00040c78fbe0002033c06700010316002842e81830abc00040b9800a08a202ec05d000102b68718000815702e400040a5a3520002050c1af000101a60348000813f27bc0398a348033000400c85348137001427c83608133000400281048127000411e92bd041a255a048c1630001022e0008067049a46a2043c2ff0b11006e0028001055a006c871402980521e32042c56d2f5501e60008005286e) (q (ReplayFast.packedGroup 6 0x295452c8a57243e23e400a4005800a019402a802e80670024019800f003500ce00280390066292201cc0030012295422b8a4f08661dac3b48a5706f62962019cbad00ca00be19a801593d228bc0398082801f04ac082874d08be052c33b853901590036219812b020a191a002c003001200b400f800514b61bb44eb80eb003603440a78433272a29643d783c907222924198876714ad00160018009003e1d0c0068a4f000a157c52a910d0d1a1d14889400d801a295c3b08a4903f2130c4f4400d8012295400f81032a0e5e345238239145e294410a96c320f21a343a2907e8013000c00a4007951e03b43b48aac800b293c52d875f0ec61d6c52b8a4906362962001c009005e001400380030322063c71d8e4702163a442678571001a00ec0078005031e023c017812902a6001c2b683c518322ba43dd80d50f4211bca8c4003805e00340948009000a054c001803900663a5201cc02f001e0034144808f007d00ce09481211cfe3a4420580850e463a4c3df88310a9e100474b80e91d150026002800d25561e343de802f02a63062002c007001e0034019808f021e0a240a082ff05fa0ce4004800525da280c51780cb04d629543468e64800b0024019800d001e001c0878141065e0bf40d1838f08620012004c033001a003c003810f02820cbc17e83030346023c144800300720a6c5c5804f0012010418e80c902010106218802d08f2189c06284f502fd0026006800f000e043c0a082fd05fe000c1598111015a0024b5c403980660034007808f0512000c14e403380660034094802e806700cc017c007001e00340178178806700cc0038431001e00fc02089f50ae2006c4fe803900ca0cdc1c189f90eb227ea020c00f13c600cc00384310a8e075c02080e705d6019471a8060806700cc4f4403f879e00e61e289ee806700e4007803f148e280c01983cf14920d8c816403f801e001c2188003079e05540818a490036295c3b08a5a8073003c003843113d200e401f8a2f0206015452b8a490ec2296c52a8067025500fe039800c807327a401c83990e6a00fc37d8a570982293c27d83dc807f001c007800d00e628bc19d8a57095e13045268a4f0ae201840934039800e003c032833714ae130425784bb149e2934525857128ae049a019c1290019001e003800f800600fa006c18b210e062c006805d024604e4218802d230605cc968831301060084b4f400d8862116c2b8805d024602ac00681388007003c024800300d21a3c9de40138816100403c90fc8007003c0098003011e0144019858113ea15b42a9903e8067003c0098003011e01a4028843702b218e44f440138066003c00980690d1e506a009c06900661a3c00f80390026515c0674033803e01a41b78715210e000c00983cb007243c407785f6801f003c843818a8033011c040400f80d20dbc08a805d001e01b4034836f0c7e407430d82a5038e006439b805d086e00cc0ac8171016e048c0b980050c72021c1c88103174500ce034836f0c7e112481f84891bde1d142a9885d1f6a20d4334401980ba010c00c806906de003c036863f0c8240747da80330305003e034836f001d010e034836f086e010c347806f00ba011403c800f815602d4007807480df010c034868f277a0126034836f0229006621b806f00f25b5a006d6b900c2003404180492be9003e03486f12e4e029c00c8463001d01be034836f0d1e01bc08a83f880df01a4347899880d310dc22e80bf000d019e00d866f02b101960a383d080ab051c09d404580ba02ac0918139008a06a49e8404d808e04c4006402d80de00b4218845f00de00b49d283090ae2013402e814c809b01bc01693a505f60c240a0830507a201bc66e8129078a2baa016c02d081610046a081931a4900b602a804d2f160bec02e80dd01560114023802d229e2a5c03294f7095a27c2032c05d0156013403781eb08c10156032805500ba011c06e405580ca0134bc5806f05f60c2416782d500aa013c07f886d02810156032978b05f60c2416782d500aa050407f8017009602ac0cf8d35190a01dc66e405580ca01340bd81811a6a007c6428d3b19da05f4689404daf1601bc167804d00aa5d8c07e80172cda02aa02ad78b05f60c2416780651416015409f8063196d019669a8475196d015602e80dd008a035a026c2fb06120b54167978b009a04f402a8cb700c600740b68d3480c729dc06989f080ab0bec18482d5059e5e2c026813d284a32da026c0fd02020504023403fa10e002c2d3823b017a185c0c5801f25561e3c430858d007e12841528dee807f062ca0d818b081603a42c240158026000c23e400b8016005400380bd08e600fc02694991b6e190404a816a807f061c0038473003e16340c5803b017a000c1f7820904ca00fc2ce806901e6033c09182a1033e568c03180650f9e465c320843903121f1442687d9000a085c16082d7076e58641c9403f8412061c00384730186007c2c6818b007602341eb8055088e1dd43bd87cf02d6568c6db82a1002e029200ac5a7001710d401f9183007e01fc00a84350016005c02680a502460684968806702560f44038407b84ca027c521875d0ec2290451f80db00b501c60388265202901c65218a350ec21d7451f917d1481019e01f807f002a002c0258091002e02940d0807102460f4403d400b8162) (ReplayFast.packedGroup 6 0x3000a003400f8001028e001c23e8009070207a40f981f7079a049c24e4009800200340058009086a03dc0f8845a8017000c003847d00162f04505800301ad002e001800d003e001c005847d00020014007910d1f1e154c5e181471ada004419a94248023000c00f8009221a051c0168109029e0494075911303e24f0a007c003000e11f4006801f001e3e440bb8912801f000c2af8009001a007c003800b000200140168c81001e3e5400883c90522053c7b98f7b09463e5a008c4c9000e00040a3800d079a3e0c392803502fa04dc7b9400f800632042af800d003e001c0058001000a18b43909473001e0f2414e400f8012051c00f802d0212053c09280eb1f2e07c461b400b800634f469c8c87190232e2003c0030002001400481471ada00340bd8007001618b4a39800f0022004c37586ed1a72321c66281650ba1004e00183c902f6051c0168109011604940f6829b01fa1c6402786dd1a9d00460bd8015034d003e0bd83810539002e0a38d6d000e003c1c081e9084a46ec05682a100160364af8400f8012051c6b68007005a003c0f68335021e0494593831707060dcc078400f8006002400f80fd02922bccb4188bf014a0a84005809d086618e4062400b800605ec004801f005a117c21991172222056c88f80e30539001e0a381f703e20f840a480aa80030024006800f000210cc00384570016000c004801f005a2b0c29d80f50f5e1bac07180ea8017000c0048001000e115c006800f086611f456187af003e14ec54d80f5020612e44eb839303ea27da003c003001a0024016801f001e00cc07586ed029e000421a800508660a6c06887530d6a1a8c3598af3053a038c170800b01ae001a005c30101d610cc33b868d014a005c01286f70b5e08f419c8b0c8003003c006801f0036166c0068009001e000422e80030da61bac00f8009005a541c005814f0dfe5e3c3478059013a058c008872121f2444c200805680232aa424f8a9e80170cf437a80130105000600480050dee000422e80090d1e002c14e400180061bec19d833d05fa0bfc37b81030dd6003400f800900360014016803b00225e343478001013a116c04180d7007a07ac05592bd00f6000c83c90771cd21c84018401188ba0022007c009001a0014016800f0dd61b3c8be94ff00220064a36800305fa0bfc39f8001071a035c5094019800600ec21a80db0e79004600186cf07ce1924b4c845702bd003e0018009001a007c01b8005001e0f9c3249209033600ec008805d027202ac05084950032115c02680d7166e129200cc0030c92066c08f867102d10046001800d000a003c904803b0c9202740cd801f006e1c74008811f0c2218c442b879125563a3c7238e910802132c745813300be3a5a008c00908ae0de2007c01f006e0d92006c003000a002400c800d007610d400e800f0022482406d873d0d9e0d92008c003001200740158435001e0044025811d0046166c08993090b36541c01083c5013d008e004805d027201040558045007d008601381788023002401d8010803b000c0048435007615f400d8011803a00ca006c019001a004200ec00324124e4439f401180060fec0ea400d8032001400e802f004200e40068011078a2a4c5478003013a1c847f484dd1d1e00a49e640118006396c2f48fb5207a4e840448174801b001400c803900120074017800d0066166c008946d0dfd004614882ff067a010c01180ab0a5a0042011c023002e32ba021c4332efe545a01cc003003a0e341c4803911f245f407e814905fe2bcc035801100b500e60018009003a00bc01c8389071a008408e837906ca192422b809b01b603f4911814106722d8c14d403980060e241c6811d005a1bb40068709016e1ce405d874d0db21b5c18b829b01fa0ce45b14021801200b401c86ed004100e6004804100ba02ac09c811d005a010c02280390166191a01cc04700720a6c09a8116808b163c168852d08ae19c40624043808e00fa020c02d0dd6008201fc05d024601f409c403980061a843558738805f007401780030afa0de401988f9020645f41c6830102920532017c003003a0024064857d003603ac4eb8037005e10cc0c2829b070e013c01c875315e603fc08796b9028202b40d2867700a500e61da80c1015900be0178138803b000c0ca80030d5e007201bd4b70d8e02b200ec00308fa282450583c5003900ce0198a9515261d6c546403380662b2c3b48ab280671d743b18ab08033001400494e3028e0f3c03280551ada0e0c19b8335006600dc01f8039000615f400c8347150e09942b69014807f00e406493ee80770a540054039800611f42be85d1150e104c2b6801d00c63da201bc003001200ac001800529c6002402a83cf0706019419b833500662a840a38d6d010e2c8c0c6814901fa00641a38265006e353c07c86dd046e00e45438089007d00de00294e3001201541e7838300ca0cdc19a8033031a00641a38265028e35b40a480a505420edc01b804f058a1f6c3c4803a807f000c72a85671d1d00ee04b8e68807302ac2968011053500ce0018065066a051c6b694e3006600ac001814901fa02940558af30a66303c23040338006019419a8337164615f419f8e62805f000c004857d01d619dc2304015800645747478e4702ce39fa002c03314b60014524875d0ec2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40384 : (runProg 6 (evenMask 217) (s40384,get4 s40384 0) p40384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h22 h24 h34 h36 h38 h44 h56 h64 h72 h77 h85 h88 h98 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R Z7374 u77 77),(R u1 Z3 1)⟩,⟨(R Z827 u72 72),(R (R Z4752 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5734 u56 56),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2688,Z6848,Z2688,Z2688⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z3976 u8 8) u72 72),Z7531,(R Z191 u100 100)⟩,⟨(R Z1038 u88 88),(R (R Z4840 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6052 u85 85),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z2855 u103 103),Z6983,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z510,Z4244,(R (R Z7739 u34 34) u98 98),Z510⟩,⟨(R u91 Z1381 91),Z5065,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,(R (R (R Z6411 u34 34) u85 85) u98 98),Z2371,Z2371⟩,⟨Z3105,Z7090,Z3105,Z3105⟩⟩,⟨⟨Z709,Z4528,Z709,Z709⟩,⟨Z1540,(R Z5412 u56 56),Z1540,Z1540⟩,⟨(R (R Z2486 u108 108) u128 128),Z6702,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨Z3351,(R Z7221 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R Z7415 u85 85),(R u65 Z24 65)⟩,⟨Z913,(R (R Z4775 u8 8) u72 72),Z913,Z913⟩,⟨(R u101 Z1892 101),Z5802,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2729 101),Z6886,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4006 u8 8) u72 72),(R (R (R Z7589 u34 34) u85 85) u98 98),(R Z295 u72 72)⟩,⟨Z1148,(R (R Z4875 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u44 Z2226 44),(R (R Z6131 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),Z7006,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z570,(R Z4316 u22 22),Z7770,Z570⟩,⟨(R u27 Z1398 27),Z5127,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,Z6526,Z2403,Z2403⟩,⟨(R u64 Z3172 64),Z7125,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z726,Z4620,Z726,Z726⟩,⟨(R u27 Z1572 27),(R (R Z5460 u22 22) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2568,Z6750,Z2568,Z2568⟩,⟨Z3413,Z7266,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R (R Z7449 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z935,(R (R Z4797 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 Z1960 37),(R Z5871 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2790,Z6915,Z2790,Z2790⟩⟩,⟨⟨Z406,Z4060,(R Z7620 u85 85),Z406⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R u44 Z2242 44),(R (R Z6242 u77 77) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2948 57),Z7039,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4376,Z7840,(R Z616 u108 108)⟩,⟨Z1447,(R Z5188 u56 56),Z1447,Z1447⟩,⟨(R Z2432 u103 103),(R (R Z6554 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R Z3210 u128 128),Z7158,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z773 u77 77),(R Z4680 u56 56),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R Z5505 u22 22) u56 56),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2618,Z6782,Z2618,Z2618⟩,⟨Z3475,(R Z7304 u77 77),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,Z7480,(R u65 Z117 65)⟩,⟨(R u24 Z995 24),(R (R Z4815 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),Z6000,(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,⟨Z2823,Z6940,Z2823,Z2823⟩⟩,⟨⟨Z486,Z4136,Z7701,Z486⟩,⟨Z1344,(R Z4959 u22 22),Z1344,Z1344⟩,⟨Z2345,(R (R Z6312 u34 34) u98 98),Z2345,Z2345⟩,⟨(R u121 Z2982 121),(R Z7066 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z678,Z4444,Z678,Z678⟩,⟨Z1510,(R Z5321 u22 22),Z1510,Z1510⟩,⟨(R u44 Z2448 44),Z6616,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u64 Z3271 64),Z7191,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z801 u8 8),Z4732,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5582 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2651,(R Z6810 u85 85),Z2651,Z2651⟩,⟨Z3551,(R Z7349 u77 77),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z7385 u77 77),(R u1 Z9 1)⟩,⟨(R u1 Z836 1),(R (R Z4757 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u36 Z1837 36),(R Z5747 u56 56),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2696 u100 100),Z6858,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z3984 u8 8) u72 72),Z7540,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1065 u22 22),(R (R Z4847 u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u44 Z2175 44),Z6066,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2886,Z6990,Z2886,Z2886⟩⟩,⟨⟨(R u27 Z531 27),Z4264,(R (R Z7745 u34 34) u98 98),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R Z5084 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2377,(R Z6426 u85 85),Z2377,Z2377⟩,⟨(R u121 Z3132 121),(R Z7098 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z713,(R Z4540 u56 56),Z713,Z713⟩,⟨Z1544,(R Z5420 u22 22),Z1544,Z1544⟩,⟨(R u121 Z2523 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3373,Z7243,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R Z7420 u85 85),(R u65 Z28 65)⟩,⟨Z921,(R (R Z4781 u8 8) u72 72),Z921,Z921⟩,⟨(R u101 Z1901 101),(R Z5819 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),(R (R Z6891 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z300,(R (R Z4022 u8 8) u72 72),(R (R (R Z7594 u34 34) u85 85) u98 98),Z300⟩,⟨Z1164,(R (R Z4881 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u44 Z2230 44),Z6140,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2934 121),Z7012,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4328 u22 22),Z7785,(R u44 Z583 44)⟩,⟨(R u27 Z1403 27),Z5141,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2409,(R (R Z6536 u34 34) u98 98),Z2409,Z2409⟩,⟨Z3178,(R (R Z7131 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z739,Z4644,Z739,Z739⟩,⟨(R u91 Z1586 91),(R Z5473 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2580,Z6759,Z2580,Z2580⟩,⟨Z3441,Z7278,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3786,Z7455,(R u65 Z64 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),Z5973,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2794,(R Z6923 u77 77),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z434 65),Z4094,(R Z7625 u85 85),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4902 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6262 u77 77),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2953 57),Z7045,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z639,Z4388,Z639,Z639⟩,⟨Z1477,(R Z5213 u22 22),Z1477,Z1477⟩,⟨(R u44 Z2436 44),(R (R Z6560 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3251,Z7163,Z3251,Z3251⟩⟩,⟨⟨Z777,(R Z4696 u56 56),Z777,Z777⟩,⟨Z1644,Z5521,Z1644,Z1644⟩,⟨Z2627,Z6788,Z2627,Z2627⟩,⟨Z3512,(R Z7312 u77 77),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3841,(R Z7492 u85 85),(R u65 Z127 65)⟩,⟨Z1005,(R (R Z4821 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u121 Z2106 121),Z6013,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2830 u56 56),(R (R Z6949 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z492,Z4168,Z7719,Z492⟩,⟨Z1350,Z5005,Z1350,Z1350⟩,⟨(R Z2353 u38 38),(R Z6350 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7072 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z682,Z4460,Z682,Z682⟩,⟨Z1519,Z5366,Z1519,Z1519⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6621,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3280 64),Z7196,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z806,(R (R (R Z4736 u8 8) u22 22) u72 72),Z806,Z806⟩,⟨(R u36 Z1773 36),(R Z5604 u56 56),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2661 36),(R (R Z6829 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3568,(R (R (R Z7356 u34 34) u77 77) u98 98),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z7390 u77 77),(R u1 Z16 1)⟩,⟨(R Z878 u85 85),(R (R Z4762 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1880 37),Z5793,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,Z6870,Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z3992 u8 8) u22 22) u72 72),Z7554,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1139,(R (R Z4856 u8 8) u72 72),Z1139,Z1139⟩,⟨Z2214,Z6086,Z2214,Z2214⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z6996 u34 34) u98 98),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u91 Z548 91),Z4284,(R (R Z7756 u34 34) u98 98),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),(R Z5095 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2381,(R (R Z6493 u34 34) u98 98),Z2381,Z2381⟩,⟨(R u121 Z3142 121),(R Z7103 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z717,Z4548,Z717,Z717⟩,⟨Z1548,(R Z5432 u22 22),Z1548,Z1548⟩,⟨Z2537,Z6728,Z2537,Z2537⟩,⟨Z3380,(R (R Z7252 u34 34) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,Z7438,(R u65 Z32 65)⟩,⟨Z926,(R (R Z4785 u8 8) u72 72),Z926,Z926⟩,⟨(R u101 Z1933 101),(R Z5847 u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6898,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z7600 u85 85),(R Z323 u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z4887 u8 8) u72 72),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6162,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2938 121),Z7023,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z602,(R Z4352 u22 22),Z7806,Z602⟩,⟨(R u91 Z1424 91),(R Z5161 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,(R (R Z6540 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3201,(R (R Z7135 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z757,(R Z4659 u56 56),Z757,Z757⟩,⟨(R u91 Z1596 91),(R Z5480 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2589,(R Z6765 u77 77),Z2589,Z2589⟩,⟨Z3447,Z7285,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7462,Z88⟩,⟨(R u91 Z971 91),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1974 37),Z5986,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2799,(R Z6928 u77 77),Z2799,Z2799⟩⟩,⟨⟨Z462,Z4112,(R (R Z7691 u34 34) u98 98),Z462⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4914,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6282 u77 77),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2974 121),(R Z7054 u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z644,(R Z4408 u56 56),Z644,Z644⟩,⟨(R (R Z1498 u77 77) u85 85),(R Z5264 u56 56),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u44 Z2440 44),Z6578,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3259 u128 128),Z7170,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z783,(R Z4712 u56 56),Z783,Z783⟩,⟨(R (R Z1657 u88 88) u128 128),Z5553,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2641,Z6795,Z2641,Z2641⟩,⟨Z3522,(R (R Z7324 u77 77) u85 85),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7513,Z141⟩,⟨Z1019,(R (R Z4825 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u44 Z2118 44),Z6018,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2836,Z6954,Z2836,Z2836⟩⟩,⟨⟨Z499,Z4184,Z7727,Z499⟩,⟨Z1355,(R Z5025 u56 56),Z1355,Z1355⟩,⟨Z2358,(R (R Z6364 u34 34) u98 98),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7077,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z686,Z4480,Z686,Z686⟩,⟨Z1527,(R Z5399 u56 56),Z1527,Z1527⟩,⟨Z2463,Z6664,Z2463,Z2463⟩,⟨(R u64 (R Z3290 u56 56) 64),Z7200,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨Z813,(R (R Z4742 u8 8) u72 72),Z813,Z813⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5659 u56 56),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2674,Z6835,Z2674,Z2674⟩,⟨Z3574,(R (R (R Z7360 u34 34) u77 77) u98 98),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7405,(R u65 Z20 65)⟩,⟨(R Z906 u22 22),(R (R Z4767 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1885 37),Z5797,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),Z6878,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z3998 u8 8) u72 72),(R Z7579 u85 85),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z4869 u8 8) u72 72),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),Z6114,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z2911 u88 88) u128 128),Z7001,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4300 u56 56),(R (R Z7761 u34 34) u98 98),(R u91 Z557 91)⟩,⟨Z1394,(R Z5111 u56 56),Z1394,Z1394⟩,⟨Z2392,Z6498,Z2392,Z2392⟩,⟨(R u121 Z3150 121),Z7120,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4600,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1552,(R (R Z5450 u22 22) u56 56),Z1552,Z1552⟩,⟨Z2563,(R (R Z6738 u34 34) u98 98),Z2563,Z2563⟩,⟨Z3386,Z7257,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R (R Z7444 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z931,(R (R Z4793 u8 8) u72 72),Z931,Z931⟩,⟨(R u101 Z1940 101),Z5854,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2783,Z6906,Z2783,Z2783⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4042 u8 8) u72 72),(R Z7606 u85 85),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1199 u88 88),(R (R Z4892 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6196 u34 34) u98 98),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2942 121),Z7029,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z612,(R Z4364 u22 22),Z7833,Z612⟩,⟨(R u91 Z1428 91),Z5177,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2424,(R (R Z6548 u34 34) u98 98),Z2424,Z2424⟩,⟨(R Z3205 u128 128),Z7146,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z768,Z4666,Z768,Z768⟩,⟨(R u24 Z1608 24),(R Z5492 u22 22),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R Z2593 u98 98),(R Z6771 u77 77),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3469,(R Z7299 u77 77),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z7474,(R u1 Z100 1)⟩,⟨(R u91 Z980 91),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z2058 u100 100) u103 103),(R (R Z5992 u34 34) u98 98),(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,⟨Z2803,Z6935,Z2803,Z2803⟩⟩,⟨⟨Z478,Z4126,(R (R Z7695 u34 34) u98 98),Z478⟩,⟨Z1324,Z4943,Z1324,Z1324⟩,⟨(R Z2325 u77 77),(R Z6298 u85 85),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z2978 121),(R Z7059 u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z674,Z4420,Z674,Z674⟩,⟨Z1503,(R Z5288 u56 56),Z1503,Z1503⟩,⟨Z2444,Z6606,Z2444,Z2444⟩,⟨(R u64 Z3265 64),(R Z7179 u77 77),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z796,Z4724,Z796,Z796⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5572,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,Z6801,Z2646,Z2646⟩,⟨Z3545,(R (R (R Z7343 u34 34) u77 77) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z181,Z3888,(R (R Z7526 u34 34) u98 98),Z181⟩,⟨Z1031,(R (R Z4831 u8 8) u72 72),Z1031,Z1031⟩,⟨Z2162,(R Z6040 u77 77),Z2162,Z2162⟩,⟨Z2845,(R Z6966 u85 85),Z2845,Z2845⟩⟩,⟨⟨Z506,Z4210,(R (R Z7735 u34 34) u98 98),Z506⟩,⟨(R u27 Z1377 27),Z5033,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z6390,Z2367,Z2367⟩,⟨(R Z3100 u128 128),(R Z7082 u85 85),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z690,Z4512,Z690,Z690⟩,⟨Z1533,Z5406,Z1533,Z1533⟩,⟨(R (R Z2482 u108 108) u128 128),Z6674,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3326,Z7209,Z3326,Z3326⟩⟩,⟨⟨Z822,(R (R Z4748 u8 8) u72 72),Z822,Z822⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5722,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2680,(R (R Z6843 u34 34) u98 98),Z2680,Z2680⟩,⟨Z3591,(R Z7367 u77 77),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R Z7375 u77 77),(R u1 Z5 1)⟩,⟨(R Z828 u72 72),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u36 Z1828 36),Z5735,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2691,Z6851,Z2691,Z2691⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z3978 u8 8) u72 72),Z7533,(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1040 u88 88),(R (R Z4842 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2168 u98 98),Z6058,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2856 u103 103),Z6986,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z511,Z4252,(R (R Z7742 u34 34) u98 98),Z511⟩,⟨(R u91 Z1382 91),(R Z5069 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2372,(R (R (R Z6412 u34 34) u85 85) u98 98),Z2372,Z2372⟩,⟨(R u57 Z3112 57),Z7092,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z710,Z4532,Z710,Z710⟩,⟨Z1541,Z5416,Z1541,Z1541⟩,⟨(R (R Z2487 u108 108) u128 128),Z6703,(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,⟨Z3352,(R (R Z7238 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R Z7417 u85 85),(R u65 Z25 65)⟩,⟨Z914,(R (R Z4776 u8 8) u72 72),Z914,Z914⟩,⟨(R u101 Z1893 101),Z5804,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2732 101),Z6887,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4008 u8 8) u72 72),(R (R (R Z7591 u34 34) u85 85) u98 98),(R Z296 u72 72)⟩,⟨(R u24 Z1151 24),(R (R Z4876 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2227 44),(R (R Z6132 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),Z7007,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z576,(R Z4320 u22 22),Z7773,Z576⟩,⟨(R u27 Z1399 27),Z5136,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2404,(R (R Z6533 u34 34) u98 98),Z2404,Z2404⟩,⟨(R u64 Z3173 64),Z7126,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z727,Z4624,Z727,Z727⟩,⟨(R u91 Z1580 91),(R Z5461 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2571,(R Z6751 u85 85),Z2571,Z2571⟩,⟨Z3415,Z7267,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R (R Z7450 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z936,(R (R Z4798 u8 8) u72 72),Z936,Z936⟩,⟨(R u37 Z1961 37),Z5954,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2791,(R Z6917 u77 77),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z411 1),Z4066,(R Z7621 u85 85),(R u1 Z411 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R (R Z6254 u34 34) u77 77) u98 98),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z2950 57),Z7042,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4380,Z7843,(R Z617 u108 108)⟩,⟨Z1455,Z5191,Z1455,Z1455⟩,⟨(R Z2433 u103 103),(R (R Z6555 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3211,Z7159,Z3211,Z3211⟩⟩,⟨⟨(R Z774 u77 77),Z4684,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u64 Z1622 64),(R Z5506 u22 22),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2621,(R (R Z6783 u34 34) u98 98),Z2621,Z2621⟩,⟨Z3489,(R Z7305 u77 77),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,Z7481,(R u65 Z118 65)⟩,⟨(R u24 Z1000 24),(R (R Z4817 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u121 Z2093 121),Z6006,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,Z6941,Z2824,Z2824⟩⟩,⟨⟨Z488,Z4148,Z7702,Z488⟩,⟨Z1345,(R Z4963 u22 22),Z1345,Z1345⟩,⟨Z2348,Z6318,Z2348,Z2348⟩,⟨Z2998,Z7068,Z2998,Z2998⟩⟩,⟨⟨Z679,Z4448,Z679,Z679⟩,⟨Z1512,Z5334,Z1512,Z1512⟩,⟨(R u64 Z2449 64),Z6617,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3274 64),(R (R Z7192 u34 34) u98 98),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4733 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1765,(R Z5583 u56 56),Z1765,Z1765⟩,⟨(R u36 Z2655 36),(R Z6813 u85 85),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3563,(R Z7351 u77 77),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R Z7386 u77 77),(R u1 Z10 1)⟩,⟨(R u1 Z842 1),(R (R Z4759 u8 8) u72 72),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5748 u56 56),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2697 u100 100),Z6860,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z3986 u8 8) u72 72),Z7541,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1066 u22 22),(R (R Z4850 u8 8) u72 72),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨Z2185,Z6070,Z2185,Z2185⟩,⟨Z2888,(R (R Z6992 u34 34) u98 98),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z541 91),Z4268,(R (R Z7746 u34 34) u98 98),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),(R Z5089 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2378,(R Z6434 u85 85),Z2378,Z2378⟩,⟨(R u121 Z3136 121),(R Z7099 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z714,Z4542,Z714,Z714⟩,⟨Z1545,(R Z5426 u22 22),Z1545,Z1545⟩,⟨(R u121 Z2525 121),Z6722,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3375,(R (R Z7248 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R Z7421 u85 85),(R u65 Z29 65)⟩,⟨Z922,(R (R Z4782 u8 8) u72 72),Z922,Z922⟩,⟨(R u101 Z1902 101),Z5820,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2748 u85 85),Z6892,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z320,(R (R Z4026 u8 8) u72 72),(R (R (R Z7595 u34 34) u85 85) u98 98),Z320⟩,⟨Z1174,(R (R Z4882 u8 8) u72 72),Z1174,Z1174⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6146,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2935 121),Z7013,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z592,(R Z4342 u22 22),Z7788,Z592⟩,⟨(R u91 Z1421 91),Z5143,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,(R (R Z6537 u34 34) u98 98),Z2411,Z2411⟩,⟨Z3192,(R (R Z7132 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z747,Z4652,Z747,Z747⟩,⟨(R u91 Z1590 91),(R Z5474 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,Z6760,Z2582,Z2582⟩,⟨Z3443,Z7279,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,Z7456,(R u65 Z66 65)⟩,⟨(R u91 Z964 91),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1971 37),Z5974,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2795,(R Z6924 u77 77),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z441 65),Z4096,(R Z7630 u85 85),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4903 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),(R Z6263 u77 77),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2955 57),Z7047,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z640,Z4394,Z640,Z640⟩,⟨(R (R Z1494 u77 77) u85 85),(R Z5215 u22 22),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2437,(R (R Z6562 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3252,Z7164,Z3252,Z3252⟩⟩,⟨⟨Z778,Z4700,Z778,Z778⟩,⟨(R Z1653 u88 88),Z5535,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2630,Z6789,Z2630,Z2630⟩,⟨Z3517,(R Z7314 u77 77),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R Z7493 u85 85),(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u121 Z2109 121),Z6014,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2831 u56 56),Z6950,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z496,(R Z4176 u56 56),Z7721,Z496⟩,⟨Z1351,(R Z5008 u56 56),Z1351,Z1351⟩,⟨(R Z2354 u38 38),(R (R Z6361 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7073,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z683,Z4464,Z683,Z683⟩,⟨(R Z1521 u22 22),Z5372,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u44 Z2453 44),Z6623,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R u64 Z3283 64),Z7197,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z807,(R (R Z4737 u8 8) u72 72),Z807,Z807⟩,⟨Z1782,Z5618,Z1782,Z1782⟩,⟨Z2662,Z6830,Z2662,Z2662⟩,⟨Z3569,(R (R (R Z7357 u34 34) u77 77) u98 98),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R Z7395 u77 77),(R u1 Z17 1)⟩,⟨Z883,(R (R (R Z4764 u8 8) u56 56) u72 72),Z883,Z883⟩,⟨(R u37 Z1881 37),Z5794,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2703 37),Z6871,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z247,(R (R Z3994 u8 8) u72 72),Z7555,Z247⟩,⟨Z1140,(R (R Z4857 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z2217 u108 108),Z6090,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2908 u88 88),(R (R Z6997 u34 34) u98 98),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u91 Z550 91),Z4288,(R (R Z7757 u34 34) u98 98),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),(R (R Z5098 u22 22) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,(R (R Z6494 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u121 Z3143 121),(R Z7105 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z718 u77 77),Z4550,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1549,(R Z5441 u22 22),Z1549,Z1549⟩,⟨Z2541,Z6734,Z2541,Z2541⟩,⟨Z3382,(R (R Z7253 u34 34) u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,Z7439,(R u65 Z33 65)⟩,⟨Z927,(R (R Z4787 u8 8) u72 72),Z927,Z927⟩,⟨(R u101 Z1934 101),(R Z5848 u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6899,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z324 u8 8),(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z7601 u85 85),(R Z324 u8 8)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z4888 u8 8) u72 72),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2235 44),Z6178,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2939 121),Z7024,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z603,(R (R Z4356 u22 22) u56 56),Z7809,Z603⟩,⟨(R u91 Z1425 91),Z5162,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,(R (R Z6545 u34 34) u98 98),Z2418,Z2418⟩,⟨Z3202,Z7139,Z3202,Z3202⟩⟩,⟨⟨Z758,(R Z4660 u56 56),Z758,Z758⟩,⟨(R u91 Z1597 91),(R (R Z5484 u22 22) u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2590 u98 98),(R (R Z6766 u77 77) u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3449,(R Z7296 u77 77),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,Z7463,(R u1 Z89 1)⟩,⟨(R u91 Z973 91),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2011,(R (R Z5989 u34 34) u98 98),Z2011,Z2011⟩,⟨Z2800,(R Z6930 u77 77),Z2800,Z2800⟩⟩,⟨⟨Z471,Z4116,(R (R Z7692 u34 34) u98 98),Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4923,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6286 u77 77),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2975 121),(R (R Z7055 u77 77) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z671,Z4410,Z671,Z671⟩,⟨(R (R Z1499 u77 77) u85 85),Z5277,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6586,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R Z3260 u128 128),(R Z7173 u77 77),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z784,(R Z4716 u56 56),Z784,Z784⟩,⟨(R (R Z1658 u88 88) u128 128),Z5556,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2642,(R (R Z6796 u34 34) u98 98),Z2642,Z2642⟩,⟨Z3524,(R (R Z7326 u77 77) u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3875,(R (R Z7522 u34 34) u98 98),(R u36 Z161 36)⟩,⟨Z1025,(R (R Z4826 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u44 Z2129 44),Z6022,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2837,Z6956,Z2837,Z2837⟩⟩,⟨⟨Z500,Z4188,Z7728,Z500⟩,⟨Z1356,Z5026,Z1356,Z1356⟩,⟨Z2359,Z6366,Z2359,Z2359⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7078,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z687,Z4488,Z687,Z687⟩,⟨Z1528,Z5403,Z1528,Z1528⟩,⟨Z2465,Z6665,Z2465,Z2465⟩,⟨Z3319,(R (R Z7205 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z815,(R (R Z4743 u8 8) u72 72),Z815,Z815⟩,⟨(R (R Z1813 u100 100) u103 103),Z5691,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2675,(R (R Z6839 u34 34) u98 98),Z2675,Z2675⟩,⟨Z3575,(R Z7362 u77 77),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z7408,(R u65 Z21 65)⟩,⟨(R Z908 u22 22),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5799,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2716 37),Z6881,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4000 u8 8) u72 72),(R Z7584 u85 85),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R (R Z4872 u8 8) u56 56) u72 72),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2222,(R Z6118 u85 85),Z2222,Z2222⟩,⟨(R u57 Z2914 57),Z7003,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4304,(R (R Z7763 u34 34) u98 98),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),Z5116,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2398,Z6510,Z2398,Z2398⟩,⟨Z3155,Z7122,Z3155,Z3155⟩⟩,⟨⟨(R Z722 u77 77),(R Z4608 u56 56),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1553,(R Z5452 u22 22),Z1553,Z1553⟩,⟨(R Z2564 u34 34),Z6740,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3388,Z7259,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R (R Z7445 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z932,(R (R Z4794 u8 8) u72 72),Z932,Z932⟩,⟨(R u101 Z1941 101),(R Z5857 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2784,(R (R Z6907 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R Z7607 u85 85),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1200 u85 85),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2239 44),Z6218,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2943 121),Z7034,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4366 u22 22),Z7834,(R Z613 u108 108)⟩,⟨(R u91 Z1429 91),(R Z5179 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,(R (R Z6550 u34 34) u98 98),Z2427,Z2427⟩,⟨(R Z3206 u128 128),Z7147,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z770,Z4668,Z770,Z770⟩,⟨(R u64 (R u24 Z1615 24) 64),(R (R Z5495 u22 22) u56 56),(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨Z2594,(R Z6774 u77 77),Z2594,Z2594⟩,⟨Z3470,(R Z7301 u77 77),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,Z7476,(R u1 Z101 1)⟩,⟨(R u91 Z982 91),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z5994,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2804,(R (R Z6936 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨Z480,(R Z4130 u22 22),Z7697,Z480⟩,⟨Z1329,Z4946,Z1329,Z1329⟩,⟨Z2329,(R (R Z6309 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u121 Z2979 121),(R Z7060 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z675,Z4424,Z675,Z675⟩,⟨Z1504,(R Z5307 u56 56),Z1504,Z1504⟩,⟨(R u64 Z2445 64),Z6610,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨(R u64 Z3267 64),(R Z7180 u77 77),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z798 u8 8),Z4726,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5574,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2647,Z6803,Z2647,Z2647⟩,⟨Z3546,(R Z7344 u77 77),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3890,(R (R Z7527 u34 34) u98 98),(R Z188 u72 72)⟩,⟨Z1035,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1035,Z1035⟩,⟨(R (R Z2164 u98 98) u108 108),Z6042,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2847,(R Z6968 u85 85),Z2847,Z2847⟩⟩,⟨⟨Z507,Z4220,(R (R Z7736 u34 34) u98 98),Z507⟩,⟨(R u91 Z1378 91),Z5039,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z6394,Z2368,Z2368⟩,⟨(R (R Z3101 u108 108) u128 128),Z7084,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z691,Z4520,Z691,Z691⟩,⟨Z1537,Z5407,Z1537,Z1537⟩,⟨(R Z2483 u108 108),Z6682,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3327,(R (R (R Z7217 u34 34) u85 85) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4749 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u36 Z1824 36),Z5725,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2682,(R (R Z6844 u34 34) u98 98),Z2682,Z2682⟩,⟨Z3596,(R Z7368 u77 77),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7383 u77 77),(R u1 Z6 1)⟩,⟨(R Z829 u72 72),(R (R Z4755 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5736,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2694 u100 100),Z6853,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z3980 u8 8) u72 72),Z7534,(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1041 u88 88),(R (R (R Z4845 u8 8) u56 56) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6062 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2857 u103 103),Z6987,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z512,(R Z4256 u22 22),(R (R Z7743 u34 34) u98 98),Z512⟩,⟨(R u91 Z1383 91),Z5070,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,(R Z6414 u85 85),Z2374,Z2374⟩,⟨(R u57 Z3118 57),(R Z7096 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z711,Z4536,Z711,Z711⟩,⟨Z1542,Z5417,Z1542,Z1542⟩,⟨(R u57 Z2490 57),Z6704,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3353,Z7239,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,(R Z7418 u85 85),(R u65 Z26 65)⟩,⟨Z918,(R (R Z4777 u8 8) u72 72),Z918,Z918⟩,⟨(R u101 Z1898 101),(R Z5811 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),(R Z6888 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4014 u8 8) u72 72),(R (R (R Z7592 u34 34) u85 85) u98 98),(R Z297 u72 72)⟩,⟨(R u24 Z1152 24),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6134,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2932 121),Z7010,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4322 u22 22),Z7782,(R u44 Z578 44)⟩,⟨(R u27 Z1400 27),Z5139,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,(R (R Z6534 u34 34) u98 98),Z2406,Z2406⟩,⟨(R u64 Z3174 64),(R (R Z7128 u34 34) u98 98),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z728,Z4628,Z728,Z728⟩,⟨(R u91 Z1584 91),(R Z5462 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,(R (R Z6754 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3417,Z7269,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R (R Z7451 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1962 37),Z5958,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2792,(R Z6921 u77 77),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z417 1),Z4078,(R Z7623 u85 85),(R u1 Z417 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u44 Z2246 44),(R (R (R Z6256 u34 34) u77 77) u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2951 57),(R (R Z7043 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z621,Z4386,Z7846,Z621⟩,⟨Z1469,(R Z5204 u56 56),Z1469,Z1469⟩,⟨(R Z2434 u103 103),(R (R Z6556 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u64 Z3219 64),Z7160,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z775,Z4688,Z775,Z775⟩,⟨(R u64 (R u24 Z1626 24) 64),(R Z5507 u22 22),(R u64 (R u24 Z1626 24) 64),(R u64 (R u24 Z1626 24) 64)⟩,⟨Z2623,Z6784,Z2623,Z2623⟩,⟨Z3491,(R (R (R Z7310 u34 34) u77 77) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,Z7486,(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),(R (R Z4818 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u121 Z2096 121),Z6009,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2827 u56 56),Z6942,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z489,Z4158,Z7707,Z489⟩,⟨Z1347,Z4968,Z1347,Z1347⟩,⟨(R Z2350 u38 38),Z6334,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7069 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z680,Z4452,Z680,Z680⟩,⟨Z1513,Z5335,Z1513,Z1513⟩,⟨Z2450,Z6618,Z2450,Z2450⟩,⟨(R u64 Z3276 64),Z7193,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4734 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u36 Z1770 36),Z5591,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2656,(R Z6814 u85 85),Z2656,Z2656⟩,⟨Z3564,(R (R (R Z7353 u34 34) u77 77) u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3652,(R Z7388 u77 77),(R u1 Z11 1)⟩,⟨(R u65 Z859 65),(R (R Z4760 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z5749 u56 56),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨(R Z2698 u100 100),Z6861,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z3988 u8 8) u72 72),Z7544,(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1067 u22 22),(R (R Z4852 u8 8) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2207,Z6071,Z2207,Z2207⟩,⟨Z2891,(R (R Z6993 u34 34) u98 98),Z2891,Z2891⟩⟩,⟨⟨(R u91 Z544 91),Z4272,(R (R Z7754 u34 34) u98 98),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R Z5090 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2379,(R Z6438 u85 85),Z2379,Z2379⟩,⟨(R u121 Z3137 121),(R Z7101 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z715,Z4544,Z715,Z715⟩,⟨Z1546,(R Z5428 u22 22),Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6723,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3376,(R (R Z7249 u34 34) u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R (R Z7434 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z924,(R (R Z4783 u8 8) u72 72),Z924,Z924⟩,⟨(R u101 Z1903 101),(R Z5832 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,Z6893,Z2753,Z2753⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4028 u8 8) u72 72),(R Z7597 u85 85),(R Z321 u8 8)⟩,⟨Z1193,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1193,Z1193⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6154,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2936 121),Z7014,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z593,(R Z4344 u22 22),Z7803,Z593⟩,⟨(R u91 Z1422 91),(R Z5144 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,(R (R Z6538 u34 34) u98 98),Z2412,Z2412⟩,⟨Z3193,(R (R Z7133 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z749,Z4656,Z749,Z749⟩,⟨(R u91 Z1591 91),(R Z5478 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z6762,Z2585,Z2585⟩,⟨Z3445,Z7280,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,Z7457,(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1972 37),Z5975,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2796,(R Z6926 u77 77),Z2796,Z2796⟩⟩,⟨⟨(R Z455 u77 77),(R Z4108 u56 56),(R (R Z7688 u34 34) u98 98),(R Z455 u77 77)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4910,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z6276 u77 77),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),Z7049,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z642,Z4396,Z642,Z642⟩,⟨(R Z1495 u85 85),(R (R Z5218 u22 22) u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u64 Z2438 64),(R (R Z6564 u34 34) u98 98),(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨Z3257,Z7165,Z3257,Z3257⟩⟩,⟨⟨Z780,Z4704,Z780,Z780⟩,⟨(R (R Z1654 u88 88) u128 128),Z5540,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2632,Z6790,Z2632,Z2632⟩,⟨Z3519,(R (R (R (R Z7322 u34 34) u77 77) u85 85) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7495 u85 85),(R u65 Z130 65)⟩,⟨Z1013,(R (R Z4823 u8 8) u72 72),Z1013,Z1013⟩,⟨Z2112,Z6015,Z2112,Z2112⟩,⟨Z2833,Z6951,Z2833,Z2833⟩⟩,⟨⟨Z497,Z4178,Z7724,Z497⟩,⟨Z1353,Z5021,Z1353,Z1353⟩,⟨(R Z2355 u38 38),(R (R Z6362 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7074,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z684,Z4468,Z684,Z684⟩,⟨(R Z1524 u22 22),Z5383,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u64 (R u44 Z2454 44) 64),Z6658,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,⟨(R u64 (R Z3288 u56 56) 64),Z7198,(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨Z809,(R (R Z4739 u8 8) u72 72),Z809,Z809⟩,⟨Z1791,Z5636,Z1791,Z1791⟩,⟨(R u36 Z2663 36),Z6831,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3570,(R (R (R Z7358 u34 34) u77 77) u98 98),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R (R Z7401 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z898,(R (R Z4765 u8 8) u72 72),Z898,Z898⟩,⟨(R u37 Z1882 37),Z5795,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2708 37),Z6872,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z3995 u8 8) u72 72),Z7559,(R (R Z269 u8 8) u38 38)⟩,⟨Z1141,(R (R Z4858 u8 8) u72 72),Z1141,Z1141⟩,⟨(R Z2219 u108 108),Z6094,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z6998 u34 34) u98 98),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u91 Z554 91),Z4292,(R (R Z7759 u34 34) u98 98),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),(R Z5100 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,(R (R Z6495 u34 34) u98 98),Z2388,Z2388⟩,⟨(R u121 Z3144 121),(R (R Z7118 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z719 u77 77),Z4552,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1550,(R Z5443 u22 22),Z1550,Z1550⟩,⟨Z2554,(R Z6735 u85 85),Z2554,Z2554⟩,⟨Z3384,(R (R Z7254 u34 34) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,Z7440,(R u65 Z34 65)⟩,⟨Z929,(R (R Z4788 u8 8) u72 72),Z929,Z929⟩,⟨(R u101 Z1935 101),(R Z5849 u56 56),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2780,(R Z6901 u77 77),Z2780,Z2780⟩⟩,⟨⟨Z326,(R (R Z4038 u8 8) u72 72),(R Z7602 u85 85),Z326⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z4889 u8 8) u72 72),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2236 44),Z6192,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2940 121),Z7025,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z605,(R Z4360 u22 22),Z7810,Z605⟩,⟨(R u91 Z1426 91),(R Z5174 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,(R (R Z6546 u34 34) u98 98),Z2420,Z2420⟩,⟨Z3203,Z7140,Z3203,Z3203⟩⟩,⟨⟨Z759,Z4662,Z759,Z759⟩,⟨(R u91 Z1598 91),(R (R Z5490 u22 22) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2591 u98 98),(R (R (R Z6769 u34 34) u77 77) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3456,(R (R (R Z7297 u34 34) u77 77) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,Z7465,(R u1 Z92 1)⟩,⟨(R u91 Z977 91),(R (R (R (R Z4809 u8 8) u22 22) u56 56) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5990 u34 34) u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2801,Z6932,Z2801,Z2801⟩⟩,⟨⟨Z472,Z4120,(R (R Z7693 u34 34) u98 98),Z472⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4928,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6288 u77 77),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R Z7057 u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z672,Z4412,Z672,Z672⟩,⟨Z1500,Z5278,Z1500,Z1500⟩,⟨(R u44 Z2442 44),Z6590,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3262 u128 128),(R Z7177 u77 77),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z787,(R Z4720 u56 56),Z787,Z787⟩,⟨Z1659,(R Z5568 u56 56),Z1659,Z1659⟩,⟨Z2644,Z6798,Z2644,Z2644⟩,⟨Z3525,(R (R Z7327 u77 77) u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3881,(R (R Z7523 u34 34) u98 98),(R Z162 u8 8)⟩,⟨Z1029,(R (R Z4827 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u44 Z2130 44),Z6030,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2839,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2839,Z2839⟩⟩,⟨⟨Z501,Z4198,Z7730,Z501⟩,⟨Z1357,Z5029,Z1357,Z1357⟩,⟨Z2361,Z6370,Z2361,Z2361⟩,⟨Z3093,Z7079,Z3093,Z3093⟩⟩,⟨⟨Z688,(R Z4500 u56 56),Z688,Z688⟩,⟨Z1529,(R Z5404 u56 56),Z1529,Z1529⟩,⟨Z2470,Z6666,Z2470,Z2470⟩,⟨Z3321,Z7206,Z3321,Z3321⟩⟩,⟨⟨Z816,(R (R Z4744 u8 8) u72 72),Z816,Z816⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5702 u56 56),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2677,(R (R Z6840 u34 34) u98 98),Z2677,Z2677⟩,⟨Z3577,(R Z7365 u77 77),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R (R (R Z7413 u34 34) u85 85) u98 98),(R u65 Z22 65)⟩,⟨Z910,(R (R Z4770 u8 8) u72 72),Z910,Z910⟩,⟨(R u101 Z1890 101),Z5800,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2719 37),Z6884,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z293,(R (R Z4002 u8 8) u72 72),(R Z7586 u85 85),Z293⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z4873 u8 8) u72 72),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),Z6126,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2916 57),Z7004,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z560,Z4308,(R (R Z7764 u34 34) u98 98),Z560⟩,⟨(R u27 Z1396 27),Z5124,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,⟨Z3158,Z7123,Z3158,Z3158⟩⟩,⟨⟨Z723,Z4612,Z723,Z723⟩,⟨(R u27 Z1564 27),(R Z5457 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2565 u34 34),Z6743,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3390,Z7260,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R Z7447 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z933,(R (R (R Z4795 u8 8) u56 56) u72 72),Z933,Z933⟩,⟨(R Z1957 u98 98),(R Z5869 u56 56),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2786,Z6909,Z2786,Z2786⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4048 u8 8) u72 72),(R Z7609 u85 85),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 Z1206 24),(R (R Z4895 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6222,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2944 121),(R Z7037 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4368 u22 22),Z7835,(R Z614 u108 108)⟩,⟨(R u91 Z1430 91),Z5180,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u103 103),(R (R Z6552 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3207 u128 128),Z7149,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z771 u77 77),Z4672,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u24 Z1617 24),(R (R Z5503 u22 22) u56 56),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2600,(R Z6775 u77 77),Z2600,Z2600⟩,⟨Z3472,(R Z7302 u77 77),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3822,Z7477,(R u65 Z115 65)⟩,⟨Z985,(R (R Z4813 u8 8) u72 72),Z985,Z985⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),Z5998,(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,⟨Z2805,Z6937,Z2805,Z2805⟩⟩,⟨⟨Z481,(R Z4132 u22 22),Z7699,Z481⟩,⟨Z1330,(R Z4952 u22 22),Z1330,Z1330⟩,⟨Z2341,(R (R Z6310 u34 34) u98 98),Z2341,Z2341⟩,⟨(R u121 Z2980 121),(R Z7062 u77 77),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z676,Z4428,Z676,Z676⟩,⟨Z1506,(R Z5313 u22 22),Z1506,Z1506⟩,⟨(R u44 Z2446 44),Z6612,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 Z3268 64),(R Z7182 u77 77),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z799 u8 8),Z4728,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5578,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2649,(R Z6807 u85 85),Z2649,Z2649⟩,⟨Z3548,(R Z7347 u77 77),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3891,(R (R Z7528 u34 34) u98 98),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1036 u88 88),(R (R Z4836 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6046,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2850,(R Z6969 u85 85),Z2850,Z2850⟩⟩,⟨⟨Z508,Z4226,(R (R Z7737 u34 34) u98 98),Z508⟩,⟨(R u91 Z1379 91),(R Z5051 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2369,(R (R (R Z6409 u34 34) u85 85) u98 98),Z2369,Z2369⟩,⟨(R Z3102 u108 108),(R (R Z7085 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z694,Z4524,Z694,Z694⟩,⟨Z1538,Z5409,Z1538,Z1538⟩,⟨(R (R Z2484 u108 108) u128 128),Z6690,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3339,(R Z7218 u85 85),Z3339,Z3339⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4750 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u36 Z1825 36),Z5729,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2684,(R (R Z6845 u34 34) u98 98),Z2684,Z2684⟩,⟨Z3598,(R Z7371 u77 77),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7384 u77 77),(R u1 Z7 1)⟩,⟨Z830,(R (R Z4756 u8 8) u72 72),Z830,Z830⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5745,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2695,Z6857,Z2695,Z2695⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z3982 u8 8) u72 72),Z7536,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1063 u22 22),(R (R Z4846 u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2170,(R (R Z6064 u34 34) u98 98),Z2170,Z2170⟩,⟨(R Z2858 u103 103),Z6988,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u27 Z524 27),Z4260,(R (R Z7744 u34 34) u98 98),(R u27 Z524 27)⟩,⟨(R u91 Z1384 91),Z5079,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2376,(R Z6418 u85 85),Z2376,Z2376⟩,⟨(R u57 Z3123 57),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z712,(R Z4538 u56 56),Z712,Z712⟩,⟨Z1543,(R Z5419 u22 22),Z1543,Z1543⟩,⟨(R u121 Z2516 121),Z6716,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3372,Z7242,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3743,(R Z7419 u85 85),(R u65 Z27 65)⟩,⟨Z920,(R (R (R Z4780 u8 8) u56 56) u72 72),Z920,Z920⟩,⟨(R u101 Z1899 101),(R Z5812 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),Z6890,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z298,(R (R Z4016 u8 8) u72 72),(R (R (R Z7593 u34 34) u85 85) u98 98),Z298⟩,⟨(R u24 Z1158 24),(R (R Z4880 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2229 44),Z6138,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2933 121),Z7011,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4324 u22 22),Z7784,(R u44 Z580 44)⟩,⟨(R u27 Z1402 27),Z5140,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2407,(R (R Z6535 u34 34) u98 98),Z2407,Z2407⟩,⟨Z3175,(R (R Z7129 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z733,(R Z4636 u56 56),Z733,Z733⟩,⟨(R u91 Z1585 91),(R Z5463 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2578,Z6756,Z2578,Z2578⟩,⟨Z3420,Z7270,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,Z7453,(R u65 Z63 65)⟩,⟨(R u27 Z945 27),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1969 37),(R Z5966 u77 77),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2793,(R (R (R Z6922 u34 34) u77 77) u98 98),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z424 1),Z4080,(R Z7624 u85 85),(R u1 Z424 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z4901 u8 8) u72 72),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2276,(R Z6258 u77 77),Z2276,Z2276⟩,⟨(R u57 Z2952 57),Z7044,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z628,Z4387,Z628,Z628⟩,⟨Z1470,(R Z5208 u22 22),Z1470,Z1470⟩,⟨Z2435,(R (R Z6558 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3237,Z7161,Z3237,Z3237⟩⟩,⟨⟨(R Z776 u77 77),Z4692,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1635,(R Z5508 u22 22),Z1635,Z1635⟩,⟨Z2626,Z6787,Z2626,Z2626⟩,⟨Z3495,(R Z7311 u77 77),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R (R (R Z7491 u34 34) u85 85) u98 98),(R u65 Z126 65)⟩,⟨(R u24 Z1002 24),(R (R Z4819 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u121 Z2102 121),Z6011,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2829 u56 56),Z6944,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z491,Z4164,Z7718,Z491⟩,⟨Z1348,Z4970,Z1348,Z1348⟩,⟨(R Z2351 u38 38),Z6338,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7071,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z681,(R Z4456 u56 56),Z681,Z681⟩,⟨Z1516,Z5337,Z1516,Z1516⟩,⟨(R u64 Z2451 64),Z6619,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨(R u64 Z3277 64),Z7194,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z804,(R (R Z4735 u8 8) u72 72),Z804,Z804⟩,⟨(R u36 Z1771 36),Z5601,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2657 36),(R Z6815 u85 85),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3566,(R (R (R Z7354 u34 34) u77 77) u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7389 u77 77),(R u1 Z15 1)⟩,⟨(R u65 Z866 65),(R (R Z4761 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1879 37),Z5789,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2699 u100 100),Z6869,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z3990 u8 8) u22 22) u72 72),Z7552,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1138,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1138,Z1138⟩,⟨Z2211,Z6078,Z2211,Z2211⟩,⟨Z2897,(R (R Z6995 u34 34) u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u91 Z546 91),Z4280,(R (R Z7755 u34 34) u98 98),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),(R Z5091 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2380,(R Z6442 u85 85),Z2380,Z2380⟩,⟨(R u121 Z3138 121),(R Z7102 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z716,Z4546,Z716,Z716⟩,⟨Z1547,(R Z5431 u22 22),Z1547,Z1547⟩,⟨(R u121 Z2532 121),Z6726,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3378,(R (R Z7251 u34 34) u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,Z7435,(R u65 Z31 65)⟩,⟨Z925,(R (R (R Z4784 u8 8) u22 22) u72 72),Z925,Z925⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5834 u56 56),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6895,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4032 u8 8) u72 72),(R Z7599 u85 85),(R Z322 u8 8)⟩,⟨Z1194,(R (R Z4886 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u44 Z2233 44),Z6158,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2937 121),Z7022,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z596,(R Z4348 u22 22),Z7805,Z596⟩,⟨(R u91 Z1423 91),Z5146,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,(R (R Z6539 u34 34) u98 98),Z2414,Z2414⟩,⟨Z3194,(R (R Z7134 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z755,(R Z4658 u56 56),Z755,Z755⟩,⟨(R u91 Z1592 91),(R Z5479 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u98 98),(R Z6764 u77 77),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3446,Z7284,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,Z7458,(R u65 Z69 65)⟩,⟨(R u91 Z970 91),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1973 37),(R Z5978 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2797,(R Z6927 u77 77),Z2797,Z2797⟩⟩,⟨⟨Z459,Z4110,(R (R Z7689 u34 34) u98 98),Z459⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4912,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6278 u77 77),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2973 121),(R Z7053 u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z643,Z4400,Z643,Z643⟩,⟨(R Z1496 u77 77),(R Z5231 u56 56),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2439,Z6570,Z2439,Z2439⟩,⟨(R Z3258 u128 128),Z7167,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z781,(R Z4710 u56 56),Z781,Z781⟩,⟨(R (R Z1656 u88 88) u128 128),Z5552,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2639,(R Z6793 u85 85),Z2639,Z2639⟩,⟨Z3521,(R (R Z7323 u77 77) u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R (R Z7512 u34 34) u98 98),Z139⟩,⟨Z1018,(R (R Z4824 u8 8) u72 72),Z1018,Z1018⟩,⟨Z2117,Z6016,Z2117,Z2117⟩,⟨Z2834,Z6953,Z2834,Z2834⟩⟩,⟨⟨Z498,Z4180,Z7725,Z498⟩,⟨Z1354,Z5022,Z1354,Z1354⟩,⟨Z2356,(R (R Z6363 u34 34) u98 98),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7076,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z685,Z4472,Z685,Z685⟩,⟨(R Z1526 u22 22),Z5384,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u64 Z2455 64),Z6662,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z7199,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨Z810,(R (R Z4740 u8 8) u72 72),Z810,Z810⟩,⟨Z1811,Z5656,Z1811,Z1811⟩,⟨(R u36 Z2667 36),Z6833,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3572,(R (R (R Z7359 u34 34) u77 77) u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,Z7403,(R u65 Z19 65)⟩,⟨(R Z904 u22 22),(R (R Z4766 u8 8) u72 72),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1883 37),Z5796,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2710 37),Z6874,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z3996 u8 8) u72 72),(R (R (R Z7578 u34 34) u85 85) u98 98),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z4868 u8 8) u72 72),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z6110,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R Z6999 u34 34) u98 98),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u91 Z555 91),Z4296,(R (R Z7760 u34 34) u98 98),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z5106,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2389,(R (R Z6496 u34 34) u98 98),Z2389,Z2389⟩,⟨(R u121 Z3149 121),Z7119,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z720 u77 77),Z4596,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1551,(R Z5445 u22 22),Z1551,Z1551⟩,⟨(R Z2562 u34 34),Z6737,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3385,(R (R Z7255 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3755,Z7442,Z35⟩,⟨Z930,(R (R Z4790 u8 8) u72 72),Z930,Z930⟩,⟨(R u101 Z1939 101),Z5852,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2781,Z6902,Z2781,Z2781⟩⟩,⟨⟨Z343,(R (R Z4040 u8 8) u72 72),(R Z7603 u85 85),Z343⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R (R Z4890 u8 8) u56 56) u72 72),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6194 u34 34) u98 98),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2941 121),Z7027,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z608,(R Z4362 u22 22),Z7815,Z608⟩,⟨(R u91 Z1427 91),Z5175,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2421,(R (R Z6547 u34 34) u98 98),Z2421,Z2421⟩,⟨Z3204,Z7142,Z3204,Z3204⟩⟩,⟨⟨Z760,Z4664,Z760,Z760⟩,⟨Z1606,(R Z5491 u22 22),Z1606,Z1606⟩,⟨(R Z2592 u98 98),(R Z6770 u77 77),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3463,(R Z7298 u77 77),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,Z7466,(R u1 Z99 1)⟩,⟨(R u91 Z979 91),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2051,(R (R Z5991 u34 34) u98 98),Z2051,Z2051⟩,⟨Z2802,(R Z6933 u85 85),Z2802,Z2802⟩⟩,⟨⟨Z475,Z4124,(R (R Z7694 u34 34) u98 98),Z475⟩,⟨Z1307,(R Z4933 u56 56),Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z6294,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R (R (R Z7058 u34 34) u77 77) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z673,Z4416,Z673,Z673⟩,⟨Z1501,(R Z5281 u56 56),Z1501,Z1501⟩,⟨(R u64 Z2443 64),Z6596,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3263,(R (R (R Z7178 u34 34) u77 77) u98 98),Z3263,Z3263⟩⟩,⟨⟨Z793,Z4722,Z793,Z793⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5569,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2645,Z6800,Z2645,Z2645⟩,⟨Z3539,(R (R Z7330 u77 77) u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z175,Z3886,(R (R Z7525 u34 34) u98 98),Z175⟩,⟨Z1030,(R (R Z4829 u8 8) u72 72),Z1030,Z1030⟩,⟨Z2150,(R Z6038 u77 77),Z2150,Z2150⟩,⟨Z2841,(R Z6962 u85 85),Z2841,Z2841⟩⟩,⟨⟨Z504,Z4204,(R (R Z7733 u34 34) u98 98),Z504⟩,⟨Z1358,(R Z5032 u56 56),Z1358,Z1358⟩,⟨Z2362,Z6378,Z2362,Z2362⟩,⟨(R (R Z3099 u108 108) u128 128),Z7080,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z689,Z4504,Z689,Z689⟩,⟨Z1530,Z5405,Z1530,Z1530⟩,⟨Z2476,Z6667,Z2476,Z2476⟩,⟨Z3323,Z7207,Z3323,Z3323⟩⟩,⟨⟨Z819,(R (R (R Z4747 u8 8) u56 56) u72 72),Z819,Z819⟩,⟨(R Z1815 u100 100),Z5718,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,(R (R Z6842 u34 34) u98 98),Z2678,Z2678⟩,⟨Z3589,(R Z7366 u77 77),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R Z7414 u85 85),(R u65 Z23 65)⟩,⟨Z911,(R (R Z4773 u8 8) u72 72),Z911,Z911⟩,⟨(R u101 Z1891 101),Z5801,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2720 37),(R Z6885 u77 77),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4004 u8 8) u72 72),(R (R (R Z7588 u34 34) u85 85) u98 98),(R Z294 u72 72)⟩,⟨(R Z1147 u88 88),(R (R Z4874 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6130 u34 34) u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 Z2929 57),Z7005,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z565,Z4312,(R (R Z7766 u34 34) u98 98),Z565⟩,⟨(R u27 Z1397 27),Z5125,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2402,Z6518,Z2402,Z2402⟩,⟨Z3166,Z7124,Z3166,Z3166⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R u27 Z1565 27),(R Z5459 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2567 u34 34),Z6744,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3412,Z7262,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R (R Z7448 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z934,(R (R Z4796 u8 8) u72 72),Z934,Z934⟩,⟨(R u37 Z1959 37),(R Z5870 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2788,Z6911,Z2788,Z2788⟩⟩,⟨⟨(R Z352 u103 103),Z4054,(R Z7618 u85 85),(R Z352 u103 103)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z4897 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6238 u77 77),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2945 121),Z7038,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4372,Z7837,(R Z615 u108 108)⟩,⟨Z1446,(R Z5187 u56 56),Z1446,Z1446⟩,⟨(R Z2430 u103 103),(R (R Z6553 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3208 u128 128),Z7150,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z772 u77 77),Z4676,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u24 Z1620 24),(R (R Z5504 u22 22) u56 56),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2616,Z6779,Z2616,Z2616⟩,⟨Z3473,(R Z7303 u77 77),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,Z7479,(R u65 Z116 65)⟩,⟨Z989,(R (R Z4814 u8 8) u72 72),Z989,Z989⟩,⟨(R (R Z2061 u72 72) u103 103),Z5999,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2806,Z6938,Z2806,Z2806⟩⟩,⟨⟨Z484,Z4134,Z7700,Z484⟩,⟨Z1331,(R Z4957 u22 22),Z1331,Z1331⟩,⟨Z2342,(R (R Z6311 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u121 Z2981 121),(R Z7063 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z677,Z4440,Z677,Z677⟩,⟨Z1507,(R Z5318 u22 22),Z1507,Z1507⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6614,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨(R u64 Z3270 64),(R Z7186 u77 77),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z800,Z4730,Z800,Z800⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5581 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u36 Z2650 36),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3550,(R Z7348 u77 77),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z3974 u8 8) u72 72),(R (R Z7529 u34 34) u98 98),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1037 u88 88),(R (R Z4838 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2166 u108 108),(R Z6050 u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2853 u103 103),(R (R Z6982 u34 34) u98 98),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z509,(R Z4240 u56 56),(R (R Z7738 u34 34) u98 98),Z509⟩,⟨(R u91 Z1380 91),(R Z5058 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2370,(R (R (R Z6410 u34 34) u85 85) u98 98),Z2370,Z2370⟩,⟨(R (R Z3103 u108 108) u128 128),Z7089,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z708,Z4526,Z708,Z708⟩,⟨Z1539,Z5411,Z1539,Z1539⟩,⟨(R Z2485 u128 128),Z6701,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3341,(R Z7219 u85 85),Z3341,Z3341⟩⟩,⟨⟨Z826,(R (R Z4751 u8 8) u72 72),Z826,Z826⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5730,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2686,(R (R Z6846 u34 34) u98 98),Z2686,Z2686⟩,⟨Z3599,(R Z7372 u77 77),Z3599,Z3599⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40384 ok40384)
