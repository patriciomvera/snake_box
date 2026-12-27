import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 963880281621315608) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432077) (lf 120955406614536) (lf 14027432077) (lf 14027432077)) (node (lf 131407344877742) (lf 8560136011600552755226) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 900812294652502148) (lf 878288799225069596) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 434227) (lf 8265096200508301541416) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 103363488743436) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 8560136017098110894116) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539944263818) (lf 1144031966183538774) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221082) (lf 806232303356608520) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329681) (lf 13959299086) (lf 70925010329681) (lf 70925010329681)) (lf 140203773386943)) (node (node (lf 88521357631641) (lf 123156845821996) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 891811143516471332) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 108862389141536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277083))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370914) (lf 6420223628153316507676) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 123159329734856) (lf 7305631303900850290696) (lf 123159329734856) (lf 123159329734856)) (node (lf 8657903697) (lf 8781650062872800903194) (lf 8657903697) (lf 8657903697))) (node (node (lf 1216014783430770703) (lf 1134992877333479452) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1098981675520925874) (lf 9298023798844391161900) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718556701) (lf 6051252709085342334988) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 9445732855025110859812) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914654638235) (lf 105563317338136) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977645) (lf 891811141905858572) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490593) (lf 999887084514967566) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590849)) (node (node (lf 303139) (lf 105565599039546) (lf 303139) (lf 303139)) (node (lf 1153027620231151776) (lf 999913478498795600) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 128108608430249) (lf 140748495257636) (lf 128108608430249) (lf 128108608430249)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 10604339230) (lf 11074117765) (lf 11074117765)) (node (lf 7315365933) (lf 8265006121918684200988) (lf 7315365933) (lf 7315365933)) (node (lf 958549) (lf 9445624753240890982408) (lf 958549) (lf 958549)) (node (lf 1859795) (lf 8191201133424225517600) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 1026927928967725100) (lf 10671546503) (lf 10671546503)) (node (lf 2023591) (lf 7822284280641524072506) (lf 2023591) (lf 2023591)) (node (lf 8265136760400524181660) (lf 7305757406889440149516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 114852675792889672658419772) (lf 9445723866517553774662) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18144022454287) (lf 136349911810076) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399599773) (lf 114361222430734) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772442787) (lf 1044943972181000206) (lf 15772442787) (lf 15772442787)) (lf 141303956119745)) (node (node (lf 125905692565667) (lf 15034024032) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 1071986465699643500) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943843) (lf 120960238452816) (lf 16040943843) (lf 16040943843)) (lf 3227973))) (node (node (node (lf 9740061028098481635332) (lf 14228676692) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449468943) (lf 8412724190796216795166) (lf 7449468943) (lf 7449468943)) (node (lf 9076798001593970114710) (lf 8781713103371979554824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 8191345248612301635616) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673631771) (lf 1026927930309902400) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 1117015866312949856) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 8707854071681992327180) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 8560289170271767347292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581619609750) (lf 95668786282536) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9298010295745849426076) (lf 16577822828) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1062977070778040484) (lf 1153049056546455566) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178765)) (node (node (lf 8412526040113757855876) (lf 136354743648356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 8781280757807751200776) (lf 745551) (lf 745551)) (node (lf 139104127393965) (lf 130857453863016) (lf 139104127393965) (lf 139104127393965)) (lf 3211601)))) (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 128105521160357) (lf 8265096191712208519192) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465223) (lf 130851011411976) (lf 5436465223) (lf 5436465223)) (node (lf 7449976937) (lf 8707755000186771390490) (lf 7449976937) (lf 7449976937))) (node (node (lf 147336437276676) (lf 810733704162213916) (lf 147336437276676) (lf 147336437276676)) (node (lf 1532083) (lf 8412724196293774934056) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 122055186694156) (lf 16846135515) (lf 16846135515)) (node (lf 141303956283625) (lf 8191246171619522560036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143888236557) (lf 1144037463741677664) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078618) (lf 936847137911209992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321697) (lf 15838576654) (lf 6510321697) (lf 6510321697)) (lf 2105473)) (node (node (lf 123705863954585) (lf 102266258800686) (lf 123705863954585) (lf 123705863954585)) (node (lf 8657575997) (lf 1071955128611618852) (lf 8657575997) (lf 8657575997)) (node (lf 66527500755045) (lf 127554087092256) (lf 66527500755045) (lf 66527500755045)) (lf 3211553))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 368653) (lf 8412471988117571960860) (lf 368653) (lf 368653)) (node (lf 15034097864) (lf 8560009900915381501960) (lf 15034097864) (lf 15034097864)) (node (lf 1007733) (lf 8781713113267584204826) (lf 1007733) (lf 1007733))) (node (node (lf 10109185075051814371347) (lf 109961767116830) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1515699) (lf 1117002670294368300) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 8117288045344570212364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816747) (lf 8117459208518689669180) (lf 17114816747) (lf 17114816747))) (node (node (lf 121508719730843) (lf 86871887822876) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 999897532962947084) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345375905) (lf 846766893925957646) (lf 141302345375905) (lf 141302345375905)) (lf 8658034785)) (node (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (node (lf 1728707) (lf 1153057308252569680) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 122058407919676) (lf 136904835670185) (lf 136904835670185)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 11543863340) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 9371954881531346681884) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283858) (lf 8781587002582412951560) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007157) (lf 8117459193125526880288) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 878307492533633076) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 9150539929242110165056) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976408625308) (lf 8117459182130410602508) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768237) (lf 8191345275000580702288) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52229017165839) (lf 94568603549726) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 12013748250) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315726437) (lf 999913472794427406) (lf 7315726437) (lf 7315726437)) (lf 1157564758855778496)) (node (node (lf 125905692598437) (lf 17047289982) (lf 125905692598437) (lf 125905692598437)) (node (lf 963880284776317062) (lf 630578715562180616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501035) (lf 130855843250256) (lf 8389501035) (lf 8389501035)) (lf 3162439))) (node (node (node (lf 1188972293469052932) (lf 15302418532) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15973343398) (lf 900822191330246696) (lf 15973343398) (lf 15973343398)) (node (lf 8120967255) (lf 720652908340822028) (lf 8120967255) (lf 8120967255)) (node (lf 16980549845) (lf 9445723845626832846880) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404368998033204142098) (lf 1135012668542779456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 1117019164847833190) (lf 16711622825) (lf 16711622825)) (node (lf 1008928926708973726) (lf 8707863078881247084556) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445872513900345131196) (lf 8707908158857985982556) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749213) (lf 13423149096) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228341791) (lf 17181335680) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 90170288537626) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 11745435815) (lf 5829873772398985314328) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 846751500762988552) (lf 1679555) (lf 1679555)) (node (lf 1135037413930401964) (lf 140753461313646) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3162451)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1044936279962468516) (lf 9150548914451132366872) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989319) (lf 8117261021547782684680) (lf 6375989319) (lf 6375989319)) (node (lf 7449944145) (lf 8707800036183045177370) (lf 7449944145) (lf 7449944145))) (node (node (lf 774704907278172292) (lf 954848892238331932) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 7822203208151649861676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 140746884644876) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 8707800041680603316260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069837) (lf 1117019164512288870) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 1062947927477813256) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838161) (lf 936833390257324046) (lf 8657838161) (lf 8657838161)) (lf 8658083961)) (node (node (lf 123708011454621) (lf 117659421818926) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 1071960077420576828) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121032805) (lf 103365099356196) (lf 8121032805) (lf 8121032805)) (lf 3309861))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 7315234853) (lf 7084324429206577840156) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 7674584199774221926408) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8117306070738196004896) (lf 2007267) (lf 2007267))) (node (node (lf 945853788618670227) (lf 1026927928699289640) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023609) (lf 9150611975841031946284) (lf 2023609) (lf 2023609)) (node (lf 123709890977949) (lf 8781370831999322030092) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 8191291226307494019142) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 98966515908636) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 1153019920293822476) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005126304) (lf 999889283538255886) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304359002337)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (node (lf 21743960068) (lf 1071977669606621276) (lf 21743960068) (lf 21743960068)) (node (lf 1117020815994978472) (lf 140750105870396) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (node (lf 103365704188044) (lf 7822176178857304195102) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976631495) (lf 8707854069482969071624) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 8781541979780278698016) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520954929289) (lf 1144021519816441908) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 9298276011418640646208) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 9445624755439914237964) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 9445723872015111913552) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606352326811) (lf 116558836432926) (lf 122606352326811) (lf 122606352326811)) (node (lf 103915996946589) (lf 13289021510) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598678076773038304280612) (lf 999920069864292366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227907)) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 6051162634893771505672) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389500973) (lf 129757136912476) (lf 8389500973) (lf 8389500973)) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 16912572540) (lf 92919001325701) (lf 92919001325701)) (node (lf 385069) (lf 963880282695057448) (lf 385069) (lf 385069)) (node (lf 6510256153) (lf 936825693675831308) (lf 6510256153) (lf 6510256153)) (node (lf 16443416757) (lf 8707908125872637149216) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 139651400097918) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124059) (lf 9298167936022699835476) (lf 4094124059) (lf 4094124059)) (node (lf 1843297) (lf 9445777877827245113356) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 9445795936206219739228) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293663) (lf 138549740404776) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 1112511164086730778) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643271) (lf 120956614574106) (lf 128108608643271) (lf 128108608643271)) (lf 3244303)) (node (node (lf 15503581351) (lf 900806797093486616) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 1044909887320080392) (lf 1794243) (lf 1794243)) (node (lf 8523735143) (lf 8191075029336124031002) (lf 8523735143) (lf 8523735143)) (lf 3244381)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1342104577880981538) (lf 7822131141761518780444) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6375989263) (lf 8781343808202534502408) (lf 6375989263) (lf 6375989263)) (node (lf 8657936489) (lf 8560280126788628873242) (lf 8657936489) (lf 8657936489))) (node (node (lf 7527046286980775231620) (lf 1008892087766876188) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 7084387488397454164012) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 7674539165976971395084) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 8781641061171104284708) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384602653) (lf 1135043458626453624) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 806229005090111500) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 846764694902669326) (lf 141302345490653) (lf 141302345490653)) (lf 8658083905)) (node (node (lf 8265006124671624773784) (lf 105565196386356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 1044943977214443590) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 122056797306916) (lf 136904835916005) (lf 136904835916005)) (lf 3309867))) (node (node (node (lf 106501) (lf 3441023) (lf 106501) (lf 106501)) (node (lf 4094009381) (lf 7084360458003596869660) (lf 4094009381) (lf 4094009381)) (node (lf 8043744303020015894674) (lf 8117414143935113560072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 8781388857392947822624) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 1144021519011135528) (lf 10268893319) (lf 10268893319)) (node (lf 1564839) (lf 9297996781644673400884) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 8117306059743079727116) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 8191345269503022563398) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8117414157133615939724) (lf 116558702215196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187757) (lf 2023438) (lf 106115557187757) (lf 106115557187757)) (node (lf 7181475939) (lf 1044938474622779406) (lf 7181475939) (lf 7181475939)) (lf 141304358772929)) (node (node (lf 95119098552483) (lf 136352327729216) (lf 95119098552483) (lf 95119098552483)) (node (lf 1468229559387799623) (lf 1153057309192093790) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 909419) (lf 127556637229126) (lf 909419) (lf 909419)) (lf 3522881))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 8412553054010376405022) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951430) (lf 8781650052977196253192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564565) (lf 8560226086891635212320) (lf 7852564565) (lf 7852564565))) (node (node (lf 101165338640520) (lf 1144021520219095098) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 1117009269243183188) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 8781587004781436207116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719037) (lf 9445732879214366670928) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 855771900802187414) (lf 136350046027806) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7084401006900703232156) (lf 14899634270) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081112293) (lf 1153042459476590606) (lf 134706081112293) (lf 134706081112293)) (lf 3178761)) (node (node (lf 8412526040113757855906) (lf 126458870415456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362699792520) (lf 8117197971152999383048) (lf 114362699792520) (lf 114362699792520)) (node (lf 139104127639725) (lf 129757271130206) (lf 139104127639725) (lf 139104127639725)) (lf 3260747))) (node (node (node (lf 900803497552822404) (lf 954870333587488792) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 368681) (lf 1117002670025932840) (lf 368681) (lf 368681)) (node (lf 1549291054145634328) (lf 1152998479010840588) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 974951) (lf 9445795903220870905888) (lf 974951) (lf 974951))) (node (node (lf 102815008776339) (lf 1117009268907638868) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 9372063005305799114848) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051105) (lf 10737680398) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887615) (lf 9445795942803289505896) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756950164884652056) (lf 102266124582956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 936847139521822752) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 130852219371546) (lf 131407143526599) (lf 131407143526599)) (lf 3391763)) (node (node (lf 2751766537) (lf 7084333434206809341976) (lf 2751766537) (lf 2751766537)) (node (lf 1925259) (lf 90169080578056) (lf 1925259) (lf 1925259)) (node (lf 131407411994799) (lf 7305649328194964455450) (lf 131407411994799) (lf 131407411994799)) (lf 3162463))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 1008916277895102488) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906611405) (lf 122054918258696) (lf 15906611405) (lf 15906611405)) (node (lf 139654017663150) (lf 7674737332057157451802) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1155211) (lf 756690508633669660) (lf 1155211) (lf 1155211)) (node (lf 483379) (lf 9150539916047970631720) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 108861046964236) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 8707709969688055742500) (lf 2023639) (lf 2023639))) (node (node (lf 8043618171440365453450) (lf 1117015862219309152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004373065261234) (lf 806234502379896840) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332689952801) (lf 14764703758) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099734106302)) (node (node (lf 106113677910173) (lf 136350985551916) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 990890335318802468) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 114359947362336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293467))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 7084306414808068325404) (lf 1417261) (lf 1417261)) (node (lf 123159329734856) (lf 7674566185375712411656) (lf 123159329734856) (lf 123159329734856)) (node (lf 1056873) (lf 9445732849527552720922) (lf 1056873) (lf 1056873))) (node (node (lf 9961593105864873598982) (lf 783713205909569566) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1098979476296319140) (lf 954873083708735532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861204) (lf 6936696424625011425292) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 8781713118765142343716) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682651) (lf 13423018008) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977629) (lf 1112497969007476748) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474257) (lf 1044923081459761166) (lf 141302345474257) (lf 141302345474257)) (lf 8658067553)) (node (node (lf 319523) (lf 13423296570) (lf 319523) (lf 319523)) (node (lf 1153027620231119008) (lf 1044949474772582480) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835899593) (lf 108864268189756) (lf 136904835899593) (lf 136904835899593)) (lf 3424565))) (node (node (node (lf 90169349832837) (lf 13087522846) (lf 90169349832837) (lf 90169349832837)) (node (lf 7315234829) (lf 9298023790048298139676) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 8117504215927661133832) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859763) (lf 8560136014899087638560) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 1135014320024813612) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 9298023806540972556346) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 8117414146134136815628) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658288700) (lf 9445732873716808532038) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52229017165851) (lf 138548935098396) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021037) (lf 127555362160654) (lf 139100906021037) (lf 139100906021037)) (node (lf 8634112179769926238370) (lf 1062958370958917646) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410592)) (node (node (lf 125906229436579) (lf 15302459492) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007083520135) (lf 1153051258992459884) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846282987) (lf 122059750096976) (lf 16846282987) (lf 16846282987)) (lf 3260741))) (node (node (node (lf 1188963496369373188) (lf 14362894422) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7449468943) (lf 6420241649148895789096) (lf 7449468943) (lf 7449468943)) (node (lf 6510272597) (lf 9445795890026731372552) (lf 6510272597) (lf 6510272597)) (node (lf 16712114389) (lf 8560280130087163756576) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437539397651) (lf 1035935129564659776) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953526425) (lf 1135030264822464608) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 8781641047976964751372) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664527037) (lf 8707863122861712195676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552459926) (lf 98967321215016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808193998979228) (lf 15972810803) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099005867797004452) (lf 1153051255569743886) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195149)) (node (node (lf 1368103) (lf 138555109113976) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 9445363544462503018504) (lf 876623) (lf 876623)) (node (lf 1135037413930598604) (lf 140753058660456) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 8412670144302153367576) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 140746616209416) (lf 6376005711) (lf 6376005711)) (node (lf 7449976913) (lf 8117504225823265783834) (lf 7449976913) (lf 7449976913))) (node (node (lf 147337511018500) (lf 878300893853155356) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466531) (lf 9150593959243499175976) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 127552744914956) (lf 14832853147) (lf 14832853147)) (node (lf 141303956185273) (lf 8707755005684329529380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537319477275) (lf 1117018065000661092) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 999897532694511624) (lf 1548349) (lf 1548349)) (node (lf 70925010313297) (lf 15972810766) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841401)) (node (node (lf 123708011454623) (lf 105564793733166) (lf 123708011454623) (lf 123708011454623)) (node (lf 8657575969) (lf 1153019921904435236) (lf 8657575969) (lf 8657575969)) (node (lf 57731273498665) (lf 129753110380576) (lf 57731273498665) (lf 57731273498665)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 892973) (lf 9150341751067296202780) (lf 892973) (lf 892973)) (node (lf 12470404365078758055954) (lf 8707583853505326350344) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 111830139851395718072385586) (lf 6936714450018637217824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 954870333990141982) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 8265096202707324796972) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 8191075021639542636556) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816731) (lf 8560181066288524214332) (lf 17114816731) (lf 17114816731))) (node (node (lf 103914654638221) (lf 92369446043676) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 1044933529236733964) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942032) (lf 891802890870751246) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 8658034753)) (node (node (lf 1017911383462019235) (lf 138550948364346) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 999920075568562268) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425608) (lf 127555966140476) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408183))) (node (node (node (lf 1543626759) (lf 13087637548) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884133) (lf 9150611967044938924060) (lf 130304812884133) (lf 130304812884133)) (node (lf 16376365269) (lf 9445669789237164769288) (lf 16376365269) (lf 16376365269)) (node (lf 8389599349) (lf 8191246169420499304480) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910025) (lf 954870335466537012) (lf 1677910025) (lf 1677910025)) (node (lf 3825639449) (lf 9150593972437638709312) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 8191246158425383026700) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 8560280156475442823248) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52228882915343) (lf 95668115193886) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 12013797408) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047258149) (lf 1044949469739221006) (lf 7047258149) (lf 7047258149)) (lf 1157563659344150720)) (node (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 76974940848136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478821) (lf 140751448047696) (lf 68726792478821) (lf 68726792478821)) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 15436636262) (lf 92919001325703) (lf 92919001325703)) (node (lf 15973466287) (lf 7822257249148155150376) (lf 15973466287) (lf 15973466287)) (node (lf 6510272537) (lf 738667307118739468) (lf 6510272537) (lf 6510272537)) (node (lf 16980549813) (lf 8560289137286418513952) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426501156891) (lf 1135014321366990912) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 8265105231896812109908) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479582) (lf 9445732841830971326476) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445872513900345000124) (lf 8781695135152958406748) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 53328528793629) (lf 123156577386536) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 17180917879) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 103364428267546) (lf 61029942616135) (lf 61029942616135)) (lf 3326221)) (node (node (lf 15503532199) (lf 7084252369413516525592) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 891787497707782152) (lf 1794253) (lf 1794253)) (node (lf 9298226494919463764140) (lf 6936696432321592819738) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 9150593950447406153752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731143) (lf 8191047997842755108872) (lf 7449731143) (lf 7449731143)) (node (lf 909417) (lf 8781587012478017601562) (lf 909417) (lf 909417))) (node (node (lf 918820095354028164) (lf 954870333855924252) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11363716799950966136882) (lf 6862999537914772619308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569883) (lf 5903651734897633214476) (lf 14698569883) (lf 14698569883)) (node (lf 1121531563521933496) (lf 8781587017975575740452) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569883) (lf 1135033563021803622) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 1071955126732570632) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510223393) (lf 1044919782924828686) (lf 6510223393) (lf 6510223393)) (lf 70927023808609)) (node (node (lf 123708011454617) (lf 123156980039726) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171361) (lf 936857586157355078) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258153) (lf 108862657576996) (lf 7047258153) (lf 7047258153)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 8264916049926136627228) (lf 4094009357) (lf 4094009357)) (node (lf 14698602707) (lf 8117306057544056471560) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8191093047033168429088) (lf 2007251) (lf 2007251))) (node (node (lf 2080579607) (lf 1035935127954047016) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 7822257252446690033710) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 9445453618654073847820) (lf 139103053766869) (lf 139103053766869)) (node (lf 9372081034554964132026) (lf 8560226107782356140102) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 846764701413228684) (lf 102265050841116) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570745373) (lf 417806) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564843680) (lf 1062939679260966926) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304359002305)) (node (node (lf 55528894308389) (lf 123158187999296) (lf 55528894308389) (lf 55528894308389)) (node (lf 21744091140) (lf 1153042462899437660) (lf 21744091140) (lf 21744091140)) (node (lf 1925227) (lf 114362497499206) (lf 1925227) (lf 1925227)) (lf 3522875))) (node (node (node (lf 10134560903) (lf 12483387450) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961380) (lf 8264898036627138740254) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976631447) (lf 8781641045777941495816) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 9445624766435030515744) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349897) (lf 864793392365174842) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639529) (lf 9372062987713613070400) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 8117504218126684389388) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 8560289163674697580624) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606352326807) (lf 117658348077086) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971885) (lf 13960110160) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132963) (lf 1044956066809085966) (lf 130307766132963) (lf 130307766132963)) (lf 3252619)) (node (node (lf 125905692565637) (lf 123159664394326) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 6936606350433440595976) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 130856648556636) (lf 68726792429613) (lf 68726792429613)) (lf 3162443))) (node (node (node (lf 110511187370117) (lf 16913031292) (lf 110511187370117) (lf 110511187370117)) (node (lf 385065) (lf 1008916278968844328) (lf 385065) (lf 385065)) (node (lf 8120868889) (lf 990868890009583628) (lf 8120868889) (lf 8120868889)) (node (lf 9298276040562678857908) (lf 8781695102167609573408) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407194837147) (lf 963886881576763476) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341787) (lf 9372062998708729348180) (lf 4228341787) (lf 4228341787)) (node (lf 6510338141) (lf 8781713105571002810380) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634747966) (lf 8781695136252470034526) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342732825) (lf 139649252048936) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 1071955127940530202) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777095) (lf 122056126218266) (lf 131407277777095) (lf 131407277777095)) (lf 3260687)) (node (node (lf 15503515783) (lf 8264852997332330070040) (lf 15503515783) (lf 15503515783)) (node (lf 1925315) (lf 1062924286097997832) (lf 1925315) (lf 1925315)) (node (lf 7449927727) (lf 8560009910810986151962) (lf 7449927727) (lf 7449927727)) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 1342130966160048162) (lf 7895918118056491204636) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449731087) (lf 9445426594857286320136) (lf 7449731087) (lf 7449731087)) (node (lf 893033) (lf 8707854079378573721626) (lf 893033) (lf 893033))) (node (node (lf 1215997190170861574) (lf 1008913529384468508) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702859460773) (lf 8264979109117012951084) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057749) (lf 8117261023746805940236) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 9445723847825856102436) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 1144050654123114616) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 1112473779751305228) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212065) (lf 891800691847462926) (lf 123710025212065) (lf 123710025212065)) (lf 70927023611969)) (node (node (lf 1008911880453079196) (lf 13423247412) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194305118368) (lf 1062958375723958342) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608659657) (lf 127554355527716) (lf 128108608659657) (lf 128108608659657)) (lf 3326251))) (node (node (node (lf 303109) (lf 13087473688) (lf 303109) (lf 303109)) (node (lf 3020201997) (lf 9297969746852769595420) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 8560136001704948105224) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 9445471644047699640352) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 837764098019508268) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 9298023803242437673012) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 8191093036038052151308) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889361469) (lf 8560280150977884684358) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 990895282651873420) (lf 117658213859356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187741) (lf 98417028366350) (lf 106115557187741) (lf 106115557187741)) (node (lf 7181492323) (lf 936857579513495566) (lf 7181492323) (lf 7181492323)) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 138551351017536) (lf 99517145063587) (lf 99517145063587)) (node (lf 1468220762757849094) (lf 1062977067421630568) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040960235) (lf 129755660517446) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 1638539) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 8265006123018195828766) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 9445732839631948070920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 8707800039481580060704) (lf 7852564533) (lf 7852564533))) (node (node (lf 828750302635278472) (lf 109964250579008) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 1008923977697722454) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 9445669791436188024844) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224653533) (lf 8781695128555888640080) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999887088878043286) (lf 138549069316126) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 9298023808194401697964) (lf 15570722920) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307766132901) (lf 1044957166320730126) (lf 130307766132901) (lf 130307766132901)) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 136354475212896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747592) (lf 8190984947447971807240) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590605) (lf 130856782774366) (lf 139104127590605) (lf 139104127590605)) (lf 3293515))) (node (node (node (lf 900812293645844612) (lf 1008913529116033048) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 532525) (lf 1135017068535447592) (lf 532525) (lf 532525)) (node (lf 1549304248956256280) (lf 84671790792716) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974935) (lf 9445804910420125663264) (lf 974935) (lf 974935))) (node (node (lf 120407194820755) (lf 1135023663659057236) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001528627387) (lf 806221308240166920) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510338129) (lf 11006148622) (lf 6510338129) (lf 6510338129)) (node (lf 141304358756543) (lf 9445804950002544263272) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516225564) (lf 105564659515436) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325087) (lf 990890335050367008) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 140747824168986) (lf 131407143297191) (lf 131407143297191)) (lf 3162395)) (node (node (lf 7046766629) (lf 900818891721572376) (lf 7046766629) (lf 7046766629)) (node (lf 1053962173263921290) (lf 103363220307976) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 140203773485231) (lf 7674584209669826576410) (lf 140203773485231) (lf 140203773485231)) (lf 3211615))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (node (lf 128104447402121) (lf 1117002668952191000) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832738445) (lf 127552476479496) (lf 14832738445) (lf 14832738445)) (node (lf 139654017630382) (lf 8117459189826991996954) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1269899) (lf 878294296783290396) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 8265105207707556298792) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 114358605185036) (lf 14967087323) (lf 14967087323)) (node (lf 8658034793) (lf 7674737337554715590692) (lf 8658034793) (lf 8658034793))) (node (node (lf 8043618172539877081226) (lf 1117015865977405536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150620029082) (lf 846775145363636232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321745) (lf 14898937870) (lf 6510321745) (lf 6510321745)) (lf 9445881521099733975230)) (node (node (lf 123705863954589) (lf 138550008840236) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 1044933530847346724) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 120957017227296) (lf 1908841) (lf 1908841)) (lf 3391773))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 368677) (lf 900812294920142876) (lf 368677) (lf 368677)) (node (lf 14027423944) (lf 8117288043145546956808) (lf 14027423944) (lf 14027423944)) (node (lf 860241) (lf 8707908122574102265882) (lf 860241) (lf 860241))) (node (node (lf 1204243) (lf 878300893987373086) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 963880282963492908) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839366271999406669852) (lf 7305631306099873546252) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599003) (lf 9445795905419894161444) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 116558433779736) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311925) (lf 936847138179645452) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890896033) (lf 1071944679626637326) (lf 123709890896033) (lf 123709890896033)) (lf 8658067521)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620096901280) (lf 1062963873282097232) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136904835899561) (lf 114361826410556) (lf 136904835899561) (lf 136904835899561)) (lf 3473717))) (node (node (node (lf 1105927) (lf 11275427880) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 9150593952646429409308) (lf 33538124849165) (lf 33538124849165)) (node (lf 14765695186) (lf 8191291192222633558024) (lf 14765695186) (lf 14765695186)) (node (lf 1728691) (lf 8781496943784004911136) (lf 1728691) (lf 1728691))) (node (node (lf 14429642887) (lf 109962840858670) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 9150539925943575281722) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 8560136003903971360780) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672121417788) (lf 9445777909713082318918) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18144022421519) (lf 139648446742556) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021021) (lf 129754385448974) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 1153030364848504846) (lf 1876069) (lf 1876069)) (lf 1157564759124410560)) (node (node (lf 99517413531813) (lf 16644636792) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 1153052358504087662) (lf 127008023044231) (lf 127008023044231)) (node (lf 1126030764565946594) (lf 127557308317776) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3293509))) (node (node (node (lf 1188972292462395396) (lf 15033524320) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12752117926) (lf 900815594260381736) (lf 12752117926) (lf 12752117926)) (node (lf 8120885333) (lf 9445804897225986129928) (lf 8120885333) (lf 8120885333)) (node (lf 16712114357) (lf 8707854082677108604960) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738707987) (lf 1116998270033264704) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 1144037464077221984) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 9445723834631716569100) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664395965) (lf 8781650099156684619868) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 15973376110) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 1153052355081388046) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244301)) (node (node (lf 6912548903) (lf 139654620758136) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 9126920200) (lf 876635) (lf 876635)) (node (lf 1135037413930598572) (lf 130857722298476) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260753)))) (node (node (node (node (lf 1161947396767268868) (lf 3539303) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 128105521160329) (lf 9150539907251877609496) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747535) (lf 6936669400828223897608) (lf 7449747535) (lf 7449747535)) (node (lf 909421) (lf 8191291202118238208026) (lf 909421) (lf 909421))) (node (node (lf 147337511141389) (lf 837755301926486044) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466515) (lf 7084333445201925619756) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 129751768203276) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284712) (lf 8117504231320823922724) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51129505521691) (lf 1135032463510175844) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026805) (lf 1044933528968298504) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555735073) (lf 17180917774) (lf 53332555735073) (lf 53332555735073)) (lf 8658083965)) (node (node (lf 106113677893785) (lf 13423198254) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 891816092325429308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032807) (lf 130852622024736) (lf 8121032807) (lf 8121032807)) (lf 3326241))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009381) (lf 6641602571436743295004) (lf 4094009381) (lf 4094009381)) (node (lf 14430150867) (lf 9445453616455050592264) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 7305649331493499338784) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 1144021518340046878) (lf 14161207443) (lf 14161207443)) (node (lf 1515687) (lf 8412670155297269645356) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 8560009903114404757516) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 8560280145480326545468) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682637) (lf 94568469331996) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 1062947927746248716) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976714698912) (lf 936838887815544846) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 8657838145)) (node (node (lf 1351717) (lf 13423345728) (lf 1351717) (lf 1351717)) (node (lf 6778691589) (lf 1044956071842349148) (lf 6778691589) (lf 6778691589)) (node (lf 1117020816129425576) (lf 129754989428796) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3522871))) (node (node (node (lf 4764852231) (lf 13087653934) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 9298275991627431346204) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 8191345235418162102280) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 8560181050895361425440) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797321) (lf 1116999922052169780) (lf 2214797321) (lf 2214797321)) (node (lf 8120639541) (lf 9298167925027583557696) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 8560181039900245147660) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 8707854109065387671632) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521357615255) (lf 105563719991326) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 12013830180) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852630117) (lf 1071971067906097166) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 125905424130181) (lf 123159530176596) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575395639430) (lf 5682227753418909384712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501029) (lf 122060555403356) (lf 8389501029) (lf 8389501029)) (lf 3227975))) (node (node (node (lf 110511187370119) (lf 16644137080) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154485289) (lf 900825489865179176) (lf 3154485289) (lf 3154485289)) (node (lf 8120885273) (lf 846753699786244108) (lf 8120885273) (lf 8120885273)) (node (lf 16443547861) (lf 8707863089876363362336) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426366930962) (lf 1144019867797536832) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9150449853405299277976) (lf 9150548947436481200212) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621446814) (lf 8707908114877520871436) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513899808129212) (lf 9445777921807710224476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342749209) (lf 125355600674856) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 936847139119169562) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 108861986488346) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162383)) (node (node (lf 15503515811) (lf 8264843990133075312664) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 936823494652575752) (lf 1925325) (lf 1925325)) (node (lf 1135037413527748780) (lf 7674566195271317061658) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468488) (lf 6862900449926877265948) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302181903) (lf 8559982879317617229832) (lf 5302181903) (lf 5302181903)) (node (lf 1056879) (lf 9445669799132769419290) (lf 1056879) (lf 1056879))) (node (node (lf 918828891447050372) (lf 963856091493089308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716797751741530148) (lf 7084360466799689891884) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846119067) (lf 6936669403027247153164) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315186360) (lf 8191345250811324891172) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477261) (lf 1144040762276560998) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 1153019920025387016) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010214945) (lf 1062934181702746126) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 864779649745649816) (lf 136351119769646) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197728441) (lf 990900781685899334) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500738601) (lf 114360215797796) (lf 66527500738601) (lf 66527500738601)) (lf 3195179))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 7315365933) (lf 7084333436405832597532) (lf 7315365933) (lf 7315365933)) (node (lf 14430134419) (lf 8707601867903835865096) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8560027928508030550048) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 1116999921246863400) (lf 10268893331) (lf 10268893331)) (node (lf 1466535) (lf 900825490267832366) (lf 1466535) (lf 1466535)) (node (lf 139103053766813) (lf 7305649320498383061004) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 8707800060372300988486) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084556) (lf 105563585773596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 95509714830349899919622172) (lf 1466382) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1153045214430625952) (lf 1153011673150554126) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304358969569)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (node (lf 178127595274244) (lf 1044957171353976926) (lf 178127595274244) (lf 178127595274244)) (node (lf 7449976939) (lf 120959567364166) (lf 7449976939) (lf 7449976939)) (lf 3178813))) (node (node (node (lf 11208302727) (lf 13087752250) (lf 11208302727) (lf 11208302727)) (node (lf 129753983254668) (lf 6862963501421172195358) (lf 129753983254668) (lf 129753983254668)) (node (lf 118211661586583) (lf 9445723832432693313544) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 8117504229121800667168) (lf 8389566549) (lf 8389566549))) (node (node (lf 87971199107208) (lf 109963646165050) (lf 87971199107208) (lf 87971199107208)) (node (lf 8120639513) (lf 1008922878186094676) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 8191291194421656813580) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719085) (lf 8707863116264642429008) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365609119) (lf 123155906297886) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971869) (lf 13959618640) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474425509) (lf 1062970465587003406) (lf 128108474425509) (lf 128108474425509)) (lf 3318163)) (node (node (lf 125906229436549) (lf 139652339056726) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035209) (lf 7305541231908302716936) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639781) (lf 140752253354076) (lf 139104127639781) (lf 139104127639781)) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 17047249022) (lf 110512261243017) (lf 110512261243017)) (node (lf 532527) (lf 1026930677478359080) (lf 532527) (lf 532527)) (node (lf 8120967193) (lf 999876089398542348) (lf 8120967193) (lf 8120967193)) (node (lf 991351) (lf 9445777888822361391136) (lf 991351) (lf 991351))) (node (node (lf 102814874558611) (lf 1008922877850550356) (lf 102814874558611) (lf 102814874558611)) (node (lf 8254873627) (lf 9150593984532266614870) (lf 8254873627) (lf 8254873627)) (node (lf 53332690051153) (lf 9445795892225754628108) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985967) (lf 9445777922907221852254) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53330676293657) (lf 95669054717996) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 806234503990509600) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777063) (lf 127553684439066) (lf 131407277777063) (lf 131407277777063)) (lf 3293455)) (node (node (lf 1384489) (lf 7084306412609045069848) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 84671522357256) (lf 1925339) (lf 1925339)) (node (lf 8523735087) (lf 8707583863400931000346) (lf 8523735087) (lf 8523735087)) (lf 3293533)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370924) (lf 8264852999531353325596) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1712209) (lf 6051252706886319079432) (lf 1712209) (lf 1712209)) (node (lf 1056877) (lf 9445723842328297963546) (lf 1056877) (lf 1056877))) (node (node (lf 1216014782356905990) (lf 1116978478823964700) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 846777897163571364) (lf 9297996777246626889772) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555767837) (lf 8191048000041778364428) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 8707863092075386617892) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020038606860) (lf 1144052853146370172) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570860077) (lf 806234502648332300) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490641) (lf 936836688792256526) (lf 141302345490641) (lf 141302345490641)) (lf 8658067577)) (node (node (lf 1008911880453079192) (lf 123157382692916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231151800) (lf 1153030368271532102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915977) (lf 129753378816036) (lf 136904835915977) (lf 136904835915977)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 10470121500) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 7084387479601361141788) (lf 7315234853) (lf 7315234853)) (node (lf 696403) (lf 8117459179931387346952) (lf 696403) (lf 696403)) (node (lf 2056403) (lf 7305757417884556427296) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 1008900883859898412) (lf 10671546515) (lf 10671546515)) (node (lf 2023615) (lf 954873084245606452) (lf 2023615) (lf 2023615)) (node (lf 139103053717661) (lf 8560027917512914272268) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 8707854103567829532742) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282853224588) (lf 123155772080156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472891) (lf 103366105989134) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 990900775847247886) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 125905424130211) (lf 139650862661696) (lf 125905424130211) (lf 125905424130211)) (node (lf 1468229558850871302) (lf 1153049059969204328) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15906726115) (lf 130855172161606) (lf 15906726115) (lf 15906726115)) (lf 3178821))) (node (node (node (lf 891803995751907463) (lf 1638595) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 385039) (lf 954873082769211422) (lf 385039) (lf 385039)) (node (lf 1108003719927611542) (lf 8707908112678497615880) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852433461) (lf 8781587015776552484896) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165808427144) (lf 954868683447631936) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622745) (lf 1117010368754810966) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 8191345237617185357836) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653501) (lf 9445777915210640457808) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627843104918) (lf 139648580960286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 15570231400) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079461) (lf 1071978764487606286) (lf 134706081079461) (lf 134706081079461)) (lf 3227913)) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839325832) (lf 8559919828922833928200) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590573) (lf 140752387571806) (lf 139104127590573) (lf 139104127590573)) (lf 3342667))) (node (node (node (lf 7379454317793297612932) (lf 1116999920173121560) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 532521) (lf 1144024267790204968) (lf 532521) (lf 532521)) (node (lf 1794139) (lf 87970325725196) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 7305757420083579682852) (lf 2040055) (lf 2040055))) (node (node (lf 6862900449933387776138) (lf 1135023667417153620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 12013600776) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 12616957966) (lf 8657838175) (lf 8657838175)) (node (lf 140204578824415) (lf 9445804952201567518828) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10625756967207516225560) (lf 13423181868) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325179) (lf 1112511164489383968) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 90170691190816) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195163)) (node (node (lf 57727112224777) (lf 8265006119719660945432) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832771277) (lf 108860778528776) (lf 14832771277) (lf 14832771277)) (node (lf 140203773452463) (lf 8191093043734633545754) (lf 140203773452463) (lf 140203773452463)) (lf 3244383))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 7896161310237346398232) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480269) (lf 129751499767816) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712696983726) (lf 8560181047596826542106) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155085) (lf 774704907143184412) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 9150548923247225389096) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 120955675049996) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950943288) (lf 8117459195324550135844) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 1126003273486450842) (lf 891811141637423112) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838173) (lf 15570108430) (lf 8657838173) (lf 8657838173)) (lf 9408965512754617893054)) (node (node (lf 106113677910169) (lf 98967723868206) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362575905) (lf 1062947929356861476) (lf 4362575905) (lf 4362575905)) (node (lf 7047274597) (lf 122056528871456) (lf 7047274597) (lf 7047274597)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 499757) (lf 8264898035527627112476) (lf 499757) (lf 499757)) (node (lf 15034097868) (lf 8191075019440519381000) (lf 15034097868) (lf 15034097868)) (node (lf 1056849) (lf 9445777885523826507802) (lf 1056849) (lf 1056849))) (node (node (lf 5570256915) (lf 864777999202385950) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123072213014) (lf 1008916279237279788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 7674566187574735667212) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980598971) (lf 9445804912619148918820) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 123155503644696) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221912093) (lf 990890333708189708) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474209) (lf 1153009474127265806) (lf 141302345474209) (lf 141302345474209)) (lf 70926889394241)) (node (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 1071971072536854608) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 120958896275516) (lf 128108474212521) (lf 128108474212521)) (lf 3522869))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 9298167905236374257692) (lf 59926403915789) (lf 59926403915789)) (node (lf 16376307922) (lf 8560226073697495678984) (lf 16376307922) (lf 16376307922)) (node (lf 9224480056518695862450) (lf 7674737335355692335136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 837768496066019380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 954873085050912832) (lf 4362543157) (lf 4362543157)) (node (lf 9298154428528259072156) (lf 7674737324360576057356) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792886373586534460) (lf 9445795924111591833670) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636831121423) (lf 92369580261406) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557138605) (lf 130853897093134) (lf 106115557138605) (lf 106115557138605)) (node (lf 7315693667) (lf 990906273405468686) (lf 7315693667) (lf 7315693667)) (lf 1157564759124213952)) (node (node (lf 95119098552453) (lf 16913072252) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575462789314) (lf 1153057310265835630) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941613) (lf 129756331606096) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 1188972293469052934) (lf 15033983072) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130854635823270) (lf 900818892795314216) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839167513) (lf 9395355660) (lf 5839167513) (lf 5839167513)) (node (lf 16980549861) (lf 8781641058972081029152) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404224882845128286226) (lf 1116999922857476160) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 1117018065336205412) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479638) (lf 8560289126291302236172) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139104127525053) (lf 9445732885811436437596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18144022470681) (lf 105564391079976) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 17180917811) (lf 8523358271) (lf 8523358271)) (node (lf 1099008067021611172) (lf 87971265249306) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260685)) (node (node (lf 6912598055) (lf 139654889193596) (lf 6912598055) (lf 6912598055)) (node (lf 181426532859982) (lf 738665108095483912) (lf 181426532859982) (lf 181426532859982)) (node (lf 1067481769849749676) (lf 140753327095916) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 8265105198911463276568) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465167) (lf 7674539163777948139528) (lf 5436465167) (lf 5436465167)) (node (lf 8657952873) (lf 8560226083593100328986) (lf 8657952873) (lf 8657952873))) (node (node (lf 1206988891270258692) (lf 864776899690758172) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33538930286629) (lf 900815594528817196) (lf 33538930286629) (lf 33538930286629)) (node (lf 16846151899) (lf 130851279847436) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302812360888) (lf 8191291207615796346916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025421) (lf 1144039662764933220) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 1112516660436992008) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313249) (lf 720660604922314766) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841345)) (node (node (lf 123705863938201) (lf 116559910174766) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421857) (lf 1062952878165819452) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274537) (lf 140748226822176) (lf 7047274537) (lf 7047274537)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 3020201997) (lf 6862963500321660567580) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 7305649318299359805448) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 7674584212968361459744) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 878307491728326696) (lf 14161240211) (lf 14161240211)) (node (lf 1515671) (lf 8412724198492798189612) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 8707583855704349605900) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 8117504250012521594950) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 95667980976156) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 1071955127001006092) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564941984) (lf 990882084149297166) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304359002361)) (node (node (lf 55528088969251) (lf 116561118134336) (lf 55528088969251) (lf 55528088969251)) (node (lf 21744091220) (lf 1062970466325332060) (lf 21744091220) (lf 21744091220)) (node (lf 1049465172316979368) (lf 130854501072956) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3326265))) (node (node (node (lf 4764917767) (lf 12080734260) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884109) (lf 6862945487022662680606) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376054855) (lf 8560280116893024223240) (lf 6376054855) (lf 6376054855)) (node (lf 8121131093) (lf 8707755003485306273824) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410057) (lf 1135014320561684532) (lf 3825410057) (lf 3825410057)) (node (lf 8120705081) (lf 9371954901322555981888) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 8707754992490189996044) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 8781641085360360095824) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014166282395) (lf 13423067166) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472877) (lf 12617932860) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693605) (lf 1153035862406725646) (lf 7315693605) (lf 7315693605)) (lf 3195139)) (node (node (lf 99517413499013) (lf 125358553464916) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 5903588682303826657288) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 127558113624156) (lf 7315693613) (lf 7315693613)) (lf 3260743))) (node (node (node (lf 110512261111943) (lf 16644595832) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362461229) (lf 954873083440300072) (lf 4362461229) (lf 4362461229)) (node (lf 8120967253) (lf 891789696731037708) (lf 8120967253) (lf 8120967253)) (node (lf 16443547829) (lf 9445732852826087604256) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501148690) (lf 138551888470140) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1531963) (lf 9150593983432754987092) (lf 1531963) (lf 1531963)) (node (lf 1144036915530088606) (lf 8781695091172493295628) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445872510601273245884) (lf 8781713149551467921500) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 53328528793625) (lf 136350717116456) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 990890334647713818) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777123) (lf 114359544709146) (lf 131407277777123) (lf 131407277777123)) (lf 3211535)) (node (node (lf 11745419399) (lf 9150287705672744402968) (lf 11745419399) (lf 11745419399)) (node (lf 1679499) (lf 999873890375286792) (lf 1679499) (lf 1679499)) (node (lf 1957999) (lf 8117288053041151606810) (lf 1957999) (lf 1957999)) (lf 3195229)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 1044936279962452104) (lf 7084261378811794538524) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449862223) (lf 8707556831907562078216) (lf 7449862223) (lf 7449862223)) (node (lf 909393) (lf 8191345245313766752282) (lf 909393) (lf 909393))) (node (node (lf 918828892453707914) (lf 963877533110681628) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103916265447589) (lf 9297969755648862617644) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 7305604284502109274124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 8707854084876131860516) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521677) (lf 1135043454868357240) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 12013633548) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212113) (lf 738678302235164686) (lf 123710025212113) (lf 123710025212113)) (lf 8658083937)) (node (node (lf 1008894837821505688) (lf 102266661453876) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197728417) (lf 999907980940656710) (lf 141300197728417) (lf 141300197728417)) (node (lf 8121032745) (lf 120957285662756) (lf 8121032745) (lf 8121032745)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 7315234829) (lf 6862999529118679597084) (lf 7315234829) (lf 7315234829)) (node (lf 14698569875) (lf 7305757404690416893960) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 8707601881097975398432) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 1135014319756378152) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 7084387492795500675124) (lf 1466519) (lf 1466519)) (node (lf 123709890928845) (lf 7674584201973245181964) (lf 123709890928845) (lf 123709890928845)) (node (lf 70926889492573) (lf 9445669823322025230406) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990895282853224602) (lf 13423050780) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557187765) (lf 974862) (lf 106115557187765) (lf 106115557187765)) (node (lf 6913040483) (lf 891816085010481166) (lf 6913040483) (lf 6913040483)) (lf 141304358969537)) (node (node (lf 88255274378863047984037892) (lf 126456722931776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1071978769118249054) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 122059079008326) (lf 893035) (lf 893035)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 12886040640) (lf 13355786375) (lf 13355786375)) (node (lf 129754989961356) (lf 7084387480700872769566) (lf 129754989961356) (lf 129754989961356)) (node (lf 122609976533143) (lf 8560289124092278980616) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8191291205416773091360) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165808427158) (lf 1135009370007896122) (lf 101165808427158) (lf 101165808427158)) (node (lf 94300641436780481642561560) (lf 1026937276695609428) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 105784551419033653416149022) (lf 8560226075896518934540) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719069) (lf 8781650092559614853200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218076311) (lf 125354929586206) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905906333) (lf 14765416540) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 1071977664975962126) (lf 130307497681061) (lf 130307497681061)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 125359358771296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557309112518) (lf 7674476113383164837896) (lf 127557309112518) (lf 127557309112518)) (node (lf 130307900350637) (lf 127558247841886) (lf 130307900350637) (lf 130307900350637)) (lf 3244363))) (node (node (node (lf 756688309476966532) (lf 878287699444989976) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362444841) (lf 1035937876733116456) (lf 4362444841) (lf 4362444841)) (node (lf 1549304248956272724) (lf 1044912086343335948) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1040503) (lf 8781713116566119088160) (lf 1040503) (lf 1040503))) (node (node (lf 120407060603027) (lf 1117009265149542484) (lf 120407060603027) (lf 120407060603027)) (node (lf 94905178124558541550665754) (lf 9298276029010826690656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 10334978062) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 9445804944504986124382) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625612834976808796184) (lf 98967589650476) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 891811143248035872) (lf 17114341567) (lf 17114341567)) (node (lf 128108608413863) (lf 129752707727386) (lf 128108608413863) (lf 128108608413863)) (lf 3326223)) (node (node (lf 2751782921) (lf 8264898033328603856920) (lf 2751782921) (lf 2751782921)) (node (lf 1794187) (lf 87970057289736) (lf 1794187) (lf 1794187)) (node (lf 140203773485287) (lf 6936714446720102334490) (lf 140203773485287) (lf 140203773485287)) (lf 3342685)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 1342130966965354530) (lf 9150296715071022415900) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 184724396580942) (lf 6936696422425988169736) (lf 184724396580942) (lf 184724396580942)) (node (lf 893009) (lf 8560289133987883630618) (lf 893009) (lf 893009))) (node (node (lf 1216014783430647814) (lf 1116999920441557020) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424759972) (lf 900825490133614636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057693) (lf 8559982881516640485388) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 8781650068370359042084) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521223397517) (lf 86871619387416) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860061) (lf 846775145632071692) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025113761) (lf 990879885126008846) (lf 123710025113761) (lf 123710025113761)) (lf 70926889590881)) (node (node (lf 1008911880453062808) (lf 138550545711156) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595545760) (lf 990906279244038224) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835915945) (lf 130852890460196) (lf 136904835915945) (lf 136904835915945)) (lf 3375413))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (node (lf 4094009357) (lf 9297996768450533867548) (lf 4094009357) (lf 4094009357)) (node (lf 761941) (lf 8707754990291166740488) (lf 761941) (lf 761941)) (node (lf 2056371) (lf 8117414157129253093408) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 1008913530458210348) (lf 14429642899) (lf 14429642899)) (node (lf 1368215) (lf 1008916279774150708) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344076) (lf 8707601870102859120652) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419804) (lf 8781641079862801956934) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 108863664209934) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 999907975236206606) (lf 15504007331) (lf 15504007331)) (lf 141304224555201)) (node (node (lf 99517413499043) (lf 14228717652) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854511622) (lf 1153057309863182440) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16846266603) (lf 140750776959046) (lf 16846266603) (lf 16846266603)) (lf 3195205))) (node (node (node (lf 1122313) (lf 14228217940) (lf 1122313) (lf 1122313)) (node (lf 909359) (lf 9150539910550412492830) (lf 909359) (lf 909359)) (node (lf 1108007568553853078) (lf 9445777875628221857800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 9445669802431304302624) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 1008911878976176192) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1026943873765376096) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 8560280119092047478796) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224522429) (lf 9445804936808404729936) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581619609754) (lf 94569274638376) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9298023808194401632412) (lf 15839158380) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021611234) (lf 1071984262045827086) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326217)) (node (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309112456) (lf 8707493781512778776584) (lf 127557309112456) (lf 127557309112456)) (node (lf 130307497500845) (lf 129757942218856) (lf 130307497500845) (lf 130307497500845)) (lf 3178833))) (node (node (node (lf 900812294652502150) (lf 711654512359882780) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369129474180087848) (lf 7896161319033439420456) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6376104027) (lf 90169349013516) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 8117414159328276348964) (lf 2089207) (lf 2089207))) (node (node (lf 8043492070650799079562) (lf 1144030862913814612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 138001528610971) (lf 806229004821676040) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510338081) (lf 13288128526) (lf 6510338081) (lf 6510338081)) (lf 140204578824383)) (node (node (lf 10625756967207516209176) (lf 116559775957036) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 1062947929088426016) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394278) (lf 103364830920736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244315)) (node (node (lf 7046766601) (lf 954873082366558232) (lf 7046766601) (lf 7046766601)) (node (lf 15906513101) (lf 114358336749576) (lf 15906513101) (lf 15906513101)) (node (lf 139654017663206) (lf 8117414153830718210074) (lf 139654017663206) (lf 139654017663206)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p29752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416e28b8426a0b31e2c0bb48218802109a405c8211015415e0cd819705c60e7282ac5210dee1d1a829c2e300ed41460ff8f349c2b0bc470a504f82163262826c10b1add412e01c85491e99412628484a4a08f1294822d0110fc1410e171875d87360aec06c406990321d74033c0690002019a820c43f1f6940fe15d839a9f671a0c7d950178a2e405a181c28906051dee3bd88250f0d40f617582c29fc712147f1478d8f6e1e3281dc3fb2073170c2e0864682f70e1c0bd5037a0263ac420c8d3aa06b0ff42928422a0671004818c51f084d1b6629086d8a05f1c04275502d807e034c1038080a05709744ba50298dee180a813c6a7060540961d58646a04700f4049502185c60e6a80fc4f7094d40361f1900ca03b14a4213501b87fa40662928426a02f0ff421350158a3a109a3b5c7b70ed5404e2058db68f17203c3c55011904e1fba807c68308b94036178821ca017121437b851909d51ba633486e8a01304b404950078062022a802c3eb20071a0c33f84e6a00315cc3004fff806201923c0c80f0f011b6637b84ea8d9b1b3436c86469ffb0e441cc82c29ff70fa41f78ff9851a0a2c0164ff78a0a144c7304ff58dee1d0a764cec91fe613ec2828ee69fe73b2476884f31db13b2627e85110a0e3b227f8c0210026101c04c4fef80f601e417380d69fdb079478040db85ce036a7f5c0bf08b53dce33f837d1ee51c1633f87049fd30d0c35386e8923b0ba410a49178d3219dc38685f50de523b614382dd05410c06144830091d3245c48e88e90e1623b248ec7150e4224727f3c0630edb1db441287589fcb0abc15581629f0f3e1c4364fe38a3613127f0c0471fbf022c3b188270eb6018a3eec7dd07cd3f7620f83b11fb71efc3f04fd980723f5e045841f1fab1dac3db87e686030dec1804fd386ee0e72348c67d0d212a1e33e8a869fa320643ae4fcf90da1c7c43246958cfa1a527c4c26503e217fa419cf8910653cc633e8f309f9b0bac7984fcb87de109a0acc0c302b13f2605b80d69f0b0dcc7c242f78506038417b4fc785060bda7e2c2af0556056241ac83510653f0e33e82e90d1d3f06241814b01d13efe15d83a29f7b10fc1d84fad9f5a022a7ddc76f0f7f209c3df4fb9870209927dbcf1b0ec13ed601c8faf01112a1e2d48a869f67030c216845c9f63022c7d7c3b11f5b1dac3db87c69f571f3440c87708f731ee43dd88308f4720843d147b1906a1ec27d4c1e904ca0aac1084fa786fe099247fc83d11fe21027d2c085010632ac649814b18d13e8e0f585809f430dcc7cb4f9f821235e27cec5530c8d3dc633e82e91ee13e6e33e85a50d1d3e6633e8f709f2f07a41324dab8c7a1baa472c3810c01237e472872b0e52237a3d3c11b1b551d5e3ab87a685270a0414948ff82d2215a46ec8ff0e2a23727c7c08501063e3c7cb8c89021235ca7cbc08502923e560a18cf69f271cac4474f91850e0d2c16c866b05413e3e0428cf91f1b361c7c5c14b1acd3e2641a881a9f0f21c439088569f0b0e8c15682649f070a243568308903f208440f4f818cce1baa152c28705493dfe14382d90541057e3d0881c82b7056c15d815e9efb209c3c44f7b9ad604446d34df185e237c27bcc66b0dd53dde33e866505be1a3a7bac53d0b011e8641687a09ee71ab43824f718cbe1a3a7b7c1171acd3db631f82c2920719bc15148e591ca1cb44814f11822204246c2470385121c0a48dc2890cfe1ab4323429f850e0a7a151c2870545245e48b891b0e1e2392381c6ad1e2109ae350870284d309a415c826a9ed702d406c4f69817603627b3c42d088d1bbe24580fe853b0a1c14e46ed8dde18bc3764f6585121a9c1834f638cfa19845074a8385120c022b3c67d1505158634081ed0a7e15fa1d2c5610c62159a06ec43f1a05035606e82af01a90e861d282ab07413d8639c83770e093d7e17382149ebb010478b4f5b81060934203804101291f0640c87c09eb30b8410a8f5785720e727aac2e50d290f2e1d383ca9ea719f4543c2e90d29112e17082e70339111622286330895284e317863d0885284614680bd1e25085e173828d016a3c4a109c213055a085a507c2e90d2528365078a0d1422118c5094a8585d61a52541c2eb0d2529fe53f8a871516118c5414a7f94fe2a142328a8094ff11a42378a7e941f281c50784651411281e234846f140d3d46330868c89cb030c272838308b618f43824f1781063c5a3c9c8250f253d3e2a4803507653d3604587538eca1d4c3e083b29e971d9c7a4c80f0fe51e662a7803b07651d563aa87989e8f0ffc01580231e8b16ec1fd48018f8a1e4640087909e8712343234f418b76179a3cac8270f293cfe0268f3d84c2027a79dc09f1e333c643ca4f3989220fea78ac0371e2a022a79bc03b03f23cd602480649e6716e412f821a9e63197c3484f2f807607ec2a581b69e5b0ba4107481385c60e8a3e4c82d10251ea641287c88f3f0a9c3cf88350f513cae026809e9e53082c03d4f2787fe1092792c09f1e470f8c10d4f218ec23c7e412876c9e3b03441614f1b904a1dea78cc8270edd3c5e20080949e2b06dc3b2878f90321e3a789c68103d60b0a788c37d06113c3e1be86ad06093c360de81cd00593c2e171818d01ad3c260f885829e0f07ac2bf4f058b0e14dc2a84f038176116a780c5370ad93bfe0dc81c70059) (ReplayFast.packedGroup 6 0x104c8134def808e37ba851c4810282428c0745151803a07728a7cf190141453622a84389e8b0e9c7a2514b829213fc8a0914982f2451e3c58772a28b1d6478f9140a287016c16151418832052404e513f86f60c0a89ec3ab21c144ee02684150282042489cc09d1e42022289bc5bb1e73021479c513586f61eda899c237209544c60668feca25f00e42a4912d8ea6022217ac25d03423c92179c03d01250a9e17982f5054d44ae2b985aea253101c12680410131449e79787910f8a42e2892c76d00c9448e11d808aa2431b6c79850f38cca43ca88fd1111e55447633282a08ad7113c2b5511b8832052c05051198a4e13122b5c4130ad60ee288bc039222b08ec889c54b1e9944463b787630115443e20185e6a21b19bc152510b83ae076c2ae82a0a2131b6c2f45107877a096c2b48600a20b1f343f85103889e0eea843c5b90342421a880c76b0fb943fe3b58229200d43f683786470b7e0fea875c5bb0ab643aa87dc7af0ff542de20990b6a1f316ec80050f78eda018286cc41921b143d60d385710a8543ce16f8690a1e3009c0ed50ef85be0a82876c3bd1f563caa875c82721c143a611d81f921cf401c836d06d1ffd439601881fd217241e47ff50e38926191a3edc8090fb61542870c4030bc6437e37090698d9e41bc8348646a1bb0de43db50db84763cdc8369006a1b3052c04e50d79e3e433286ac6d50c8d434e20190d18db6178a3ddc7690ec21d5478f87baa19f1d8404747078d421c1a7cec5591f391f562a887eb0fa9433612e8f2a9e473c8c41250cb8e5e1baa864c78f0eca023a845c41b2115431e0ff806520f20ec2862c67111d9430e23f84a49e3b034c78e50c188ae031a84cc47f213142fe3b58088a17b42ec1d850b78a9642da85dc7a90f7942e62a583b2a16f0ecc2b587bd0f520ef285ac4d70f9f1ffc3e750b3806a1f047de50b184ba026a857c05700f142b63e083b0a1571d5410d50a98dee139a853c2c3018302f4060802ca14b3c7c04e50a38f021dcc04e50a1829e040c18187b70c7a18bc22384c6a13f068410d509d8c82159284dc573078d426627984a4a12f015c016509584ba424c3b7809ea12716dc3d75091a0f20eca847c7590f520eea79dc25d1e762062846c21b0f361f72845c0471e7942261fa85fe904f069c413508784c6086a1dfc60709da15a422683bea10b11fc3ee508380723ef2840c1a5005941fe24886d8a04f15ac1de4fed808e018a7e0c03101113c0601c83b0940f113c403482d808e0272415c243200d209e2aa856f0a852096023809e903316dc12e821c86fb1ab41be8302902f0984795481582963f04408c0070139203e2b983ca900f01341dd4805808e1d843fccf1f013d1eee04f800904351bce33c8fec8d0f11d450346778cf23c022b6c6790ad919d633a8686852319dc379428185020a4214ac28105291ede14490268f671eec3d942d78f6e0b5a3cdc7b70f351dde3db87768f5f209c3d7400d904e00323f5c811100d02a641680a88fd320b441547db905a20123c2c82d0f091f6640787ea8ea320643a847cd90321f32215c82508551d3e412874e8e9b20943a647d7904a1fe2315c8170c551f5640a862a88571fa421543e78fb20f9a3e9c7d707cd1ebe3ea83e68ef31f6c1f3474f8fa60f9a16bc7af05ad02a63bc80a8801b1d3c00647518ea200323a6c74d001941f6042815a9e5710547954fcd8cfa3f3248bc36d122d3e8e3408fa29fd710d47f5426b8cfe09aa7cdc2e91f353dd63408f749ec319fc7b046ef810a1bba272c67f09c92a1633e8a849ea319f47a84f558cfa3d52507c67d141d0406042810081fb021407e4103810a040a082c08502090f361d383cc878f0e9c1e3430985120c22183c289060d1c1e33f870681ff021407f4439875210e204bc083012d026604180988123020c04846938cfa1a4a347c67d0d1d1a3633e868c81630a3405842a1850e0a822c0c6810b013c263408f088b071a042c1457d8d0215f2783c6811e0d15fe340857e87930e9c1e445438756150a0d5c28b0355025604180948127020c0494f038d063c0a22cc68308b11186341846088b71a0c22d445f8d06117a7b1c5a51ec541ee21d84c08fff203c3ff50798f7e1d6a837c48920dd1f2e22783e707761f5441387ca848f00e4123854f1e9941d60299074a0ef15a42d7507580aa0b0a804c083080a4022811c083080a04b4811475f88ce018a040c7b70ebd01fe03f800f010141ce1fe8523084d41c635e84a68f9301247ff47ab8092326a153c2a70c561f243d541e184120b0a0ecc1e1002a0762837c4870c8d413e01c8f4c827304e4496420d841a0b0a72ac01707f537b66f68115209d37b6653810f1bd91e0e3aa87828f5b0a9c3dd87ac8efb209c3be4e0b9c16044c08c8dec9c1739540858e0a9efb0b841cd47ef9efa1fba6ffc61f1b7532566ff8ca3192a04346614dffa0de042408b8dfea0df38fc0888deaa0db1d6c3b1c8270ec541ae0e48212a0b7100482d506987520fea833c38b1b613c3e1448f0e8fe71fcc40787c2a0cb121426050638d561c12830c005076141761ba905d02c137be3b188270eb6326e06680629927324c08a810b0232326a649cdef0236044c6494def9952043c6f7445d8d0618cc22e505f937a26cc38989b8860b0a24182505d855e0e6a0acc37f02b1)) (q (ReplayFast.packedGroup 6 0x42fc94452878802483a85fd2751b92147c85f928580ae0f4403c83c901763fba85fcd8d181249d46e4840107c2024c083919a9417379493a8dc9250e13c428f851d1b1a37a435b90bf191e00f40208c0901aa367c066843f0a9e4a1450583cf074942fe01783e1022e129c85f87f6a50f10fc6f29289250d4a2e1e78422a51349d44108dc8a50f323c818c2371f6111ee93a8dc907fe374c222843f250e0f441e78c091bc200d41d887c30fb240c46048d8d01aa14240668a0908f614743428de8a50f49d47938dc8a50b363460480d5019a27fa941c49108a202bc21c528187fe49fe28e8420a4fb0444820527b8fe21f041d752799f6e022293bc6dd0bc946d62428519236949d62078d0aa4e710346ed527188020bca8a1c0592285477609391dca4df20543b04a9985e22a62936c0b709d149ae3428ad8a4d3043c40a5131806a44c23f2c78b0fca107a933cf1f24cb097404f5263874e0fea930c1092405497e05d900e9277250449c846512754976023840f239e018a8a8c00f22a13f7e02380311fbd496e4a0846f127944fe081913f01fd49662048513083d495e01381dca4ab140c20f5253a2a201da928c415100d493e207841e80d301a43b2524d829620b2925c245011d492637086d71bcd491e202812d012d491620281310131490e22d8686946306941f883f7007e01540164a2f864e0cb418d8ab6945b28bc5748a2d061a28c2574ca2f06220c5c54a4a7795d229e42c68a76a483011c8528064a47f102c91ec4fb083d48ee2b98a9384ca1802517ca2f15260c8c54c522f85120a1c9174a9da4762a8454b830d153948ee91d8a9906322a5291dc313064a2a4a91cc0b702c502e605c80b5005948de01a8062a46b00e40455233881e027a7f3c40f008e3f9c04f5231825e1b7c261522f825e0e5c36f835c95b7090c56d48159e363c7c20c88148eff1e3c3bf522d83f607e4602522b8aa641ba914c047009a2f5279ad0791e6944b601c912c9d0702fc0164cbd8af20f3256ec67105452b6e11f823b1d05281611c8cbe940732f42a78cec94031b5c33684c288d728042358a0308d22812235c46d08d62b82500cadb140211d456e5227881e0282051c04d082a028a912c1ff03f630d2911c3f507d6178a8bbc65122ed1d5e3ab8830a18f1ec44144ae98b2e163c5744fb180723ec257ac6810cfe17fa577c03315db011c0324aeb80b20f2a506c035218d1a1e506868715d611ac2338aee95d72bb42388af48d0f11cc343846d15d52b9e2cd8f7494eb29d42c9859715cd29d653c859114e948863b0808aa43f04fc274518fa31e1d9a408c81101d1487601e8078a4371d943b187c10fc20ec420f843b09e2130a264c04d0779130e26183eb099148662008092a42f141420f52098ec63c7c9048088a42b1004212521380724742908c49102a213a2254c7f30951483e1e884228ffb104422787fca41b10fc905c3b10fe61292850d0a101fd4826000809ca40f16dc10f520580920eea7eec505087e3f72901c0390111283e007801b0916049c08186ef013213141bd83430f6d17b62d48a0e8bcb17941f685ec9ec31a8426f8f60a403124408046a38d461a941fd436d86da0a428ffc00f003a077a8fec25f043947ee1e98057101d47e6202812d098147de34c8290a3eb1c3c1b3838ca3e718bc31984df08b60aec38251f186aa23b28f7c66b11d947b62dd85e8a3d71a8438251e987fe108280fc47f203d1f760a584830fba02728f3c48507f547960008088a3c716cc35a85e8a27b16ec89e83faa3c30fd42f351df8246477624584c0a3b70fd426051d98a3242a28ebcfd52371475622690a8a3a700c48e8c11701111eae3d591cfa36e107a8e6c2ef2397122c08150a5a14a1d628e4c3e71e92128a8e3c67d0b59471636d8527098a470e1fa85e2a3831d8c8e087e1083d470602487610eca1ea47e8806308d60eea8dfd0a50fbd46ee20791bb083d46f63bb87e6a3771f7c78f882ca373143420f51b781021f9a78ac1fd045e3c528dac6db097d06de0d081b6a3671f343f151b18a32131281dc3a7207546be16e80d6a35b3c7c8c951ab892205828d4c0351f793cee11584151e75469e3df83b0a34b16ec30147dd8eee1f727ddc035082a20b47dd83b2a30f19bc8c351a3876646863e287c70f2202040db800900c90c163538304a33f113c26b519d80764662893c03b224d200640081b6a33700d48ccc43f20921fcc1d85197810201928cac03b0a9e0ed28c9c04d082a02728c8c7cd0fa5463e7a49048a31b1dbc8089048a31713fc0a48419009a113c26b880323131ddc8a0518783a20a7a8a5c0cd2295461637b85fea307135c22683c8a3030984050517f84ba45f62db821aa26b040c89a80fea2f7082c0ee4f3d88363cf28bcc405024e024a8bbc2cd0ce945d626284c10cd21a8c3235173891605841bd8102a2e31fa4360516fa18645043bb87f6a2db118c1dd516b882a45a60a0882ca297011c8a55049887e41228b3c1ed0a7e06aa106c2050419459620b874e8ffb0424241814309ae1fec3fe877d0f9a03a400383baa2c71d4c0475161822e41028afc46702f1457621a900ea18713e48615159a2b21eaa847c7ab00921044227908ea2b7121425f51598eb61d8c7e0445388a610e28abc451087145560e1802ca2a7050c24180e8a04f) (ReplayFast.packedGroup 6 0x4dce01c9290a6e3102c7ee536f87ea17aa9b6c66b05414dae00b802b03ad4da614b81d8a6cf18bc31d8562a6cb0f341ee53638d06030c161536186b603c41b1535f8dba47aa8e3c681238d4d7620186e7025e3f8a9adc6670ac54d6608d9040a6af14ac0cd5355822e44b2949c3b310033f6c98e47b980762002387c70f0f711f7620c87dca147043485142f5844a0bd27dbc2631f6d1e0e113878281d30444074438d8e420e328c4c41125252ba620a9188941f10145074a2f945e2ba29a9c4092371471620191c49e77013479d50b7807642da166c0351935057e166815ea6a3100480e52ab89024aaa46bcf5111ad281e20a8a06a65300ec85c50c1806642e2142c059218102a614280a8903308ac40c52a1880e4ca22f9c5870be548c601f92a089931054264507f8a4e48c2379c15120fd162e2c586f2a58b101496252dd86924b729a7c73b1f992b7616e8adca3e319ac8f848278b82209a7f5c6831fd53e6e3308f9a93cf27944de872113cd4b6620192d8a69b122c931534b9fb60eca9a4c3cf1e4d4d1e1ea8f26a68b147c990534387a23c9a9a0c48b0246131299fc513249d4cf6105807ea67711fc26b5339822e463e8c792128ea31d443b853378f7a420a472c8e50bfd4cd61e890348983121428d84c0a66700e4998c40f1fb941ee780907b240548de02492369bc310246f0532f891604a4263532d82420be40a780fca6570544248812101fd4ca61278094a04f13fc227841109ad3cfe0268415204e3cfa993c2511e814c9695382c2a647103c90b5285807a4a123afc75f07754c861ff8426a13310fc84c531f895e0fea859d0b30ec94c7620584f5083d49562059254a637011c8a0531988fe129a78ac1a10a963c5298bc3fb204b0ea48125145808e451464d519783fe465c7a75315806a3f72989c24d0bd511b6493846d13a54c46331868c8f3b1e3c3ce530f88fe10443a7530d8092440a985c41921c94c263de87c71e3e020404f827300c9477620291dc900320041d9530783f20894023803305ea0192982c7bf1f79200e0a4841909f211fc4015303881e46e2980c41901394bfe21d8f0085eb1d6478f875b0f2a0bd2792c25d1e49465e8cb87c6a5db11fc8b250dd8686437225bc4b70889057e976815f22ed4bf62038098a1030e9c02d9080a207104488151f58abe100c2244e418176035a2fdc5fb07f51ee634c87b923e937ae0428df0992b37ac0a58e408d871a743614c93992632522f9c1e70be619da97dc64d0b2a4be61698674a5ef3e2413452f58186058a979cf310bc54bc636187a38f4620ba977c37904c90a4e32b8292871b0b3c32583130d3a0e343dcc7b90d814bb63288280853f19ac14f52eb8e7a0b947984d0f810a34641788d0e8f471e8c14952e986f20c228a7c3790c05235e011801121e63d4c0ee48d3810a0d0c7b247938f26234a463c14b11451e4e463832511ad03b63c98f1b043a08641f2800b01d93ede20d914f210d03a624080e91f6e0232973c8830b2e2272972c2db0cde072c15152e38a8a44b2970c5932259203e1e7880e85bf199416f52df86ea0e7a791c7611e3e1da43aa8f2285bf0b7c3494781882a1e027c9cf9311394b763388f7ea5b708bc7eb51ef810a020c099818f23de04ea96cc6e70bd147be1fb83ef05ba04bc15091ef0ce212fa3e9c7c10fa54b5e1d383a924bd4b56433886500594b4e3978f309fa70b9439b8fd28ebb0b8c0c6875ca5a3198c2b350279f56409a967ca851ea601fa401c80309ad1e0e24082f125561e0c8fe52cd950e2a1403b52cb869a0e828cfc47f233d4b2608b808ca58f00f495152c582624aea961c12701313cce0d08f32a24700dc89152c18dca191a95fc48d09cd493620c924ca577010495d52bd8082092404a52bb8492026219ac389066947f62dc91fc853b0b7414e52b980ae01ea95bd045094d4ad620280130131012e025814501394ace33288eca14b429403152b1803a15841e552af87a24ab602b83ca9007200c3bb809c9e2f00f478b43358d760cd2955c2f1022603b2954c405024e0bca953c0ab029a03fa952c2db05394a8e0958090a54308040d281d681d30444074529f8aba155c32351e187d6478294ec28306d21eb294dc2dd01b1201e20a8806a4bb144c066925ca5330f3c21084df21354a5e2dd840323ce418c1fd51078ab6101c1268f408f03013478f87a9220e027a1f3c5b7046a0bc41f387790f021d54076800b240d4a56203824f012d4626503804d23121f42949c049089e42d41dd5275890204340745071823213e423f9070a43f00d41d851838a22107a872c47f0fae3c7c27c9141029201148c148078f523c7c0268807013a113490f5019808e43926f0c049077911ee93a8dc908f60ff480c8de0a51f07e4032528d8486022a83dc10720f5378693a8dc908f637846de8411202e376a6f0cd8d251a302406a8035019a4a4c647928f1bc207fc033875b0f7e3d3c85c8de51eb6367a947c0cd24ea4a3c6e452939b1a4a3460480cd01aa49d46e4928f019a378401a81ff00ce1d6c3b192918452022a947c3cf12454a3693a8dc908f60ff4944c3d10849108e28b8422a2b300c408b915888f711ec6de84151a1542fe1d887f3094511ee23d8ddb0832342a505c55b0bc911ee6e9847b1bca11145058c8f206310fc8184a0b9416))) (q (q (ReplayFast.packedGroup 6 0x42c656536186c64d8409a53178d9e1b842ec93169d0308bc1198e809b5718cc6d5543580e650d27bdcf7b021e046c6b854b980721efca4f54b5890a100c28c94b4a96f041407f8121060550863739420a96b1b6c7d744e189c2116a960c6df28411b4e36992c0a6f714349bd4f6d8c6e3db2a59c2e301ad52c6082813aa95f14749904b8396ea045c5c1421f926a1c644a240eb8cda110c320856281cf039c075800b07ca087a8eac4f123a942de02690b6a95b10fc6e8507b87fa407c28b87610f7a41eaa24c1d921e25122a55c6211b6152a620a90a49fb73f6c99454a79f62529621f8dcea9471b6c8d854a180ae0f441e4549f876615142f2549d8812107aa4dc0af088d526608b8da6a92f10fc6e054958db6149c9c45493880617949cd92e3098952461178cfaa91f08cc6d2548d819a362a75dcee1140e3aeaa1fd26307b9407e28b943e811f00e408d808f0d76407aa45c1431a2152261ec85b0a90f145c99051c188124702491c9c508e6248aa42c3f5098d41de2a29076a87b00e4a1e47bb8b721eea82fcfb100723f84207905ea90737bc044548188324292971c10725c5419628b9064a8ff1234277547d87a60f227edcfdb249d51ee3e38081193551e637384030bd518e631c8442a8ef3c7c4125475822a36baa39d0f30d2219840ee547186ee180a10ecf19043951be1bd8160a8db118c928532f87fa10921a1c12902060d0c99747bb80721eeaa35c30906b551a6143828b03ad4ae61e892b8a6070ecc3e087e3267d3f569818fd52425519e1fe9462a8cb040c0578646a8b30ff4a2c5463879e1092a30cfd122615036143940ca8bf1f1c04082cca8bb0bc4903800b01cd417e2388fd88e37144c7ec47158de2417c38a871b13b5516e24b83faa8b30f7421250cfa19e46a2880c5b52201515e2b9909b15d617fc472845b0c7a1c12a2ac4190e9d514e26f85fea8a319bc4764b0f80360f22586cb0f161a0b0aa27d14308ae0f323d3c7a71b9d51362a785491b35429602390a4a89719fc3025449867e040aa23c28705120d62a22c11b1ba9510e1f58424a2570f3c8955441887e36d2a1fc485100d50f6045840f009a1d847ec8fb10f5245b2a1dc51f08513fb62388fec9e9b15147a6543987821a1aa1bc67d0cfe1d22a1acff91e3950ce0cf80b7033550c61928976a85f0f54a1547bb8836098c3dd808aa85b438c082542b8a5210a29ffc08b0ed21d843aa8f1f27fd50a63b887cd140d4ffe9ff809ea7030f4c95c4d57887e355a8d3c43b234d433e9c087bc81db0bc408780ed219d509e3b187bf20f5509612d813f0135508e1f484269f5f00e425f84c50876041c7d75421891604a4262475f80921d7aa0fc3fd0a4610828adc3fd0a2e456a034c1f900d2448aa0ec7532245506e27f93baa2bf118c8af531989f24c62a0cc2f101d9505e20584fb282b08a47ec5413881613ec7ec54118a2610247ec539d82464e7293cc371067a1eda8a9c10924f2454aa07c1330985454e0849152906720cc148540d85b20b0aa05c1ff1bbd50262a587b8a80f09544be54058a8a413a794c03f1e51500e2b483b8a54701049515401a7a63a329ffc00922f94ff628d8485205d47f617891fca7f746846ca4f35806a3d3c0ff8f34a7f317f42d6440d881a3f729fbc03b1f794a8e12492a2a7eb1a0c33f84eca7e7097c2dc81a121194e3e2a58225271d01fe1068f1d00fd4fc6399826aa7df4314150866b09854fb601f80d321914ede1b9839ca7031ea498652ed8b6a4bb272fc3891cbd1dee08593810ef64eda9d3c77d22a538be01a8e2f274e1e628d0c0350f32153c11e81f923414fae82483e11fb91abe35783068f57144c01a84090f554fa62bd83cca7cf042c9c0c2f127014f963f087bf243e1f8c7e887df0f5210249028467246d4f8e3df91a8a7c300d49efc4091fb94f768d48dd0a7b707dc2b651b1890a46c29ecc5cb09454f5e9628bfaa7ab1bf435947db804e077a2b6c5370fb615b29e9c79900764e9a1f3c48307cd4f463c887c4a74f4e9c3e253a1834a0772830d08d0f7a418287dc48321f64e8293ac0031e3649d29e7c0d700ed4f362228686a797153c3dc53c986ea0d341cd53c7815600b29e2c287051607729e1c6171bc94f0601d8fdca77f081c10082c2a77b1e643e087e324b14eee22793a0a77302dc16153b782864ea29dac7990f8a1d549d9c5b70462427a9d8c79918fd4ebe240811307cd4eb63128ddea757009c0eb53a9821605ea9d3c54f0f2308f42db87550f2206dc139909ea74b120408684a4a587101496141e1840607829d1c0ab02094e860a1848309ad4e7e093939d891604029a6d17507f541c61ba839a8fdf046427c90710fde05ea7b7c40526993c467888f6f1ae145560ea9154a1e3004c8784f4b850e0a2c0ef408f9e96023a1edc3a707b621729cdc3eb07ea17a29cccd85023635fa7d7cfaf011d4e5e206840b1dc94e5621f8b56a72713d42858e6ea723152c9c7c1a10f714e3634083cca7170f5c03d50fd880643f2861c11721854e2620185e307ea12fa9c3c5bb20514e169a592549c6b08bc71a516588fe16e48b25383890211fc70653818906050c075537f851a0a24081537d881a11ea9bdc5030a2a3b9a9bcc43f1f61432610380769e5f00e411d90c91e5d4dde1ff85e6a1c7125487153758ea6) (ReplayFast.packedGroup 6 0xa1c020824d03ad01c61258070963346f440b499982564a524c3d1bd24c91eee11487ba918b2d7c462802f166a103c4c3822901161d8c3f08fdd2306504c5ab8b69296a2d624c3c987162d26562dd840323cd231659a8b5f130e0ad4159899904ca2c644ca8b1d044a068446291271655231611288c4932b261c1148b29056a0acc13288c584ba26541e988c5212d2c664c3828b050e092c0ef8545162e00e49ba499996be266458c8b298c4a2d6a58cc28b050e156c8bd4995932a2d424ccc2b5056609945af898704a22c7c8154995a87a2c5a4c3c06f007a101ca738f5b2542024c04a811f04462d4459a89870ede43324c3c795169a2d3c5a4825d03420bc410c47c9823e0bca32dc853109e0c3442b42679346266c18689ac80e30a2414386e7025e0d82037c071171e0974038806f04ce08ac1148b2c84cf01bc14382b5056609944c3807112ea095c12a830b035a189c30f86170c4a2dfc5e18bc11776057c4ca851313261d0439a898b0c0a09f42cf896080e32cec133865b16960acc15486270c2e189403883a3178a2ef42dd9001173a10243e48bb323ae26623e4c289050e2d12038c2670cb601c43e485bb093218943138b1920022ca23e4c65b00e2537430b8b3b167a2d2c5b98109011a1d8c3f087c880e3185c59d8b4b13321d9c7a480711762045c01c93ea80e3189413385bb00e2102c20486030dee2ed48008b9680e326643b187e1169646e459f406b80e201ac0164b3f8b7626643b187e104ce2d2c20f850320522eaa4cccb3b0cb62cf40469123020e2e0c12591aa84cf266431382b50cb60acc13385bb00de0aa41448287167e0e8c5988bb3168b100c37385e325c60d7259fc65b056a0acc13385bb0c4e18944cc8b19167a2d2c0378b0b16522e54a088b269653196c36e85bb167a2d2c03782a908064b642f1824b0a8a2cfc2048b43163a00ec9c28b290dee402c28c91b127921d1a5a1c039225a022c083921a967f01bc5908b810072507258cc6430c6a2ef45d686dd08064b642f1824b0ac5266659e8b4b00de2c644cc87e10ec64b2458b4b198c4a2cf4037840916b60ad415982670b762c2c9bc8b2096170ad4159923a933346e45a547c9a4aa52d45db465b85660aa41cd8b4b00de0ad45a28251169e0e1c42b865b0f920994a77898b0bb2185c1398967038e425c10a900104ba2d1a3e4cb4b070e0ad4159826529e22cfa32dcb4b169e0e1c0378b4504a20acc154839b056a0a2c143865b007e0994a77898b0bba0774105862504ba2d0a32dcb4b169e0e1c0378b4504a206b415982a907360a24143885929de26644d085dd0bb217844da865b062e0bc431386b508122d2c03787c916322cc479c86db16522c9c98c904523711f2659e808d0ec21d943b187a91fa21f8431286171696171c92a8b0b0f924f6c6f04b0b95fe3ce45854b75808e49925a2cb4f16962cf415982a907360e1c4bd4b1f8452089c58f4b3d84522cee0378b1692c70f84905406f80de258c5ba8f5b0c3e2dfa4b1c06f12c63d6c5a6496392c6539c59d861f17352cee4c48b8e80df258c01d94e700de2ddc59d8b1188120134866876f0ee23c7c3df87cd0fbe0ec44fed16d083d01be15a82b304ca258c4fe94e705522c441cd806f04ba262c1c38b8d29ca3caa037c2b3055227f44b18b110736101c01e808305160a1c1468b3d070e2d1442c94ef135a00b42ee806f29d226d25a2c03d01292c464b18b03807a4a82580c38710b127f64b194e70c3e2dfc5cd8b4513135394866496392c627f412789890c3e2c424c4c98912c627f41278b010c3e2e1a580c98912c627f4127822305520ad410781a103f20ad415993cb04ca53ac5a249fd95fa0aa415a8989041e2d340fc822512bd258e5a7898916020aa415a820f05120a1c4fe838716ea07e44b1830d12c927f64c48b0105660aa41cd82b5041e27f44b34b0185660aa41cd82b5041e190c31a828716022c0c5828239070e25eca7494ef136a17742b251ab85660aa4144828706b20d8436e83a293fb07e45a64989856a0acc1328f5b13fa0acc154839b131209745c7c61f168926261448287130e26244c5830d0c3e2e3a5b0c859148309d442649fd80820a1c145824903ae077c15a82a9042a156c30f8b6082df04948d5416b9e324eca0b3c16b02de059c520416b93fa05ac4f554f184ba262aa77c289050e53b64cc89a1063226ea583cb0703f22e02a75c25d12c153a64b381b31331539e04194e6a4131f8490487de96c30ad415982a9056e2d82a73c03d212d539678f94e38fbe4cfa8d5c2b3056e0a2414680fd23564dfa8d6d1ad0ec153862018f44a12f0a2c14683a7212d535609394d4a9bf1f7c9274a4394860c6451e54dd82525352a6dc6570d85536628989b2a9af24cc498830d12694bf612792fca9ab122c9bf4b138c2e2c4aa69cf1b255543f62ac90fca9870464a6154d18e961d1c34586fb0585533e2968746a99b1d9c7a48509095548ae2ac922a845b08b484f54cb9fa20b329f7c2dd27dd45f63aa917ca9931ad425553898db64e22a10c4032841531e2a29388a383470404554c58db617928c8c47f23224c32a61c6bd095553060009102a49700dc925545d846a51725b0cb6116be0b0a58dcb1b16320b0a9adc3ab07d20fcc2f4935b0bcd52fe1168cc0a97b10fc64354bb998a)) (q (ReplayFast.packedGroup 6 0x37ce6f994bb193d37ce98c8e01022a37ca98cc10f0212390a980c67d0cfe1d0a971c55b0b61292652387230e1a2922523ca4d0e52291a964d2c91c8638040868eaca5934b246f981131cc54b2608c810b1c3115fe840857ea51f19fc1bb940c8c5b18b4150523d8a8a164491e527b9ef631ec0898c86a4eb0a8431980b0a4c35114648523d916a164c485522f8942127c47a521b8942127c4e6520d85ba0dc4150862f060547de24e893d093624e224ec94313a212744ee51718782403a41bc69d06d647dc41b822b22e1441684c9105220548160209218978700c45e151e5829213e423f8a3ca3a300e48e851db8076258a8ebc03b2661474e28691d1822e258a847c035211d46ee0a49480a22300e48889140a0f7121483d51b591ca47aa3a9c0350ea6401a5d6c04d082a2eb28d5c68d1ea2197c2f15197881e1ef43e08f1f0f521f8c8c99251099e107a14fc1c5053d464629e856292c710fc4b18fdc9f6b10fc283c507241514fe20184850db614fc262843b1f6946061f691da8ca319448bb9171103901860198060a0ef460483b8c32a30307ec0fc8c4ea177281c85d87988147028c8bdcf1904311fee01d920c8f9f13fc241814308224eec3e787fb000e4e9a8bac3a707b91906320863b092d37d66d682f11be912ae21f927b095515062089190835700ac0d586410c761504a2d4d198292050470f4c95992a3462784c5ef1e1145be7f5802d078a031422f4e279b620bc471348218a3a20828b6c2b90556083a71dd1071c75457601a91969f573eac866513d83fa4e4289dd193237a52727dac1071f69449e0a98155277d446630185ff03e21602401c44d008a200a5e0c419022e2f0287ec8e5252d43b627d91ba902b042440a876124c1431e3b887cd26194306018908e956f201c550c3f50f012a5e3348f66952b10c421781028d8f2bb43ad87bf21810cae19586c706660cb455d46c786562a841988a9486570c9c1958323152d1b168638fc6853f0b6c14f46298d8a18a4363470787021c1a18ec32f063a2ada55cc30f06520c8455c50e5809a42d692a91bd228142960fc907783fe366a59fc403167d416618c94daa08b060c9e44f6f810a3dba815c50d27250e361b2838c9777146c5dd4f33844a3cca0d3c557034d108e1fe84228fab101c3ea4fe182aa4ff205fc0bf22b92de60378b78974b01945d24fb3880644f2153c283054d3c961fa91748d531aa41fd4e97823e48626f7c40117212f160a08509087e1204824920b24ea1fb25e1cdef23a52f0687288030ec247925dec7df24792eee24291f8976f1ea4a364bb5807244ea5d9c4cf1b512ec602686f7175b180c2ff825b0ad243b25a2c40f16892eae00080051e492e761118b429737015c7944b9980664a3a595c55321f9069e0d3857916552bbe0fc8aee972f3cdc3ad87591fa21efc3d487e307624814231841e972b09342f34b9187aa10925c7c8e504c92e362b98f45171717fc47290629713422c9f1876e970f088c7d84b85887e045ca6692129707106c8c04b81a0b21dca055c031046e3f8202cc05901560f2406186ee8b97065c2e5819a96ff0aec1324aa9847e36c2552caa3155211945524b779f5649425b9c43f16cb08a47d84b5fa01e19042c04b5b855609925acc14b14792b5e22294bd074a280c56b4b578026006c03d4015803a005403d4b518476090c74b4b4f86e60dfc0ce49e793ce1c4438c870d15a12d363208f028c8b0adc322845a9407280c2a4854b197d2d2e7f2844a9693101c3e44b47a9961dc23fbd0c3022e45bc3fb80010ed647423e7d1030f9e409a5a2c4fb083e46cc5034b3f8db6446259ec24304ba4ffa110cf1904412cee127924496630c640af4b2fa35200d4023947a8fab093c34dc6dd23d9172e17180d88a7314e42e5869b0fa92cb609292ba8a7f100c8da41ed83da14fc2c04af98282464a569c22527e528f620c844f216a4942517c2e50cc21d043484a2d945a28bc51e8a37061e28e251ec321062a28f2567cacf15a62b2c38c8af895a71c5c3968ad2959f1cac3948711159d1c5638a89de965716f42a14b29890a42a47d9900a964336246e7811719152c4e26e83fa961b00fc0ed82db277e41d49e34b0b88061b6c8f64b07808e0504851800321492bee21a80bf016129c6023930094db0f74a214a6792ce09d44b048c586ee0dc435947b9881e2092321c03b26e10a2e3d484c880cb2d7c46280650c4e185c31286430f720a2c2ad80351eb62cbc59885bb21a62c9c7ee840916162c82145c2b5055208541458b2a8f730ad415982a9056e2c4c586910715f5190e3138b5f00de190c1148fb108764e54a4a8b688c8700e42a2937480cb2bf432182a9056a083c20e861700ca0f7c5948b6480cb189430b86270c8a0adc538806517162e242dd909b0ae6461422d40658c2e00d40fc8a670a8a0ecc3e3808100ca002411287b894cf0a24534828714ce01bc31a82a90c8a16c42d786910ae629b45c8922f08862ec421f8a6e94db0c3418c8a6d0e7a29ea538cb8503f225a2321c2a9056a083c20e86430c6a191415b83d9201e2c1c2b1869314ea2e145cc81f908124f945388a7908d2107a583c2a9056a083c5838b2d1e6e2d32596c0350eb61d643df87a9076641dc6f04b0785520ad41078b0712d12ca62dd8b0a963b07ec9c7428b8516) (ReplayFast.packedGroup 6 0xfcc1f4824f279217a29edc6c90daa40929e5c5990bfd4f2636886e32049468e01a91a2a78b45b47be4f3d83f200cc79e46e98d461ba29ddc2b9055608529dcc40501313d3601c86e725b2178c1118f4ca7670dd40b0430986120d729d3c5bb07fe46aa8f1d0110f5e478c253539588fe51528dfc40f2662485c00091be9543124407f48078f7a2a84403539380ae0f4c03e5309808e103c01a9308a72310cc2718496a6e30b840f4820e900f1ef43e0880726df1f8c278949ca67711441e6531f891a0fea97dc3ff0ab246bc2f452e588664a7a959c27b126914fe28c853ea44300e4910529b810600f48b7529587fe3d02947c035251d4576023915ca51f4244576457b80b615ec1e5525b8c2e15b46f052218f024882906c54521a53cf60238aed0eda3cf2903c5051fad1b1e05c80d683fb07f436351f780720444240920aa35f1b44323511d8b7614b48148534a1df24ac13e8934a14f010404944bb89764c7a397c72f23d5427e172868ea0eb0ddc8314fc786fe429a741c37f27711e9632b832505010d161aa8f78853b0d1c14e43018cca43ba078c0f1060103160628e82860b1fac3d24205868a0c1203fc13125290156102805500a601fa102c07900f6081478e4b278972110a58dc2b505660aa415b8b1b021a2c9a5b7c11702122dba7d6c59113893c8659294e717252ee61e8894e96e33c845384b5787aa50ea402c805200d2d4627c933a95bb100495e4a7f807e4f1252fc30d02bd293678c92329357171c4bfc06516a5240e3ca909e8d8b01049e244cf933e0c344d5416b84ba05ac866443184ba2d02072c0e5240d02464ed89dd0e16277a039d29b272201cc0488349066e0d2c16e91af030e0e3c1cb890325ca0754362843100da133a218c4c30cde111c1d48487086213141f791548d8b11144bf828705ba024419b8349235e061c1c780731206070c0ea8a5f27221b1452692e514fd293634192d720ea00b47f5920115f525fe04883472722297c4bf44cf850e01ec5ab805520ea03f494784ce8d8b008400c84450d8925fe13c897e8acb0eac1f98564948f00e47d683b4948b0ea41f484c508911c7e38f8a4714891c7e38f872314992b16359902494d70ae410849738e1625ca2b2c3e90bd215923d9c2290f6529861bb8704905f0ddc39b83a290533cac65242f79e220bdc64346398d563d0a039d29b01220d1c0398add0ce220a416e82870ba6035c1c786391e39174e01f882e85ef31f40868c7a83b708947484073a722297c048834712fe02441a4834b093a297c0398091069627044e382f70ba6076c4f042f790520bdc6e84a5f8cca024416e8a5e80e7024416e80730cca297e52f869083b711bc4e7407385ba036404891af071e061c0c98a61068e0d2419b834b00ea01cc53590f103b603f494784cf281929ae0488347235e4b1c0c9882905ee0d241a5897f093a294e5a88a5294c3024416e8a5f872e035a529cce1047a32e24bfc981130611bc4bf4a5187ee0fc401649a58476504a414d3911051254e1f783f7098d20a694d809106920d2c2618add068e00fc414882f8402076a414c09106920d2c19b8287251e46bc0c3838f1e3a0e5c9ce84cfa7ea19f434184cf16e22ee44178828893b12748fb485f9baa0444648482f905e217c070893d0e3f1c7c4a1485f93561c7c4d3482f92aa1c7c4ad4829928226a407089588f67089465c43f987de0fe42f547b189a64dbc27542f781220d2c1a385e481230b7404882f7053a080406c46c5a5aa21b4237885e85ef3e4417b46c3909a09cc423449f88de21ba17bc2dd223a127c17b920d13520b7404882b90736064c906846f134d0bde24f82dd01220ae41cd819324b60e7438481870d8a128432a831f0d3a1b0c4178829103e1ec4150866f05ee1ecc2378a5325f629823d9c2dd01220ae41cd818712b10bde1b482f68d8b0b7404882b90736064c4ee8953093f43144e882dd01220ae41cd8193218a273492d82dd01220ae41ce87090736061c90690c5093e1b1452f8ac506d2038418f869d1f8e1ecc41882a10c921b0a362d25b093e0b7404882b9073a1c241cd8187241a431432586c50b2e1c2424f864b25f220743f489a50d870c7c36146c594a229ac1b480e1063e1a7436286c2a4b74acc04882dd05720e6c0c68193218a496c49e527b891a13aa2fac4d308410db62fa836ca4b749ec49c4233845636b2048c091218a08cc1d08193031a24e4879925aa4f711bc4a0423385ba0a1c11982bd1ffa035a93ac2271b59251649e892909a2251290dc4070bc5024616e927b0121275627d8ff68123041c1198375251e483486282dd05423e449f78633093a02449008f03099e3732048c10727de4dc414e92751ef644a49028041012602441f481bf005a01144ea449d820e486c24e49d589a635c46e08dcd1a063744241840f212925766d281131add254e23789e289a70fac27544cf89a6133c4ae84cd12a518b66d88da90a023692267c4cf09a22752119c2dd0c5a5032076c23301d949d616e9274a7230b7493d5375a6ea22729c7c05b27d1291e38e8a46a6eb22442378898912b224444e84651129327e64f8cc50226337a93dc19301ad076e0d281da9ef73dec93d8c80a6e30214041927b1ef6330a98cc10f023638626f6c3ed2909274e6f68da489a7277c4e984d312a9)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c6df80491e6a34345b38b6b1af6375420a8af90282120458390a30ede3eec0ba80a720221ebc2a68539094d3b1e29b8ec69dfb36c4763c3871b1d3a966d093d31bcd242e4858db124e204c49494e3b8a6e363a485d2710a6e3c5c9658b011b1d22c6458859712151fae1868db0854b0fa400b8095069a024a037c61f0a6e0e9c0378e5320d23b1a037c61f0c2e0a940378ea51df901be30b87eb0c4a14dc03793e31b620e845808d639cea38ec73d42a5881214dc1528d6320d24f0473450698a6e01bc30b87eb27c63f361d08b011b61358e204861f0c2e14dc1f98e791dfa3bc46b191b90f021f7a152c6170fd6187c312853700de0fcc1f483ab075200947e68efd1df643841528f9d0d9e17a27e6c1ad0c2e1fac29b806f07e60fa41d580251d4a4384152935b23da15648344ea58c3e14dc1f98e791ac61e04a7142a5807606b430b87eb0a6e01bc1f983ab004a4f8c8708db1074215141d987c10fc60fa401283f1262e527427884bf0cda0a9442c8873064a21423f5c3f30fd52f1e87f8db0904719640fb87a924b514de00b853720124a4a29bc53719211fae57a8bc68a6f14dc9728551874e0f6442e4537a5ca372c1d38dbf243221741f983e90056005c204853701a601d4423855110de43cc2d18fcd28e6214443485e30366187c752455190ba4864204853700ea211c1d483a724be218c06885850fd6154411f827702be216403988508fd708ec2a8c4651f6114de42e8585002e007c03b883b0b4e16a42d0886910de21ac30f85370c9a0b5433a88230fd6154411d84751fb1486642e92e5074e0f5a545c47108e62a2a47cc12b243123d647a932b11f14b3600b801f25994cae1d483a708ea11a443c925f11e54b9680d9293888a21848fbc43f1ba944fe21f91f6893f127c96a50ffa6b235620dfc1bf039e00b27dfc2af1f7d290e02b947c947f290c1868325147d3956042848b29c1328e01480ff0682041258bc44508712c5637a86b28d4b103489f409d882201340a4809d228e05ea308c3ff2039175601a9292881b0a34057929e839b156c206803f07be184435285d50dba073402085db084e14a457fcac7027a43ba308c5d50e7e1842506c047141918462ed861095b3156c64545d58082156c2ea8c8b15b2175401f855b18092b660178545076643fc3e345d58bb61754308c4270c212a8e6ea85011b9917562ed85d509e2005c00883fb08fa1a9401786b52886188c6ea4a9994ee15f2308c40d007e156c1ef440d839a18442068aa30e762a62563d3991946045408c8c86954717542ad8611039a176c4b485972356271253bd46d1eea17fa308c6a50082156c6e78b73191510362ad85db0c2210342108dc4881b18443528041005e004c2ad85450b8e01945518a771b9e2b1c2068cee958f373c8968b2102221e9c9958d749547373c1d988011bad29dea7585d5162a17fa308c6a503aa156c2ea85db0bba111430891ab25d61b7431284211b4a525c5518abd06422b1a308c6a5088a07342ed8a770ad21a042108aff0c222b6258ac681002e00442ea85db07f61a8c246929e8c2300fc2e380650d4a00bc00885db0a8a0ecc3de87c10f521f8c21f8c010c22378491f8dd31b6a3734a778f45160b123c94f4aff888a2bfa56ccad914dd2bfea74949715b3165c56c4a99960a25a2352c1cd0d4a2bfc58b8a770d02155c3338545008200fc2ed8b1508422a6483780110baa395258bcaff162a1a9436d94eb0ab6378c4e089c90e26271258ac0170022175425d4b058b2e2712491c923137d2a662e392e48d4b151433385dd0bb617542ad8011008200fc54c800f0aae50fc352906f0d024d9257fc6db0ab617542ed91aa92eb257c139897495331b6c373828905520acca798b17163e0e745828b1515fe0e2454c54f3891650faa75c54529d600fc58b8afca9d71a8433f81d50082005c00885570baa176c2ee86670a8a4a7ca7583fb092653cc83a906f1ee61bac1ac8107007e01040178545225a0ecc3de8f1f1796319c644924d18f553ce36e86db0e6604ec7878a2d1ef644b464052e580ca2c949728b08a9e30ae42c088e4a9df004400783c908663d12a75c67f0c720fea58bcf5b162e4b9611487528d4b1a0c35292e4a9d329e4537846f14e507ce02b81f30b01537620c847f21294b7e7e292dea9330dd40c1839aa8b70e1413e8a66a7334e6463e4cc3846e371a651cca32932516c6614ca3a732328a9e3c08500a64f1a741c2e306e63a0c16180bb09dd536e3368f669e0b0dcc1d147a388e23ec2314c6290eae0a02182c281060a3c12270c0c309c10d4e3d1905881730b9c05c806b01b10a7e1a9829ea54b071495254cd85c20e72a65c18d204106d62c881b502bd06c62cb81b102bd52ee16c83470735525624284c4a90b450c1e6429385960a4aa40c4a11ae14a76059929ca8f70b641a3839ca0e33f14838546d8bfe07c4301545b823232020f6c1ed0b020eac0164f198b7617fa59ec6c90bc5086e121825d167a16dc002800104363c64932545584463c5ca22c22b0452089465f5443887e42faa0ec23b26f1504612585e4a81b00e494653fda7fa2cfa9ffc39720a94ff691591c4a7eb16d43a75267a4ce1d829a6d06f26994fce3418681078d4fbe11194b8a7d70abc1558160a7d317542ed83faa7cb0b6417081dca7c7) (ReplayFast.packedGroup 6 0xe9ca3681ed0bfd0b26423827d10b1079614e8017003e0e9c2a8807b07ae168c439859d108e2144434881f10d60b2432b81e4853b0a747d08564853b0a74439880b0abe207a14ec56510e602cc14e83f307d2162c2f1855f0be5162e2b281e916b6162c1f48017110215940f4858b041e084443b829d07d2005c00f8255012604ac40585a91fde0aec7cb48778b16094c1f48017012a20e641c884a853b15940f4858b05c208442c2937110e602cc38483f307d2005c00f88770bc617a476385a710de01e414e885110fa0c2c19c86510d3a215243ec373002e007c03c889704a121de0f482e104224dc41b983e9002e007c43b8093054a225c083839b00f20d0c2d4835290ef095443b48399b5a2b6c50248338cfa19fc3a2458b8b1620cc1058550906715940f482651c7609a22f9c1e90be5207e2e688688b170fa4212856503d2162c1f98b8f04d1202e2b281e910e602cc2f9cfb90e89162e1d583a710f90dae2c5836b0be31a7c2d2c83322ed15961f988930c0607ac4398875109a21ac059870d122e20e4405881f0be621a42af87450e8621bc325858d0cea45dc16a885110760a1c0e5866f032615942f894ba8abf16942af489390e602cc5b087390e6e224a0f5c3ab074e07aa43ec5a10b0121ee15782bf042911be47a846f08e611c4482446f90f611bc43e446187520e9c06184609137195c32588cc912f0fa400b8093054a532a445c02b002e007c014888a912700ac00b801f00521742445c85925aa05d441d4881812a21dea22884a8ba30d4c96a455f87e60fa41d588770cc207242f4855e8b9f173c46088c28b9f17442e7890c90f314a4a11487787562e1a417c597113d0b2e15b82ca8be30ddc2f8446f88de4caa2dfc5bf16791e7e11391fc8e170ea498f467b96de2c6a31cc67f0c7119962039312863b0ca418e46638822506a32ec039076515562aa90f48c930bac7b4458385ca20ba213c3fd20c90e7e1bb93f081671ad40594375850e2c321b4d43729a10c1620a8bb080db01b4a1a42cb855e513a14ac3ed1e490a4e0868bc48507146459441e38cda47d2059c0b3112601ba059c1e305ca19f4059829507560e9c14988c5073e0acc15c837706e23f3481290f311a223642c186490cc20c644788a8705050a4e0f182e501660a54185885d21fe2a1c2ce85a321e61a44324882f050722e448a890f11a2173416481e583660c120f1d06911ce078c464865700de236c87f8a870b4616142ce88af11c2238c0d981e50b9a18542b641e3a1e641a2059c70b0cba0fc41f482e506ea198c0c884c7084e038444d80b281c30a5443a40b3871e0c2c0c880290cc6064c1f8818b01fe0b9433e801f1ca6031c16181e31f062154879802907e203fc05988a51116232c070948081670a0c01483f101fe0a4c16584a110f222ac05988f2859735c4070884285270a0c4408877112e02ce1b482cb01660a4c33d879e884f0644014801707d2024c1f8818b01fe13c47bd834286eb197414a83f107520e9c21382bb05660ddc1ba83710be20e3c48488d9115a13ac332846111a2240418c8bb2913718d434844278cba109c485806f11360fcc1f485e9116e511244dc723117d109e32e82e5073a01bc1f883e9069a131452284270e46226c91786271b8122de8798b6a8e17239c42c465d90de1c7403743438686064441f4295852a21cc385806e8be30fcc1f882bd06e22b122c5c7110e1a246214ac06f11d6241c331858b21e617c4467865d1eaa28bc14a88ee8be31c340374295950e167414a458b8e1a23f214ac06f0e1a243446788b712260b240d985f10b1620243d08294920f1c3438b890691d7239c037870d11d5239e1c2806f11ce447c4778a8704fa22da331c3a90cc5447e392806ea1ff4b348ba50a38cd2110e1d48442a0d3239c0374b6b8056005c5b581de9ca70ea41d38e528cc7198c2234a4587e2198c5224fcd87e63eee1b99470918317344604f9b86e60992458d23d11613d5e1d5802b002e0e942af829b03ad3cd633484469e0b4e2c1ed4efd831a01da593c669164d09ae1c1826a9d8f0fcc1f485a50bc53a961568f569ca7137c22c4e3b87e60eac1d394f0994719fc35090248f4b0b1c3d2470b8e1621ba5c3c6610ac52dae7cd81d696cf0aa431a868e918b0fcc1f882e5118a0e7a5a3c4f11fad2c0638c887491cf2c04475871d11cd2c0639587251231224e437871d10e51956114803904ba447a29bc415043511d63be879528b901be0378537109609ec138827910b2213442382e11e090d4e1d483a710de11d4234883b24be218a1a1c02b002e007c01492d480df01bc6488b0107e20fa40148353170e10ec1a191f7170d0d4e6bd8223246a1d943e092ff1c7604245808893061620fc430835706a20d341a0887310a2216442a8655058e0d4a449c06f0a6e126409a91f711252c1e1f88ca2916b16342c788b4960336c4037853707422c045a3409d82320272580c53707422c1c6d88223160214dc91a87611e3e216413a8f2b1a4d2d1e5808cb2960f14dc1d38fcd1ca507ae0f585828a7321ac2f88874814f156c128406f80de372c29b8539014e14dc485824f1df9242e1f4801701291ebe0238b472199029e05385370a730fa400b809501264b2c42c40a79bce3a940d6890b07d23b1c6d892bb165a4b140838e3b1816)) (q (ReplayFast.packedGroup 6 0xa06157903e846700e463f41ed809a53720f5cda51fb23202070c10b1af102ce32b87a50eae1b02037ce0b1b4900ae09292fc80530b847be81c914d5009602682432221007e7d08602802f005c03780250166216400f872b10de197c65182a925a5007e00b806f004a2c0442c4017802e0a0405980250055005e00b80b30e6221d4014801f0ad20a0400b80b30e621c241b3829d062e1a7c42885390b1a1692014c01701661cec437401f802e02cc39d886f003e21ac0148281002e02cc3988709004a0b2414e81eb062e21d442885ef06ca17c2015c2c9053e0a72014c01701661cc414086810cd60eac1d482870c8e1a9c16886970e120e9c014881b106a21d41b682911e122132014c0b30d0219ac1d583a9050e191c3658281059e1c2433a864f1426218200fc01701661cc42c281ed10d5005e012885901c202cc0158017003e00a496a823300de1b6c07080b3054a12f443083ab075201bc36b86cb06862144191830d10aa0a2432386830cfa0c7c43143238166038436f8346854b0384059883f054a01bc36f86db0686214419183479b5a508c30f8da4868702cc07086cb0dae1b7c1d583a9050e191c158936c867b1a8432f90ca81c303840158029002e007c96a802510b20fa404a80930166508c396806f286e0cf442891f1053e01dc2a8433d804a2164396806f0166005c1f4809501260d5c18b830d06790b4e0a88f7a81c3009442c8025054a01bca1b942301c202cc14e835705a60cf66d2861f1b5a01949ed42d3853a0b4c18bc0b310aa437452042d381660a741868851053e09f442342d186ce0d9446c42a58466219a14ec27b109506ce1208d8a81c302cc0d980e10cd2197c23740e1853a00940d9888b033e0a9405983f11946219c41f887505a203848018b7c85a30eac1d486cd05a6191a14ec29d10cd0a96a118b78853b08cc0374281804a2162119c0250e5a21620d9c0b30056005c00f802925aa4b5c851886308c62182012c0b31f2206cc059828110c219a414e883f07d2005c04983f3075600ac012801f0052214422184b925aa0a9416882bd05660dc486f885504ae0c5c119884a85a306cc059828110c219a4037839d05520b94651886f0e2621d20d9c1b301660a04430866907d2005c14e80930056007c014834b072e0d3c42582d125aa110c373944516d60d4a0d9c0b305022184334829d107e0fa400b809307560ea40d9834f10960cf4152834307460af432386d314250d0e1a7834b05620b849e4936b28890a9605980170056007c01482a4867b0a7401483f101660cf408183e9002e024c15482b307461cfc36f94230cf62de20d9c3ab07520e8416983430c8e0aa40d9434385620af41cd42d387e200a435386cb0206324a168c3a9164d0a7605982810752218433484bd089107b61d583a703da15f2140c28101660eac01580170752007c014829d00de0b4433f86a106ee0d0c96a82d30e52191c32f886e868702cc1688f6110c60ddc14e86a10cfe0a041d583a905a6191c32f831f88ca21ba169c0b3055209e41ce834f10950b4614e806f016621d438892eb10dd0a76059802b002e007c014873f0e7a127a070c0e109a10a06059802b002e007c014884705020e7c43a829d054b1cfc39e85d0853b02cc037871110de3dc42d4885c8503211c1f983ab074e3e843008fa30b4221720d9c2b30735038626584cd08c2218a059c29d108e21cc059870901c20a7416482d907e60fc41f48017003e1b0c13c8373109652ec1a391870bc6207c43481b31b5a194c42a831f0d3a20fc1a192dd208a532c0c88861108601dc41d84bf09360b4462886bf175e07dc94e883083670fa400b8a8304ae047c04940e190e602cc38480e111360a7416481b30b0a0fc4014884710de214497c8279103a212c3f48281054a0e5c1a68339107e040c42a82f709324162140c29d108e038443782d310e6226c42881b30b0a02cc38492f9103a1e841eb8281035a09e442582c907b6215434e86510c1a187c1b58da510ea1ce4a1143db81661c241be887504a61a642e3865087af0a7416486c306e6214443983f306160c6442a837d25ed07960c988128367038414e81e5116200ac00b81dd0366366a0f2c0e1053a0fcc1f883e90756005c00f83a7059221cc059874103ca0f5c03b83db0b0215f415f82b928da1bdc44b90210e724ecc2b2855f098a2c1c17b85f287af0f5c14e82c9002e007c0f2807705c61d042af839b06e61b0a2afc34d0ac90f5e14e8017003e079403d83a707ae0fa400b8093053a1c2416480e107e60eac1d394230e7229dc54c887310de214443a855f0a72057c34c8cef048e19420f2c3e903c91d0600b801f074e21e478245f3905e22122e7c2230b1700e48b1456587e60fa42f48f568abf21cc4288331107d0f6e45a88b30b2e24420f2d175084a0f6a070c29d01c207943308017003e01ec03b85a30acd07961f480e103ca10942d1917483cb0f6c2d1885c83670a740d940e1853a00ac00b81dd07e60fa42f181e506160b241728fd301c21d042af8257012641142b281b3908e21440d988688acb0fcc1f485e30aca207c439456587e213ac00f802b002e00a474e887525aa134626888428abf0a74015801703ba0fcc1f485e3012a173c41c41e590e60794a11829d01661d0416441ed87e6005c012801f0052) (ReplayFast.packedGroup 6 0x6cc20e83d918b20dac3e583a113590eb61d68cfa8ef7140c3bd482f80764d2c92c43ad875a06ca2a8c5330f9653621d6cd0b0aa249621b5c3ad06d6208a3d5c7ab0365208e373824f167600bca4f481f8a2a140c75043ad880a1b9c0989494854b0eb430f82a49037089412e89030edd0a9640d82a5103b475c6ce42a590360a94699481b8c3e3742409d21f1e6e2edc3ac480ba7822fe23f4cb1924b11e7e35187a48eaf15a478c43ad88121d5c3cf880b0366143420e83ad0faa2c0c29a844507b210fc56a43ad880e06cc9a987df0f521f843df90110a1a16ec2048fdd087e000401d83af274a440c1d681191b521bfc6fb479f83661e7c92c47578fd21d5a405d3c118fd1fa620493c10c2e367a3abc1b324b21f843ca87571e66374a3e5c38720cd1e9657a8f4307f51e863c08c6a8f3f10243ef8f1f1a06013493243ad8a8a0eb4a64921a8f0704640868c0c8eaf185c74c41b3836636021dfc13f04b60efa0dfc6a3092d005e00b81be8e9f005c9e34741802e4fa239ec017269902e600b80b88dd3005c37444bb802e12ea060c01701811cb600b8fc6818b005c06246c7802e1b1a389c017253501ae00b806a8e0f005c8b746ff802e44da369c01716250dd600b83748d9b005c4ca46c3802e2caa036c01700d91b0600b91548bf7005c2fd46bf802e4a5a354c0171ff11a8e00b86a28d3f005c8f34697802e3ce2340c0171e190fee00b83fa8be7005c77f402d802e00b22d4c6ff0d65169637b852c8367187c0d9458fa05639a225fc6e70953102425482231f623f645a1843b09e2531a254d4b90fc25274278949288df092c50543e9815a4a7a0d9c1b307d2362c23784bf0951163612d80ec897f16ec1148627209e50f42a290d31a4d12a69b987610f5208a47d8803908123f5c3138b73081239a44ea86f708c6500c78c446f895200e4204846e8953185c5b98e6687d306cc63e43a7887e0eba145d32928121ef42c7828a8273324c09c42a588124f02072c03b01c908b625483ae8367360415283a7036633e420282f30262171c34092a91ace0bc479d41b3854a10141d382f302624aa46b3803d012a08b467c83e91b5a06cc12943e9802e101404a8223010626546bf8d87073f0974077422d854a10141d382f3026208b2152c2a50d3e0fa4152c2a50c4a39342d486171ca10a962c6839f074e00f49508cf9097e0a946b3458d873e0e9c01e92a1097e17ca1cfc6a9073d15fe01d8b108887120c5ac43f1a8524332077c2f10906052c88d876f0efa1e542d280ee836706b40d9848b0c3e189c73c90cd0ee23c7c3e687df140e4944a4e91d51cd906ce0d985ef0c3e189434b8df504ba43343b787710f2a1f3410c84c9000a068c1d8844307650dae3e0936e845b0fc435f857f007a43343b78795045a163412692c31ace1e7c6c6422da19a1dbc3df8795044e0974026836b045a16cc01d83b30c4e15148698e7a8d7f185c69243e987d21aa633a8cf88d3f187c7274697900e465c73646818c3e36b225fccf91b02005c2039137097e103c33d931d1fee107a33dd0d70fbd19d68668f1f0fbe4c8a329c505208e4c8a328c5bb0609193e35d850b256e493a2d4cd1b081e392488393c11c590a9612e90cd0ede1df43ca8625054a390c11382f10b510a966b390cd0c4a1dbc3df82a50c4e4fdc88385bb0bde193a152c14b0549193e71983051ac517ce6b38d1f1c7e097411382f1219a1dbc3ca86250432398c0d091071c6117c63c18481001642322e8c25d219a1dbc3be87950b534aac2d2c00b0431163630b8e388aff185c72245658d620c1a1d3c3a717ed157e21f8505241515463f085398f2a3cca268c437253d13368da8f18897f2d1473044bd8d02512a24fc5bb0f01126e1ec885a88c31e043de444986ee1ccc8f543f3890a47621d3c61f074e362a1edc22b1b150e9e1f98d811e6e1d6c3df90db00660e9c22483b307b6151431385bb21a632ca224c3f31b020e9c0418f370eb21ea46f085691fa21f8c3ad87bf0066102430b841f0c4e005c27883b30762151421d93891cf616ec87e8f1887e736041d384490c4a11841f98cad0b7608a43a986270a8a434c73a44618b8e118401a84030812156c313846f0b763d048698223196650f4693446f8c4e185c6588e7b02d208a45a344618c4a0124650937304521d848738fb110461d4a224c3a70c4a185c3138d630db611241268b0b14160ea2224c0351c7216ec90d854507664c2468b44438cb215b21d3cd81074e4f841f443f18c3e185c73b43e98c3e39921d3cd81074e0fc41f443f38c2e0ea21f8c035081231f4114920687d332a4018822923810f6e86d861719610eae0fb925a874f0e9c6c083ab006610245cb43ab806a0eac9ef83d78c4a398a1d5c409220e4c5471843a98c4a39ca1d3c0351b024f7c1cfc6171ccd0db68db931c86d7098c526908686cf18cc24b43658d9243521a9c5fd0e0d05c6349874a82db1a4c3a141698db6100ca4982231f5e2d0c1fa920c82cf059c0b8816d02d227b21a3c085092a40ea1a1c433086a3d142bf40e58b6e06843cc87c50f7a1d543a780e50e990cc675784f31d610cb66618c8486470cc41968984863f005c83186a90e090c5e23f87ca85a30e5c3a542c98292489a152c4f522750a7e204949d23660ef214ec1e90c010a46590912d1915))) (q (q (ReplayFast.packedGroup 6 0x464a2e8c5d11ad11d5e2a2865c8b8734e49ae8d5a877f1d5c1df86170c3e1d5c3f486270076012c20488090b861f9c2dd8b45100e0c143d948079fba33723f3c04b08121f9a2e1c8090076012c20187510b76201c1d985450b85201e0259197100e3222404c04b18cd1fa60258c8c8fcf3f7467145c39e82170c2f147b39fba33923d5cfdd18e51d5e3ab87b3081200e43d547578c2e1ecc3ab861f287a189c69992350ec21ea47d884090072355c2318fdd1d351d5e01c861f047650f489186270fc61d843d4943d1f62102401c8d5708c63f746ac44639f6210247ec843f2826118c6a883b90dee1d5a3f1c4091fba35523d9c7b30fc612a437386db0c4e2aa4a1e8d348fc7187c32a8d328f67185c30f823b287a413c3138d09009650f42a2840308123f64278816909521b9c9938d648f573f7402587b28ea3012c64746758a721dba2ecc0370a0a4b6a2e1c6e704a10efe0258c7e8757013478f87a9013e0efc8c9429f8fc21f8c3b18fd1200e09e47ff411d8916428204ac12709161014a1084c50bb23fc489a404b80960a7c04a811d024e44a41d5404b853e025408e81270916170c3128095010e0edc0258b3f0cc7189c68645c3853e0eae30f8d08853f189404a811d024e0a7c2459129076e021c0258b3f2046189c6d0930718150a7e30f93c3012a0a7c30f85c3219a1dc43e6862724a20eac6f345c3876e025481181b321ca376216bd49b22690a7e04a8405023a049c853861f081236746038f370b86473a04ac61f012a0b5c14f460b8a62270204ac61f053e10241db80950c1606cc28691b90fc21f7c78f90cd1a1209348948407020e198c37f8d0508fe478a305c0950c16187c5a486751a11182e305829f012a047c894861f27c2301a33bc0af02090a9612e81a105e245ea14fc2a5053e340a152c409278233ec14fc087076e0a9414f45d19b3e367437f8d98854b187c2e88677278604745a48617054a314a33bc6770ba3174402f82a48cef047433b840707da189c3c087df1ba2379c98e86f31bb119de08e87c90ced194e09f945c875711341f9411d8c3e04743298f5b1aed04761d5811c8ca7194c1d5811d0c4a342468391070cc5047604383b70c4a0472329c3b7075606cc57c8f1f0fbe1dbc3ca877d012a020c043862500964b142bf8dad24aa185c6d486cd1b5d15fe11380e68757187c3128095025a408c1d581ad225215fc60343ab80ca0254096902308120eac59c87511a12341c9fe8fd11a1a1f8c8c143ab812a408c3d586530fce0eac5fc47e7a60e185c60447ab980e4c1c6ce4653812a408c04186cd219a1dc47e887cd140e194a3d0c0ad277d1e1609592fc8ea333ec79b8be48ca7300c79b8d98828b09cc5764095810e0edc14f861f028a0b5c04a457f875634220a2c0951eb635dc9518dad295a051204ac57f012a174602484090f0a365a2bfd3e10129051624081130ca6342204ac677012a35c40a2875119ed05166b881451ae5025604a857f1a0502562048095278233ea04ac81d007a101c4cc8095044617448eb8d908f1b18946e746778cee30023a8cd770c2e101c4cc82f3020e35a46bc8d6b051e19441f2864f1af515fe2bf8d968ba30bc42e84659a19a06843a841af85e206bc3b740e782820bc408580e68757189401a9309219a487c1d987710cb23f443e683ab15d91e1679b875b0eb23f443df87a90fc627f490f46798db64c049fe46778812202a152c2a527c22fe401d90cd260a1dba331c6171a15182e04383b7053f189414f43a78a920e9a2e1d309102515be58e8be6893f2c746194145a63a1f7c3d4840902890eb65038ee286d713243cf86eb0ade461214fc3ad00960a7c1b58c672646319c3ef849f0c3e3232232c53507421f2c4d943ad80960a7c643836b8c3e06cc1d6846506d63ba4203804d216a3b8437f86511c323bb40a085152275132624785c307f50eb668391071a110dae8838dd0853f0a7c0d9836b075a119633d9352875b182c6e9436b8c16342a152d3e117c90a7e02582a5081206cc1b591b90fbe3c7c14f8c6686d7338c3f48c7285af3d6c6e842a5854a06cc7ad8de526a61f7c78f88171a110a960d98f5b1dde1fa46aa4145a9823f72054c24b24ed012e0d9811d028a49643f087bf276249643ef85ef054a319c92c87e10f7e00ec1d8843d105e1f7c3d48f1f0812013457c8f2b009613240f38677101202a40d0800c854b32fc2dd87a0828b051408e81b3267e1f7c78f829f902e323a0a2cc67023b0a940a2811c851f206c8664145836626240a241af8efa1e54073417f828235da0a2c14503664ef467d4145836633ec0a2803b080a10740bf81270916341492a87e10f7e0ec421d91dd098e14cc36d8d0882ff00ec20e815b1a0a140c92a93850fc21f7c2a287bf0fae05fc2dd882321a614cc3e583a11f2a296a0bfc6631a29051e2dd90d0828b020c3668d08823b04740d9860b277a367a08ec1b3075a04743f48de4823b0eb43d5861703660a946cf811d0a261b6c01d949d0fc220bc3df85450762434c21d8ded024e20c208ec03b16c606cc02690b509320dac01e8b3b0f96144c89d949d053e05040a381450fc21f7c3f38679105e1efc78f87a90f1a0ec47959251087a079c23384650cee05fc404880d0f0a02a43d6811d0e9a0a3c0d782d6906344ec0a08d7886d7) (ReplayFast.packedGroup 6 0x227e3f3811b10c6103c72a91fb113618946cd822f246a1d8c3f09413113e1b3428d8fe11506094445d88bd0a22389a44fd1831de9226e312862719e1225e44b911290ef1984349411b8fce21dc08d91fb113e47ec44d888ba22e33ea08dc11b10ee1f9c8fd93330c4a366c11d94130c4e3b843b98eec90fb4e3c161458d88e6273208dc8770fce47ec445811b23f600e4207933310fa48d43b187e10c4a3ab470c941323063b84776858d270d222e3f38877111647ec08dc11b113f34bc88b8d528237046c44dd41d1b35046ea488cfb023633f2445c40f23f6222c999887d246a1d8c3f0862523063bb244bc2452955222e8fd86f3266621f431294131dc121f6117823f1cfd21de3f391fb18fe21dc58e8c7690ef475c3128cde8fcf21d443b887d001a1f9c20185bb1e9a0034445822f112708fc73e488b880648d43b287c104a21d5c7a04881a3063b0a3f3cc6f1646171c03287e7025e4ff43138cd08fcf32d420185bb198208e44408ccb0d9a3f8434b8c9704a22a0c3f34881996a00ec20184fb249e1f843df8879876615149934877801a220443e800d10f2003443b88858c4a366a43bd12300721d943b187c10fc242e41d98d410a8a103c0a3918310ed21f6006887d1d0a0034663823b26f23aba43ec00d110a00e443e800d110a0034445941d0476504c3138eb90ee63b02445c039001a16ec11792350ec61f84a0e8d3d1d52103ca0991831d723b0437990290b1a3812442cc6f1992475c65a48819d0a331c88b8eb290fb34ac9988e8690f3189466648778c4a3b1243ac00d1b6521465d5808a8f6b04ec7bd883c8b9f3b24432433585e20cd20f8c52103e112960a38b0b0a8a173a0f8c5bb20521bdc78c81f1169e099210cc481087e14142af821909490cd61138113066a50643da411b8236162a41cc03901d9206e06082c2823b048c08e458b8a96162a3ffc3970a551dce36e93fe89fb092c9b444d78bc21a8c7bc43e59b864f9c6b7409d826620f2006c00d1eb6027210cc7ed0006534a0d7c3a11299038e37a8742813b20e440d400d801a0272052c0e30431028e2648f9d1e8100360258d01080620e402580a30dfe00341f88850801b100c37f804b1b86012c05281af1b2a00f49618223024e00320d7c04b15d2329a052c48b082a100c02587c902462cfc65b8cdb089e13f40d08225219a0a3c12e876f0ee60f943ca87ff09ae086409f82ef2739028e2018839009616ec05180a501061a7c6e1804b00fe06bc6d24851988a4c1c74741af809606bc406c22710e906be0d78659844a0e7a0d7c04b101902960258cb7260e2f5a051c8390096206c811803d16763694051886f23261dcc3ff822710ea0a3c12e83e501de409c6b340a3809620e440d803d167636942dd840301061a7c8118e8f1c1a395c11c88510282042c0d7400d8076013432c91930ede068412e800d014602948e64659809a04fc37780a50cb121d61cf8dfa90e7093c96c486f82923e2a41cc655107121ae0878d6e90ab013442a48698a8a051a433c4030b761b9c12585e890c7094458548618806021c2dd869f109221767a6825081b721ec06d484b82aa40ba1b3c59d0d0d02760258dc116e6012c04e8dc0854b13243d2409d90720d9c04e82a5103520369838c0e854b441c025884b1b29027641c881b007a0d9c883804d082a012c6ca809d1ade21746c187851b4a2034152485d890204348c68af8813b00f42038b490dfe00ac6c18dc3013a369242cc4f719b52156a1490d890a30134025914115f23832426c37d23490a96152926490974c1c5ff4367809637141b3884b0caa206a425cf5b00962c746ca4367809637042e38b7306cd211e88b8d2c90874d9c421409d89f202720d5c497035610dc01648438c82125c3198562907f1a8439886ea9077211413e88568fc71cc48f5456f827a24ac9528930876f2e3c30043679a12319c20385bb010620e41fd83b70ade266481993511eb629b44188b4924361a8c1b386ea8adf341c6338839107620fc67d854b0fc615ba41fc24d1eb920ee20385bb01060fec78b9271049a093c99084f1020e11f41db81370dfe124c22c883b088a354406e883e907720ec67d483f889e272a41dc03b01ba482a41cc04b1a0120d66d287cb1cbd20c653b936710161c12417ca290b2228aa411c96d0b2225ba40ed0a5188e2c74618481b80963212409c2a9056a0854a34480d844a3652405c2b91eea23923f1c0352122414231cc63909d9198e3138eec897f189c62a44a98c4a313a1d5c3f50755012e30f86170095118e3128eea877f045c6e9404b901634241df804b097e12a436d8813009612a436d8662877f202c1df804b00721f8a1dfc80b077e012c1148d571f610efe406804b077e189c40d8229246a1d843d4846290372f1c02543bf877e156c12592770cc5204ea1e862715512036404880b8caa012a404c6251a0d1d46114871a8cf71b9ca084651849651e2025c61f0095102663d814b1911012e40486510ea2012c2048b4519d21ecc3138cf4881320243288751077e012c20485bb21ae1f7c312918315b2434c64841478806051a328c61f1012012c3a88409168a202c6708cdd0ca2339433d91829017202499187df1e3e433440447518c2e1d42403c01324ad1fa621984588fcf0bc445d47b3a0160fcc09f844d16ee)) (q (ReplayFast.packedGroup 6 0xb1e20587aa84ff002c8eb8bc88237002c5e540e78016003407391230eca3f44a0e8c3d15de34f2073cc6f19922f54037c40f242e46dc577402986da2bba005c2c907ae01bc72a800b010600f459d86cd1b4a00a4696880d1d1d00a61eb800b00de13641648e5523f6039c01480830d9a00f459d8da51a9619647694029859247ec1eb806f1caa136400580830d9a039c01d803d167636942a580291a9208e40fd81b70efe4f9a014c11b059247ec1eb806f1caa136400580830d9a039c0ad94e1091200f459d81410a9636941838239070e07ec1788a57149e29640148a5481cf00ec01e8b3b1b4a34447078239070e152c0fd825d036e1e7413f400b89b20b240378e5508060f5c8fd811b0016041c4e986e7058e039c36691b112a610ec988886d0682042411d8e0f0a96291a1a0ccd70d0a336a073ce5502b6039a163cdfb021232da073ce5523f6039c08491171c1d039e72a91fb19ae31c464c8cd50a9605040fd89571082251ca708f6312b213fc4aa894f095a01d44a88473123d002e26c82c900de39541eb91fb001636543668499190a039c18586e7107a21c411d884906a20d041a6884f10a6215c16386570d3a0e2c97840e79b4a523c073858b1a95039e92587611e361da43aa858b01ce383a005c4d9059201bc72a83d7001637ec65b8d2d102a3a3a005c4d9059201bc72a83d723f600ec2af8c711a9634446a4915300163cba2afc2c900de395426c83d723f6157c2a5912d1909157e66b8e0f102a3b4a0bdc141029235ca037c06f07ae3702037c55f007a13641eb811b02f601bc3788dfb052634b2037c10725fa01ba378c03b059216ec2af8083080e498c23e919909b105ee2af840709b20f5c01586ff1b4a04643788d2d1d1e052427c817b0f12404484c46f189b20f5c2af802b1b4a046420382c90b76020c931847d2339157e1eb82c923f6157c7468cd3222e3b2a2afc4d907ae0b248fd855f22c2335a2afc4d907ae157c3789041196d157e1eb855e8de3152c89683d71909157e08b8c848a231d9c7a4878b0ec21f5c08b814908321e3486144d987ae046c6c143d7859247ec08d83d7010600f426c855f1caa2cec36685110c4a344c69c877b1ab5157e26c82c90b760f5c203808324c611f48fd811b0a2218946cd8d5300761bc4689810d0abd1bc68fd8d9b007616ec203808324c611f40158d390232157a288c6251a45136616483d7010600f48fd811b081e144472a8b3b0d9a056c26c86251b363464378871a8ea31e243c3877d1e3e204238dc0830d9a39548fd8e1f007a2cec6d485130fca4ea2378c03b0d9a140c9c28545028e1f2c1d0853314b5136608d82c90a220f5c04186cd23f6189473584fb23f6395404186cd1cd621bc26c94de8a230b248fd86251b3600ec9988dce89b33c7c12e9226894b136412d86f123490f5e16491fb10120b241eb91fb023616ec2078751094a18942888199081e3a0438d45119c6a52d47ec85111ce912963a882c907ae395408d85bb10c21f9c0cc91fb1caa34642078df32412129492a86271de91f9e20185bb1e9a103c3f388750282042490484a5103e493a43ac40f1bee37f408a814924124952430c75105920f5c72a91fb0236359c43094171cd5218620185bb1e9a1f9c7198e2b021e200693792028fcf00e4207854b112e2c2c36d8b9c8ea30b248fd85d98c4a322a286c00722710f5e16491fb07ae14342ec80390ea234bc88a8d528ea300e48e945d987ae319a286c2c907ae47ec08d8d1718d2445c6914465807611921ebc2c923f6103c1eb850d0bb21d446cd86218a2618823a8c7e71b2d143628691d123ae31fa310c23b1fb1176665c87e719bd170e01c896287af0b248fd811b07ae475c9998ca08aa3103c2ec4465900242e2164c875001a33fc08d81b30aa2101c00682c904ba4cfc3ef8f1f244e05040a48df90dfe3a22164c11b0366154401e84070106171c032889b001a16ec232824f248a3d048f685590aa61e7c01d82c888cb046c2a8889b08ca020c36681b3001a53942e144658366101c04185c700ca00342dd803b0592132457a83fb091a3e7490d836b0daa144c23242c9a6624cfc8de82c91d71170e6db82c984ba0b222a8c11b036600342a88d2b196a103c3a84551801a046c2a882250b8631bca098d3f26f2218469e45c3801a06cc2dd85c308061b9c2f1854500764c0a2e1c40f044a06cc8eb889e8aa3003408d862104a221242a885c318de4de469e4551836616ec20191090d9a0e842a845c3801a18840d9840f0b86227c08c850d23b5227e38d8cc8805700f4015489b801a224e4318db2911708941138e7c90c700343128db88c4318844498cb48fcf144c7ed478da2be2d42310c22f297d170e38d8cc08237046c20382f3020e408c04185bb0b8647ec931847d0c42365458e8dc48c4322143c6803b0abd06ae0d5849708664e3a2e1c00d1b66046c811800d19fe364c8eb8db4811f3b2c76e808f1da506662018f4c8237046c3f391fb033236548fd91171b89066665b8b1d19ad046e3f391fb00ae046c44d886306160664310888b1b3626942e1462198ee188463c486391361f9c08d91fb10c618943138d6091371f9c08d91fb00ae227c44d84030b763d3244dc89b03331b9c097935d1caa051c293839714021d1c3a585630ace1be465e92f50331) (q (ReplayFast.packedGroup 6 0x102c09f841f0fc21f7c3b18f1f1f8229c4636407fa6c600de8a183c8801f4dec2c7400b801e00346d98037010616ec03f800b0ae63c6447284a9097d002e007800b17fe003c005803700fe020c36680a3103a34b4747864f806a152e12e849e81474c1c680407f806e028c03f41ef887e08b2051c1ef0b7615cc4728083080e3d1424880a309530ad491d407f8016003c03f8bfe893f011c20c8aed03fb1db404f407f801e3654007807f006607f46e2407f9a02003e01b8083001a16ec00786cd00fe21cc24f8e891a5639f42548df911160e7a24fc00b00fe00345fe85bb001e00dc439807f001a222c0fc9307093e21a48d144a9801e00dc20385bb01060dae24583fa80ff00dc041800f0d9a171c03284070b763d14243807f06d62bd4361814688cb089c1cf407f910a002c03f8267963a301203fc037001e01fc3128037001e07e400582130b763dbc04184071e8a159411291a30a8a051c1ef81f914d2189c71340298dc617aa007c00f001a364c01b840704ce1bfc0f7802884cf00dc2e380650052028e32c81ee80532214007c267006e171c032800f049e00a4051886284cf171c032800f005200dc12782670147101c2dd808307f6123457a80a284cf00dc20385bb010600a41fd84c9001e093c2e38065001647b437187a50af217fc27183df078d00a6005800d04ce00a45fe4267801a00a46da8029006e003c1278407001a3d042a285d504cd00a601b8029001d0dae2dd8573171500a604184071e8a1f5412785bb1e8247b45c586e30ae615e42b1400f801e00a4006800b17f900a601b85c700ca00a420385bb01060fec24684c9001e00342328af51f3a486c1b586d5260e127e3138d4488cb00340078465260e35042a581f90472468a232c6251d5500a6007800d08ca003467f802904cd11969838d3c84cf4c1c69f41ab87b2099a007c00b006e101c23286ff03de003c25484070dfe020c7a2847d0b8e019424f81ab163a2fc460a8c5f0226193a232c00b006e11940f7800f095208e4312866083df020c2038f450b7607ba232c0370b8e019423286598106101c7a28493092a16ec2b98af517163e7432c921a89431b548714465801e002c01b83df0cc6047c24f84a10c4e1192250d3f30af6084c04184071e8a171c03285bb076e15e487186d5244603ac91684a08cc714b44ea89c08cc32fc462b839f1829119662f846518b50c0e1be914f0605196636a81a921c5127e24f8c4e8953189461d44a194de289453d84a1095115460aa870109d9150e39383131b61003e2a1800f006e020c2038f450b8e019400585bb0aca06ac0f785508abf016c1db455184260f7c85291ab14f229a431285051c4e142c3888a730da629f20d5c5bb15ea020c2038f45091a13249c386f70bfe51b42bc82650c8e0dcc36a87450cc2486a007c543006e020c2038f450b7607bc2dd8543006e020c2038f450016210c90d86a3092e10cc00781ab008a18942a88b9905ea340a007c00f00dd07be87c85730abe07bc1db455f8ae63c641e686ab2721150e01b85c700ca16ec57a8083080e3d1424984950abe15147ce86590cce17a411185428cb300dc04184071e8a16ec57a85c700ca157c871853d080e020c7a284910b76124c2ecc3b70b170afc22d938e8abf00dc2e380650b762bd404184071e8a124490d91e1044606a487186d5171a150c2a585050aa3341c0148dd68a8742948d141a98af2150c0d483b68a0b189433143e3a7de401a034c38323d500de03480371b2909169ac8da480d300dc0068db3006e002c0348bd7260e31c2117d1a920f22e62034c5bb00d2066401b822f07c501a603485bb0ae6239478c82450a0a094458586be89b3438c7a24245806e369412283e3a6f237021a8c5790bfd046e1ef896880d300dc005806919ae089489e8bd680d3002c0348f15006e3712034c037222e311a01bc00d006e364c01b8c7f0b8e0194034811b06a216ec201885c86a315cc78c85bb11ca12fc00c83cd15ea100c5858f4123da1b3c1a891ea8237221401bc069001600341f1811b17aa00dc5f5840f04763f5c31384f102d2310208dc3e3023601a420185c700ca16ec26c85731e32239425f8f4d0a09136603483e300161362282c22f04a2212226cce550b7613641eb850489b3100c7a68037045e022c3b0862509b1141688b8c5689b32fc460a926918750f8e26c800d07c6320a26cc0690b8e01942dd84d921f215cc78c88e5097e16ec1db81e903f2211226cc5d907c70f8c03444bf8b762bd420183fb0d7e48ac0a343e38066100c2dd8f4d045e401c3b287c110f10f5e366836d87be216a1a6c64708a201be1ef83c880d3002c0348bf900d2365c034806f18fd09fe018933081cf08a482f406f80d200c49988cfa80d3002c073806f069a01a488b827f134a313213fcc4f0ae63c6437b84be80d301bc4d2806f00d2011c874406986da039c037834d04fe08ec3d1806884ff09fc6a985731e321bdc3138d5884ff09fc770434d80de15441a6800b17c90d361a6836d9e2a01ba1a6c50501ce01bc13f834c86a311447ce434d9a0e00dc20792da84ff09fc87c43418e3a276a13fc25b006e068411790071fae09fc3b442c99e3e2ef2037c06f190d0b1e298896a84ff0f8c855406f81ce09fc019862500de31dc2b98f19058e31d437b862718f1) (ReplayFast.packedGroup 6 0x41541f78feb0be503c605a800b007e007c2dd8af514fe036c06880f11ffa01cc9d040f1803e002c05a80db0b762bd4078813b031e06040cb86d50d9219da078c00b016a007c06d8a7f034e03c445780f281e3015c53f85bb15ea488c82a80f10602005c3a28feb0df24e3c78e40f18b76178c1f78a7f102203ca06dcac7027a43bc14094b2816b007c2dd80b51ebe0b9c9dd82b5053902d600f80db0b762bd40788391073226ac8a180b50e66203205ac00b01b60e440c3875d0b76488c1b98017016a01ca1b9c00b0b7626ac44d84be81e3002c00f80db0b762bd40d380f10276063c0c080851356065c36a91f121c607642f09262832f488c3a5874706021be437a8807296d03c6005801f01b6069c2dd80f10daa1b24476880703b21784181819703360e0c4d588af24721ed41524197831203f4079cf7b21dd03c62e3801f01b616ec57a922320aa25fc07980f107be006c7f583c881e71d2ca1988ad0c924e3a078c18901fe12fa06dcac7027a410c06d90ee803f16ec005801f0daa1b24078803f00ae01dc03c82070402111407983b707820dcc34e81971f4e1ccc8d24373840e4db402b803f0b762bd40d3813b010a1e9c84b91e103be191c0138438832f1b542dd869d033e3e9c39891a481e716ec00f86c9001603c401f805700ee081c9b683030daa01e42f68ac7027a03cc3998373073503ce38481ad127e24d44a089311266164452f40f1803e16ec384800b035a03c40cb93bb0f0e1cfc09d80850f46067407992630bc226ac14e82ad05d20b6c1db91ff0e721cb42c789c502be266a3d1d3bb0b761cc440647878e660e64a3682148e7f03c400f85bb033e065439887368e5b3eb44e14197803e065c396813a8e730f04037472d810a1b542dd8af50016069c4d590e324c617841ef896904f225f20cbc0f1003e16ec396819f032e1ccc39bd46d11651cb6078801f0b761cc439f946d116912fe7bd84a881e3007c3648709001606b42dd8ac7027a26ac49f80f127760a7417482db05c2250449889350b22057c1868303126503c62dd892b21de09cc399892f28da3e6a00fc5bb0016488c2f185e507de088c078803f00ae01dc03c82070402425c2f981b9038a12fc1db872d003e06740cb83910f0e1d3c09d401f8b76002c1038201076e1cb40f884f1003e065409d80f5099e21e200fc739003d1cb61c18a10897f002c0e281b9007e425c10082070b762b1c09e84bf0e5a17b431783030f463df439b837386e6180a3d1c709001606b42e380b28e5b1d2c3a186f91ef912fe2dd8af5223a14b439686f708e503c61ef88b70276208c25f92230b762bd42bd828d01e20e4439b880881e316ec57a9223097e208c09d857b051a0c040ce813f01e2133c6d286250f450a363a5874303060df408293a3051a3ff245bc823097e16ec57a85c7033e065c1c8839912fe0f7c03fc57b00fd208e25f800b0bca088c29083df0af622dc0dc81c5038e085448e93e50e8a0df441184cf0c4a369245bc5bb097e0f7c2bd85210bca088c91188b703220edc44588b906021cd426792ef0c0522e61ef87450bfa516c4d648b787be2bd42548f7b0a0a4dfc9538a751ffa1cd445ac1951167180c1c18264915b1d1c3a586f920791f6e00987da8f4f02142dd85e1115a17ca253c00b135616ec57a8085034e129c33584d721e250b2253c00b135616ec57a86b5034e076440382230bc250b408286ff0cbe11f45c5806f078229d476484a70efd19de0d385bb14fe438c32383030ced14163d38c8a894f023c645808d0ece3d2425385049163021484b88af8b762bd436a86c921c60c0ca3248ad81ee498a455d3bf079240bc7f548a5a102227e082837d0606180c17f82649023015c341803f0b764a9c4268807277e0e0c4088100909b03fc08190811f4e213244dd2a701fe1e1c4034897912e09d41398a22912f288413e8a34911713c443c488586fa453c54148799b4a36a40f5c40b03d51c8e3918af70e562b32391c7250e461c745654875957e2af423889fa90d3189c6d24863947e28dc51d8313147121864b2838d12cd21764d489e3062626e242cc97112e625ba41fc2271b61123e24793d4905f0a1429546838d064e32163c531058e26cc13b89808fcf1f9c6d2477f8efe3692411c4cf1b4a36a4a098cc48e2326e438889bc903f0e0c57a942d10230bfc18140178bc617941f780168b27208c2cb859313c12036a36880984ca180a3f3cda91b6214044e0408f811e335a267d4ed099e0c4c19289968fcb1d2c37a90d48f57327c98c8e0102223ab234ec197032a1cfc41f869c8f4b0f0c49b47a39a7246fc756479d85860f7c2bd429d90f60a7410a478d87224edc1bb91a48d3b4edc30140b3926224cc4a18935147e1a74059478b87061c04239438387060dfc301478795ea53341cc8ffd053b3c4c14e477f8c4e36c23bdccd310b2335238dd0e301fd1bc601181d68d871bdc29087488d7f20bc2cb8593149511ce2ff83c109dd0e164f48a1908e6287a18ec385153a0c7455d83151585196689686588cc733f4044924e8cb333ac67285d517c513d627a8659225a3372044c7e10fbe1d8c78f92330002011c0448bd289eb140427a8661a25a339232cc50b1bb90e161c28ab91539163e4be899b065e0c544e387b7134512fe563813d09530f7c49b40a3820e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x223a03ec0570d0600fc03e83c9037a03149df41cf807e0e6c81090c8830f1d2c2d287448307015c3418085212e087a059c00b003e15740d385bb15ea02cc16d81871f7626ac09e813b1efe0c540c18139061e50b20cbc455018d061e16d80b30b762bd4005801f0aba069c2e389ab030e04f409d816521c61d0413783110602072c14680f5081a123c35986f510ba073c0cb883f0e3a1cac4dd4197832e085a146c01f0622002c0ea81a70b762bd44d5855d016604ec871813d030e0a340a888a4851b002c00f8311030e157415082ab055a0c0413781a70b762bd44d580b30276438c3a0813d061e0a3216cc6591b950a362dd8af5020a06141468ec905b10c46137801f030e002c0d385bb15ea26ac2ae80b30276438c3a082db063a03d440f830f86fa2032137c00b034e007c2ae85bb15ea26ac059813b030e438c3a0813d0efe41546d4830f1b4a041c278888b0cc60f7c13789ac861f36941ef84fb13810bfe42b827b10910b6e05985bb15ea002c00f855d0a8a069c2e382230bbe036c10f813a8513214c427831910e102ce2dd8af50016007c2ae82db1356061c0598f7f062a0a242ed81cd0e821a8c0eb929f003a10cc037428980160b6c00f855d01663dfc2dd89ab062a0a2417f8323133e0ccc4bb42ff926224b419789428513369418d80f88273004c9d540f9925a09e449540b3830e002c4d582db0b762bd400f855d034e02cc15081cb28a20aac07c85db0f3e087c3db81391fca065207cc01f0166514400581d503960c040c382db0b762bd49cd82ff05120c4c56381951ef603e442642ff803e02cc00581cb06020b6c2dd8af5061e0a269cd800b0efe0a243a286f50d4902ce0c3800b13560b6c2dd8af5003e15740d380b305fe176c3a0821f0ac90bfe17f8da506220c6e31285048167002c4d582db0b762bd400f855d034e02cc2ed821f1ef60c46959892c816728b400581ad0b76171c9cd877f0e1202cc58a86a4861f0c3c188832706362682188c979062225ea187c933061e24b209ccc9302720a24499830f861e24d2144cda5051243ba18ad3bb05c20a7217fc32b06e224d41908930816728b405942db8b762bd4005801f0aba15140d385c7044607040e985df01b6087c7bd81871e8a0b6c840802d0f4a0eda16dc5bb15ea10dc57d80b1253e4e3c15d86ab101102ce0598da5051318943d5421f810a136206dc065164a1d4c58440b5840e00fc3a793bf05a60e0c080408f93ce0dca00fc0b500ae002c01f801f0b76023c180821f26da0a842f2862f038a036c18180770b2604f40c7818d1bc61c8c3bf872910b9087e01f820705ba01da06dc30100ae00fc0e280770b2623b42828de30cd6036c38f819321dd023e05a800b007e007c2dd808f0bce17948f081df07de009c10f813d02760a24452421f801607642f28f7123c216ec89a8f7b110a24b449f8931128224cc41f87290b220c547568cc50b863692047c00b016a00fc02b801f0b76023c10381b905b6087c09d87a70e9e1dfc16984ce85b70e843c694cc843f16ec17f8f7b110a24d416d872b0e4a087c4a0833d12850bfe00581b9040e07d401f80570d0616ec042874f212e4efc169838324020b6c9ab8ac70ade24d4499830d10d10b6e6d8926129ad023e111800b016a00fc02b8683003e01dc03d81dd0046069454280db00da164c0698de30f1a129c380808e816b02d42dd89ab27760a7415682ff003e0b6c09e813b05120e6422544a78e221cac38c89e4873309948d287e30d42137426f94b707be2c3a16dc0b527760bfc3db80b50b7626ac9dd829d05b6007c7a98f5907323dec49a8941126224cc39587ea873302d42dd800b13564eec14e82db05fe0e641f585e10fb644d21ccc0b50b7626ac9dd829d055a007c0c38697063e20221b9cdb1107e0dc64bd943113090c4e49a8943065224b217fc5bb016a26ac9dd829d05b60ab400f8f590efe133c1be880885b3269c4d9831313b9085e0838de31b96165432c41cf90c225c20cbc97b0e4226120c3c0850f6903c69308db0816b007c05a80f1032e1d740c3819305c61e3482b419781e2007c2dd8af5001626ac0d38217027602140cb91f103b2088c2f086971e8a438c32f85931bc6023e0478868832f03c400f80b5042e060409d8085001616ec2f185e507d60f7c0cb82dd039e3dac45242d386061ab417f946d1ed9085e078801f150a164c28290ee81e3007c05a800b01e2085c083813b03060b4c7c8915124f2129a169cea50b76178c2f283eb05a651ec16c878c85a7201c08283030d5a0dc4404421781e2007c7aa85930a0a12a2078c01f016a16ec57a800b034e03c409d8217051206744d582d303b2178434b852a85a702143358f7909ae438c35390f10209023e313808e851316ec1c1815123d61cda10bc0f10276007c00585bb0bc60fac1ef8197060229d46f189e706fa268c3bf89c7062626b20cbc57b0b76201c8a883c9113e3e9c27291a481e3007c05a8195033e14ac16984a8816b0e8457f401f801616ec57a801f016a00fc02b80f105ce080403a92ad079202ec7208197031a061c1c88ffd042e0a2484b80fd0f69065e05a801f001603c4173807500ae0f2472080bb255a16ec0cb86d50d92159c36183031fd6116c32284331e260e0ca58800b007e069c4588f7b126d065e2dd85e30bca) (ReplayFast.packedGroup 6 0x13a40a982c30726007c005800f135600dc38090050dfa4a7c228938f07d613a40a982c3052e48442ed824b28d500de2dd946d1166134a014c3df006d003e005801f049601fc34d852b001d007601a80391795003e005801f037a06d4005801f049601fc34d85bb1356003c2f586d1069629840f481d8801f002c00f89ab036a092c03f869b034e16ec2ae800f0da207341a58a6115ea0c540eb85ff0c8e0074011834300dd003e005801f049601fc34d81b50aba427c01480c502b602441008f4520ea03d417b800e83d30b84059400f949225140078ed881eb0bdc49e40918016007c125807f0d3606d42ae909f061617bc19d85cf1e8a41d476489df13b626044d389dd0122192c41b40c58016007c125807f0d3606d42ae909f0a8a00a41c781e904020c7c07a8a49018a0242100c865018a20f20f4c1b5003e0e4c1c7800b049601fc34d855d213e15144d585bb020e0b640f4831f012202cc27a88591b8a07fc5ff41e99f9e21c20dac00b003e092c03f869b0a5601fc005801f049616ec0da85e683c718946f141b5803e002c0da81bd80824a820dac00b003e092c03f8029036a1a6c2a280f48053002c00f824b034e16ec0428f4515ea124c24a89ab21c64a7c01441b58016007c125807f0d3616ec0de81b51e8a2e2c005824b0b76078c7cc82ab03cb4d7c40641e3894e47ac2fe93bb02e106f61ef89c713821c9c4d641b591ae237a0c9c1b50326370a0dac51520561404730419389ee370203fc00b003e092c2dd807f0da2176c36e8193069629840ec946d05c208520c9c00b003e092c03f86dd032647ac1c093bb0169064e03f801f0dba14ac0c941b187d643c425b84388327002c00f824b00fe1b8c2ed86dd0362064c253806d136609ec4c041b19eee3f0c0ec4193803e01fc2dd800b080e26ac36e85db07d6092c0c98f99016607641aa94491d92065e38a80e3144e09e45194193803e01fc2dd800b080e51b436e85db04960c2c27e82971ee23d7c0cf81071d921c5416c898113b606d44ce416d957e2b840da8aa6818b3fcc071850b15450306996932481674eec43d82151e2607a4303407f880e0fac1f7800b003e092c0d385bb15ea17942ae807f050e0a5c0e581c303aa031419b83491f76450c016816d0306298484f863d03c614ac05940b5818225d2059c49d1baa02d43138dc50ef608a4059416d8b762bd4a3686b307d20b0a062c00b003e092c2f2807f03aa070c0e58297050e15142dd8af5080e0fac1f780c502da060e37a86f9253e450c01680ad086a21f20b6c5bb003e002c12583eb080e17942a2807f052e072c0628f731eee0d7c083852b02d905c6533827912e905b62a282d91d921c8a062caf528da180c06294cf0a623ddc5678dcb001e0b1a062c0c505be1d12062c2871eee279c062810710be0d7c6e5837905864a9c6b88c1b0baa388a07ac2d901c7217c6bd407f8b7626ac03f93bb053a0ba417383df088a248a062c745030501fe00589ab003e092c2f285bb15ea069c09c80f502e23eec06280e3072a1bd494f83df228615ec03f82c301aa065a071c5830a620e8c7df8a6105c618f40f19242818b05c420380f50016007c12585e50aba1514062852d072a092c2f2855d02d90316298909f01c60b6403680c5164105c620380f50016007c1258139135617942ae85bb15ea0fac1b1835b026a0be417e929f101a3dcc0c9852d02e1064e15683b7088a10e41e0818d935a09ec4be40f58016007c1258139080e26ac2f2855d0a8a16ec18580f5071e0e4c1cb868f031a3dcc1b0810703220b6405a84f5225a1dea0c6caf528da0b0c0c6818b03ca20ba0c6c3df0319038e07180b4831b450c1e484451d923da443a8a7315ca2a9c5708ae30e1a06c207ac3df003e002c125836302420d6c2f2855d0616171c07a870302ca1d1434982c5138e27244d6899b0cae1c3a07ac57b003e002c125835b0b763dcc07a86028307279c16c40f584964bbc1ad40f393661c644ef40e38e521c5c4f240c593b6165c4b540c184f209c44b040b586822772059c9830b2e257a00fc00b1eb6007a036c00f1b95007e00f800b0aba02cc01f80b900ae1a0c2dd80b51efe3eec0e793ed073a03040c680d1032601b44d593be80db00fc2ae80b900ae01ec03680851ef60a32036c0570d0601b407192308183002c02b803f0d0601dc0de89ab277e1d3c09d8f7b0f6a1114062893a816b007c005855d016600fc05c80b504dd02e62b380571ec601da05ac0570d06002c01f855d034e16ec9f682a10182034405a813b0302063c0428183212e0fac2ef821f00ea22ac34040b581820344005803f00ae03cc0e481bd00ea26ac10b83c9017210d405a80b081e70304005855d00ae4fb41508683034e16ec07a9231135604e478e881f01e503d601f855d034e177c0c180f28183002c02b93ed007e1a0c2ae81a70b7601dc10081c9037a26ac060813b010a060c3a790e30d02176c161840d01ea16a2060c03f032a085c1c180c1277d09be00580b3007e007c563813d04de43bc10381c9037a085c363426f827a2b1c02b800b007e01dc0e484451356085c34080b515f624ea05ac1bd00ae1a0c2ae81a70b76438c05a40e38382177c2ee80e304dd0a36222937484df015c341803f212e00b42688f44843f021409c88a4842f02147bd888704f6)) (q (ReplayFast.packedGroup 6 0x2c00f80290152009c0368531001e00fc1258f4b0ba6015c34181a70b8e17bc05b93bf0176179437186d10c8e02b48f08b168177015c01f81ad017601e41e0826513b2276c4eb899303ce1624326856c816f002c00f80290152009c0368531001e00fc1258f4b0ba6015c34181a709fa076487882c305362c0c03b80b70bca0d5438d80f480df002c00f824b005202a409c40278016003c01f801f049600a47a585d30152015c34181a7004e111409c806f0182057c78e82c302a60a1405681b082bf1c040aa81570c8e1144a3f41578b761b4417d848e804f009c005800f0052007c125838f01523d5402b86830016174c01f8f4b1e3a1114764852b018b276c2c68926804f002c00f8029015214ac01340c185361b8c33940278016069c00f800f00ae1a0c01480c1004e02a476480c4804f00fc1258f4b010a0484013829b0376438c1ba82f9029e0402013c121007e092c7a581df06c60d6401386e305f21c6c0a693be818b0314060800b001e00fc02b801f04964b1c01480a902ae038c0af81bb02da00b457d83c900ea4f320b6c3f906aa22620afc00b003e00a4054824b001e055c06280c1007e174c18585bb088a05b403a815e82db015c0ce80791f4e1a1c1e084e50c0d057e0b68ade82af0314069c9b30e56276a062c00b0182007c01480a91ea50306005800f007e015c341801f049600a47a585d301820e3c06240c1801600a400f824b0b76179c0058029003e092c87884fd001e00fc7a585d300ae1a0c1f580d302420302069c3eb0016003c014801f007e11140548ec90a56092c0ec8f77053643c402b8683258e3d2c0d385bb01a6055c36883550c8e23940cb843907820e0453a889702be038a0abc00b0052504400f40d3801e002c00f824b0052015c005803f0d06174c7a580c59e3a01da05ccfbb074501b60c9806c80fb21bca458d1c806f092c2dd81e50bd100a600f80290016092c34d81568053002c2ae800f00ae1a0c01f801f0b760fbc1f585db1ff600a401b80c5223a14d437b946d01721a4c0c38fbb1d0601f47d38472817300a400780370016007c1f783eb0bb600fc02b8ffb018a14d42ae83950172061a062c55d00ae1a0c01f824b034e16ec0628fbb00e6062c03c807708e61a049df86fd07d1031602b8683007e03140e5868106b60d8c0c7818500f211cc3c587a11235031602b8683007e01ec03b878b03123c7423984df271d01be10382970726034c1764037801e00a42ed800b0aba007c2dd8037018a1a4c0378fbb1fea0e8a0c1c457015a2c5a037c00b0bb6101c1f5855d0496069c0c181cb00dd060e02b803f00ee035c068c45724d90316005801f001e00a401b803f00ae176c203855d0496069c103829720a601be1b1835b088a4d8409a84d32506246a01bc03f00ae3fec1f583ef0d061dcc42580371ea21bf494f8451271e13a478e80c502a64efc161839305d900a600f806f00521ffc296402980161574014800f0d2616ec0378fbb007e015c7fd85db07d60fbc34180d107461d0c0c186f50349034600f81b500dd01ce068807324623c720dac39702af055c311815f8c4e3712014c06f003e0e541c984070052188c0ab406f8016003c01f80571ff6176c1f583ef0aba1a0c037869302be14ac3a281830dea1be40d2c445004e069494f914d0585057e005855d00de1a4c2ed874b1d921c8c0abc1e31b9501be0078057001601bc9f6852c80df002c00785db007e157403780b90e9501be005801f0496176c14b835b055616ec7b9880c80531514148401b8b2e057a007c00b003e092c2dd801b0bce00a400581a7003e092c00d89ab001e01bc0ab81b18b762bd42f286e3235d055e1258451271e08540d840298036002c00f824b052e47fc15889ab001e069c2f286e30da20d3200dc00f003626ac00583df27e6216c07c8f44803701bc00785bb0bb626ac57a801b1f7606d40ab8028836b007c0378393072a14d200dc5bb15ea26ac2ed83eb00de003c00d8157005206361c1870109dd055e2dd8af50016137c228818d0c064a7c1bc848e8037003c2dd82ab00361bdc406401b803614d4037409181221c9439589e2812326e438e89ba8037007c2ed800b04960a5c1b1835b07d60fbc2ae806f001e069c2dd87730242063c0c28f5107be0bb4222809109de0f2448d801b0871024626f8afb0bfe0f14340406f8016007c12585bb00de179c005801f00de003c4d580910aba092c0d385bb062a17a4152834b039a1bc2048c00b003e092c037800f1356002c0d3809081f3123458240918aba16ec17f82a480ff0b8427e406f880e0244005801f049601fc4d5800f200a0fac0d385bb0bca1b8c368864708a24e3c274838300de0a74161815701f101be00790050016007c4d5807f0496179437181a70da2191c228806e831b115c3ce41399eee3d4c0ec40918016007c03f89ab001e40141f5824b034e179437186d10c8e11449c784e90aa2054c161806f852e47fc037407f8016007c20389ab001e40141f583ef049616ec2ed807f01223eec18a818d271e13a427380c50dfa04e458b929e81f30bdc09a80f8831b16ec005801f13560c54007824b08a24a7c247833b05fa0bdc07c40918016007c1258090818b0a5c0e181d5103502461ef818c80ff002c00f89ab001e40141f580370e021bf494f8451271e) (ReplayFast.packedGroup 6 0x454499d8646803716ec2b988e51e322bd42ad90f9034e47ac3f1872f0e664fe43f2820903c21154a424017801e16ec005855b220e171c23785e30806005c0328b25048a2e7a00bc00f0b76002c2ad85e308060fac2b98f1908de0df44728af5220e005c16586f703c216b48798fd3100e45441e684e5020a3dec09d90ee802f003c2dd800b0ab6178c20183ef1416088c87c85731e3211bc1be825b220e47ec00d83b7055a080c02d938f0b5a3fac7e987352102005c01784cf1ed236946d4840b09f63f5c57f8da90816107c0ce819f020e028c0448bc8803715cc47287050c7a1762007c00d0b8e003c72a801b003e1b9c01380651e422db421888391b49009e00780270d9a006c005801f0db6235c3738e551eca1b3c3708021090a015c34181a70c8e11448ab84b909d200a47e292df00e900a62dd80270036015c341800f003e1b3c370800b034e191c22884850d9a00848ab84b9031a13a49c7803f1e3a449c03b401f801e009c72a801f0052402c1f98159270d00a600780270d9a002c00f88710b7601bc46b885710da1c8432582cf005220d43e586251ce900a624c81ad0b8e0c2c12586510c52212442782770396211200fc00f0806002c013801b00ae39547f193ed003e07c40c0900a803f3f849ae839d003d009e005801b007e003c72a85c7004e0adc15982b500ca425c5d08b6d168210c40b18265118d009e00d80570016003c01380290db61b9c03983a08053009c00d8057001e002c2dd802900de2c2c7dd824b039d01be005806f001d00a6013801b00ae1a0c005803f001e069c0148147161615740e4906f1dfa2cfa014c00b0036015c341800f004e16ec01494e1004201c4039d3ed0f1a0e72038c03f0806092c328812f071e131c2628073031601dca6d80c7277d00a600d80570d06002c00784030b7600da013c00f1caa009c03880290db63d94047907d013902de64a886f1be1023e00d8057001e00a4005802700e239547b286db27da4db432d877e80eb237c9b6865b1b6100a6038800b001e00a40a38b0b039220ea014c07107ee020c013800b001e100c2dd8075011e17ac11180b7038a00a46d8885710e20c9442740298016235c04188e906fa0a2401440b78016003c201801b004e01c404183f700ea023c0118057007e077403b91ef218a131a03ac075001d023e005855d00e2009c0078e550b761a3404781d1110a3e1c6d887931c4e189470a408f8016157434680230036015c0078e55016e072c047831d1f0e36c2047cf0f011d02de9f6803f221501c6005801b00ae1a0c00784030b76069c86f9263006f1224243929f0bc500a66d28da90c5a07aa013c00b10ce003a00dc00f07ae006a00fc6cd26ba146c7f088651506214c42b887120aa150a00dc00f001616ec00f802700360aa415980290735006e005800f003e009c72a8403034e06b42dd80710e12051c58586db15ea3eec18a80370aba07448378a8307365384172886d108a0a2400d884e80e3002c007801f004e01be2dd83a10053092c96c4027803e003c72a85c7004e0adc15482b3056a01945848ba116da2de40ae8215174607fc0a18946804f003c00581a7004e051c58586db106615740e4806e804f007c0078e550806002c0d385bb004e00a403890df20fa3d9404ec84110ae214c3e58d0f1ace32540a58dea80e3002c0078e55004e00a400f81a70b7601c4332807520de159429983df0fce133c338940e80eb3954a70907d10ae21043e58d671f4a3254087809c80e3002c72a8029034e157483794e120fa210443888570f9632541928329109e07444244027801e002c0d385bb0ca21b9c2ae80270cfa19fc4f38ba90c4a2efa00fc071003e003c2dd814700ea1b3c059ca6100ff3eec4064075803e16ec00784030bc501c6007802900e20acc9dd807f0dc201d203fc0710556003c00f81470d2a002c9dd82b30b7619440b28e550b8e01fc317830707be02da03fc02900e901c6005801f00e209340078403028e16ec32881651caa171c03f828705520ad40328b2516ce08542f18da5174621ac05c84b50d7d01fe005801f00e2003c72a85bb0ca200a4201814702ca069c03f81c51ea602e41fb906f20c6437c33980b3095a2d2a05cce551506171ca70886d10a6215c427838d061a21c46d891eb094d01fe005801f001e39542dd8651150600a40a381650b8e01d437083df00fe1a5405bc9a3135a271c1c689c480ff18cc157829908b645441e440758016003c0d3806e80e3003c2dd910e80df41bc41d94e0804f41bc1b694e0803f007c005855d0a8a003c0d385c7005201bc013906e80df0f7c007885b29c100a62dd8af4804f3d6c58f80da803f002c2ae800f0806069c2dd807107be4fcc42d906f24c5003e00585bb003e003c01480a9004e01bc03a807f017101d600580a90a6a00fc1258f4b00ae1a0c0d380750e02055c05b864708a24afa05bc24b05361b8c1ad837b0f6101d600580a90a6a01d4103803f04963d2c2e980570d06069c16185e50dc61b44323848d030501d6005803f04963d2c02b81a709fa076414d807701ae3f2422b863901a101be005801f005202a4013806d0a62003c03780b7057602ec4ed80c100ea11b422d842d01890306005801f005202a4013806d0c1502ee05b82ab0576009c0078057001600fc9e740b780de))) (q (q (ReplayFast.packedGroup 6 0x42f450340f39b8e01c630f8dc100e201dc0a980f317d9054e03b841908fe16dc115825d211a0024a6e40db8c36311a038c0711b8102b630d860d1d9647ec767407180e202b403b80db02a611fc30d818123f610640ab860d1cb9060620c847f02ae39620a9c61b1a9647ec3068d4c81b7036c048861b1a9610649518da50d7a11fc21f84f302a5036e23f810301b6186c20c8d4a82070f4c52192ad22ce1c4a06dc61b0176366a038cdc1015a01dc23f80db206e34ec081807102af0524849825d0ede0282081c47f02064a8c6d286bd066210fc0a9c5b72391040e23f80bb1d09036e03b81ed1a0102ee2a7803b01b502b630f80ad00ee054c12180ad00ee48d43b087a9206202ea06bc433086a040a056c61f01ae01dc0c0815723f602b43068cd8815b02a491a8761015a183476740ad88fe02b420c93f51b91055e0ab8181289a02a4827418181ae015c0c083d31e51060603b80c102af186c66b4139a89a25b206bc07701ae04e45eb40d780724a343b287c102ae46a406b416d809636ea0b1c22910a1057e3128ef882bb42949128c5c82b3012c641414f8a4e04bc1cb814f20fe4b440cf40f39b8203cc680413998e2011c09c41579a8e1064068414f8a4e1b7c1684023829e0be4011415398e2331c026813999a6537463840d181a2334a082c1490fdd04060668fde81eb11fc27986bd094503ce02394dc81b716dc3c8877881af02e45f640d38a4e04bc1cb86df2866067c3a582eb01b1034610d8d46818f03345ff40c58eea0282060c0b91a0102b66968d4d015a448a05dceaf140e351a05cc419043502b620b9100815308f41218cb6814700044c3409187a62e6a047c1a90e7901de6ec861f1b8501be0058c8e80db088c91a405d8a8a1d4a02dd165266d00de5b89006804f336c76f87bb1a9d008e09081008023299ca2d80ba801b100c1fa803680170034051800b0ab616ec013867b21a60e8402d8fe10d9a0e74008802327c9016e2dd800b0146156c0138403001a434c2f1807f06ee47aa014c6af1109007e9d380a2802f154c97d400f858202e2006c00b0146005c013800d0d9a082c41d400d801a003c00580a3002e441c01385bb0ab6051c10591c70b8e01dc00f808521d5007e328801f005248d43b187e1206e36cca0988808053007c0148cc0804f028c005800d001e441c0134029999600a46374017801e005c02d849b0d99016e051805b0016003c1ec855b0b620824036800d220e16ec00f80ad018e023a02dc0170b76028c02d86f728da4e1c57a806d0016003400788270b8e01dc3458689015a3e9c02e86c90e7649ec323405d801e0034037405b80da005c051800d001e002c883805b00ba030437e80a901223de400f837d0356023a060cf190b3e129a02dc06d0016028c007855b00b65224054c0a30016441c006800f01520cf4111837d21e6133c047ccc126f23aa2037c301099e368a02dc06d0016028c883800d001e016c253805d9d6e33446a28c411552417a02dc017014616ec005800f0ab6203415592f305560aec1f5818d08ba1a4200bc00b0146441c006800f0ab616ec03780170806051c7a085e30446023c25391eb05760ae402e800b0146209c2e3800d001e01dc2ad85bb0806178c37086cf0cfe191c7a080c1038e06e40a391eb0576117c875802111be12e402d408f9d6e33446a28c41202648d40239266802f01b400580a3220e00340078017011e0314063c00b001e031c0e281aa818f002c0518203001a003c0369107003e16ec1db85a112f902e615e82650979023e05c808f00da1b242dd8302818b01bc060c00b0146156c0079488811f0034007800b0146441c037808e81730034007800b0146441c036801700de156c505809101721d141be84cf038a5222037c00b014616ec03782030b3e0eda037c00b001a003c051806d0cfa209c2ad85c700ee0f642d7857500de197c06281470d9e41bc89090f30c8e0abc155880708be47ac3db8265087212e406081ab1b61031600580a3001a003c037910700da0cf406286c9002e16ec18183010355031676480b90a5603ca037c0a30016156c007800d220e01b42dd85e30806005c062868b015a01ba062d0f31d9202e429584cf1ee603ca060c0f30c5a0e2453380bb84e6262a056c30f110a0aec16940a98016028c2ad9107001e00345058f4108060cf478c859d003e25f2036c00b0146003400788270ab6171c03b85bb049611bc32880a923c22bd40d8806d0176028c00783d900164b8c2e3800d00ee111405681e10e02129c6df40ad815a114a05dd0f31e6208240ec406d8016028c2ad80a90b761944883800d001e01b4047c0b90a56023a05cceb71d8233446a2827f188101b6051800b08de156c05480b90b3e01b205cc5bb099901b6051800b0ab6092c8f080a90b761944237910703b243c41aa833f020602ec05c853100da03d205dc0690e6d02e60ca934f0335028e006800f11250276318863b0dd5009e641802728823ec2047cec901a502262038b9480ef01945c940758276218a039c5bb0106101c15240718366391a037c301099d016e528843880530e7c64b40278452320a00fc2270452330200dc4370c8d005e69b8da519823aa413f8c36801f002c2e3800f002e25fc2b98f190d4216ec4728af50ab6069c00d82cb0dee07842d690f30cbe) (ReplayFast.packedGroup 6 0x103c30b804b00723f7429f8ebe811b009c046816d0c4a02d46ef408f80964cc46a1408d8c3e009a001c11101d2000c2864027804e023401e87851692002c8118dc11b4a089c6b78d011b92106c062408d9b960034290802720460234951812b072e50dc04794330336055404c94011d9902b601d80da8133408c22280991b8e02b401e94e7041a4e02056cdb31ade34046ca8415090202ea04cc43f074a273ca268dc6811b003401390231b82148401e808d29ce015c34180ad013201561e9938100aa4ab437d83910b3e1d2204cc95d1b4a371c6b78dc50d7a120404c40ad8a42047c3e4815124020df4269408d9b4a36cc290808d1b8e35bc6808415275d023608f849102a2023455040a987a6290c05692ac804f321401380a91a0102b622b84510ae215dc7fe836506d1009e0138c84813310fc2a4822c804f372c01380991a01023e0a881210335023605f84e8804f371c063800d004e02341cb90550dbe02b2046c0c7001a009c6d291fb04860034379808d021e412c707408d848648d43b08f1b0ed21d548fd800d0de644bc76580d11c1d009e046839720aa1b7c013408d81de34046d28243011e0232077cda50de621aa047c7611e361da43aa82430de6023c7578e0301a3194c80540c7801a1bcc818927d1c21030612e900c811f1bdc2908415011e023409f876107561b62013cecd1d5e351c20a80d0801b01c4005800d080e2d247ad82f3204604ac01380c7272e03046e940c7820e02f630b80bc818b16e412f85f0817b02f46d740c19b9a365c6b8848315a502f610c8d78804f01c4006840705e6041c8118f5b169237049c18dc309e61fec6ca400d80e20034013800b00b7185c6474027990a0036013800d00e2002c02d9273017a185c77b40bd8a4e05a202dc071081613eca09841f04461f84a5c86e70db62aa2013c00d00e2002c01380390c2e3b949988d5c804f505c006c0710016009c006805b1a02149c36d93010f76149c20186db2682002c76b8ba71c264ff40838800801b002c02d852708061b6c98080bd0f762d046a58847001a08a47d740bd88063b6c5d3911729263a4c111800d1f5d016e0058dc90152351c02d8d488153002c04cc7bb1b91025e3128efa81270d741af824b0545023e8d6808c811700d48a240018002441203ec20b0b5d01de093848b080a47740c384c480e3025c6848097013201f403880770116023c049886f21da301a047c099011601f404b8077011e30ac5ef850308165052047c047216a362a045c07d012e026403b840b0116318c1648b74811701c4045812d080a020c03b807d012e0264054804b174a102c2938617011e030405e80352612487c1d9843b0a8a47748fc91810986121c2aa80c5249207d48e3873c818304b402093b904464b146d6825d01de062c704408f80fa01dc03880970132022c30b8527025a101404180a900962e9420580c1180e00d4984921f076610ec2a291dd23f246042618487249203140fa81f9238e023c75140c5a482127c0a5825b200238a2060cc3f260e3a2a05ec12d00824ee411192c51b5a09740c580ef182d022e03b807100fa025c04c808b18c633d4023829f247d022e04580d31b59022e20580bd006a022c64640bd97be08fca0940a9881602a40af812d017a4b140208dad2772088c312825d031603bc71240bd82ba193c3128c5c8153057c0a78dad0c4a317467680350117011c11f808b21ce1d8413994768133026403e8097015202d68fd93c2815301f404b816c813301f49d680978c3e01f66e3807d1a01024e8bc8041012d01f66e58099032601c403b807d03064b140208da522f209046c1818d26361dbc3be83e480fb02a404b815b00fa02d420280bd02621b7c049895b005e17346ca8419018902f66d28387129a410c063891e812f10148bc81270026025c8e586ef27d6030415f820f04a60ce49778010816b38bc61140a9815202d40ad807d1292096436f895b0b9202f40b088150fba011c5eb4161993200dc60740bd984600dc65340b58152065c0a4819f034a4fac06082bf017a083c12a80b502524bbc8e540c182c24ecc8b680c0834b09544a4419f9b4a09641c3897b20ba25220cbc4190436329a0c9c099032601da062c25d0f2203120c9c1931a01061620c8483021606120c9c193032d067610593928327186c30681931b89065e6c18ae91b65064e8fd8dc8830b1d449d440db8a9e4f448ca40c186fe004204ccdcb1a0201c406d80c100ee060c202812d030a010496280991b4a088c0c5818d032618341cf8e128327011c01a812d0832149c413800f04ba027c24f876f03ea1efc1d883b3087615148fc84c30dae1b14837418d873e303a0c5c12d080a149c24591dd2682061e36b82d6830b4fec618825d2769060e03b80b91909036e060807100ee036c6258d4f22ba3b7206dc5270306061c20c80db0309061e30d8d4a81b7036c01a8047212a2dd423e876f234e47e20c2cbd722ba335a0c1c527048600e404587651fa21f040c183df22663ec44e08fed188d060e5f68f4f1a9503060388077018203ce8118c8480e301c40798dd082af4c249ee40f380ee03cc205807102ae060c205931d0fbe3c7c998800124c9060e98a8bf282af03cc038815702da02449d6415780ee03cc038815683031114a5689be82af190c6ce4153887e)) (q (ReplayFast.packedGroup 6 0x674a5083d507fa05942f7826108463c0c31e848704d217141fd808520fa083a0f1c20707aa078a106c5232581078e2118c8303c63222103cc67007e05942f7820729424abc2b08269041a1c1c042907d04c2083e451820982920822106c3d10845081e6418f3f1915027e036809f040e319a104c1411939081e5e580bf808e106c05f82cc84072f7c5ea90bb17b508063cc8bde813f027c63341f18a2e52520f6cb4d1e0d079ea5092af07a24ac42118706813f019404f810387aa4cba04fc065013e31fc85b8c8a813f0ff49448c828067011c84580cd006607e487b406d80da3614081806d03ce023468181ed00822b747ad8e971bde30046d38dd11ae2011c04f41ed9bde365c79e8c0083d731346198c3d217631420f3c06d190d03cea5e83b480db040c0368c7d03ce03ca0f4c517084e1ba4a4a41e780de0f3c90a40f381e633e20f2c427292a19a404bcf67012d03ce03790171b02078c6c3406d820603cc036901b029e02ec0968405214e3cf40a84097812e13a20f1d429102d012e025949683c3012c40e41df809620d20eec04b0659076e025904c83b3012c0ed41d5809636920e7c04b19b1072e0258b52838f012c6e241c580963a420e1c04b1d6906f60258ed48377012c72d41b98096371a0dac04b1d9906ce0258ed08363012c72b41ab80962d520d4c04b1b8506960258dc8833f012c6e5419b809631220cbc04b1d9d064e0258d6e831b012c708418b809639620c3c04b1b65060e0258c4282db012c747416980963a320a8c04b1b29053e0258d00813f16d420d8263046a0bc410e809e8247146c2428123254e05442e540f381e60f5481a40f3809603ca081c1030c26373a0a2c269131d040e08186131b11040e80d80bc817f1d6413187f8817b012c3098dc48177012c5ff40b588024a2204bc26b09cd02360258dc080df012c6c1406da0360196642804b883a023430b800b1a16012c30b841d011a002c0328fd51ba60194025933f0fc21d8c036804b0c2e1074046800b029d019630b841d011a002c0a28d8c809702340258f5b011a185c037404b809602d420786210175012e0258097017e02f40818064817b185c05f8585017902fe05a8617012e144c20e808d081e002c20f87df1e3e189477981490146489a04bc097081e4f0405dc6170175025e03280970b0a012c1e98a4308ae019402b8617016a059405e803d1fdd012e30b804a812f185c20e808d0016118c05a8617083a023400586270c4a028c04b82690a32144c4c940bd883a0234005826900ca097467783d3131902ee046841d0016367a025c04b083a02ec04640b580ca05140d980b507a6023420e800b04d202f205ac1450c2e1074046800b0751023604680bf00ca187c05a4161875a3af20a5c4050916052a0afc03b1af905761f38d7082b31e641d7843f1971055e3f983a682ab10fc23c414b824e13120a2c065083a0032073d4190f79034e2db93948007050400140d189220fea049c2ad012502f612e898c81470974051408f819a3632038c57321362bac22d40658c3e02f4032814500e200d430f948d04ba3f9a038c06500e2187c0a29309243e10ec032804b006a03440478ebd1776039c66740d180ca185c0a29309243e10ec0a58bbb02aa10745d286271bce146c242900320160fcc37b80d301a105560738cf2829701940ab81458c3e0512038c41d0c4e01c20a2c0651a110346228814a817b301c032c61700ca02f205dc00b1b79019630b8065083a002c0684065828a185c0aa812d22521074005862702b2171c032841d0016149c8e286790a8a02ec852928e82b335949838ea681a30344685406f883a01ba0a2c41d0016185c0a28c8e82ab185c0aa4145845200d480387611e3e1d947e881450c2e10740058d0a828b05143dc415582aa10740058dd282ab00d420e800b02a9031e0638c39184a042c60840c7818e1e0c60f414b82b21b5c365814a82b3130c3a1874705ca52620aad37d1fb9053ea5c87630dce51d490140d1806a0342089c405025a3f8c5dd851b090a020c80186e902260a0a0a5c64720720d42097c2f11c35044e20280830d3e17040968bbb0a363f8c14a86e908a20fca087c12f098103fe0a08fb681df17dc1e640e9828245248b440db8066367a068d25d1b19031e08c81131acd03167f5845b092603fa05ec41d00163022054cd79275e36ba052c70900e1028e12f8d5e8133090c523406b845649d2013d38f1fd64202006c00d0c4e009c006800b0c2a372202dca8521e63d4c7a89252804f009c313800c804f009c6e34055809a0ec43e287bd0eaa02943a640278c3a00360068d0d004e016c006902300aa015c01e80830132002c2038b491eb61e141798107017a0f4c5219381255a487457d916700d5026630f8de680ab012c2078ec12662028c90b400d80b600f402a840705e6041c005800d004e171c03287851692408c04c80a9017b02f430b84628133015400580270096185c6de4055801a148402d803d0132539c02b868300aa009c05fc6250c3e377a04cc027011b012c6ff405b804e023402d800b0c2e37a202dc027011a002c02d800d011a009c2e38065013202a400580be8153015c3418521015102fe05f80bb8c2e02ea05fc53f0c2e00e431293311dd502ee3128d5e8133009c0ac802700960234005800d19fe) (q (ReplayFast.packedGroup 6 0x375a05dc0ff003a02ec0dc8b2f234202340a88041258a45e40ed40ff803a061422280ff1bde4a140c38dd1295a377c6dd850923ca27346ec851d0c46379a0c3c01d01fe4a146f78f1724e210040c28445030e04dc95e83a5289a273c21f8d97163a373a0c3c401088a04940c3901525961f2c4d7843f0c36373a0c3c61b1b9e36e48f28dd681ff00740c2808d0372012c28482930326186c0c380ff033e0fb4182814a833f09740b5800504de05420c3c18723f6071a0c2c01d033e49c49548def250a04c40c29017047e37620c2c4ff02922ba46b681851b4508fe30d8dd6833f06e430d81c723f6061c57481a90f66052e30e819e804b049c961814b23ba19a47f48a95088d0076012844504e2035400e8285050e08fc1314287a51a1d947e89131050e3002142cbcb165e321a138c271051247ec142828d84864de429b8db48517281c6e64289850a090c8258dcf050f2e142e69354850b45846e8427d848644cca534271888a019464694bd190e14241388c890c36322c1ea8ad50a3a1874648427180ca479464183d123f64c2c64587bd074d040693f83ed0a3a1bdc81494250be900960128271202e02ec0328101037109c6012827123f601ac0c380650a6e06e2138c27d04e20a146ef85371b720f44a0f861d1bc50a1613883fd0a2e41ec899920f1b7509f6645861b191901ae1fe851702890096012806b04fa32246ec8c030203090c080427d81162ba405d946717f901ae035808b1bb245746eb406b9796301c8998c04804b0094035815b04fa47ec1428c891ae62ed46db428595d2320c40a8d6c84fb09f46448d731bb2375c084912e84fb052413e8ae91772320a13ec8151aee44cc6ba406b80d647ec13e8c890caa36da13fc7bd0f8e3c7c3b5940d219a332a035c06b04fa32246ec91331bad09f620c8ae9018b36ec10d8c8280d700941e88059283e04a403582570f960e8454f405987a2528402c8feb22e60312012c02523f609f2012c065037206a4012818684fb0194138c1b92266071a08dc035028252a2077c4050d3e049c077811b0a2e09c208dd0a7023503be09380d5090a1014962811b0a2e109c0f88a0f0dbe19a43468f6708d6139c07783dc81af0f3c038909b00b2035ca3780c484f700cc60441db83aa076c0c980bb0282011c16684750eb509e66f780b51b9e36d46cb823184620684145427787da514a061c6f70a3a4054269842907d60fb4a3690a907a217fc0618b5e84c32ff48f28c02848b1b4c2ff42418066323a0f6cbc31825077e0189482828b0f5421040bf9786300a04fc0331ba5023e0478c0880a70694019c033048a07b2019c053048a027c04381450066027c1228053017e090413b40338bde09a404f808704c209140298241011a02f4019855b049a4b14a6281df0742262a13bcc010b724a147ad8db5051e365a04fc2450f76027a0a2cf5b006501ee6fe91171c3d014e2f782610c1a09dc0438145093202f40198041258a36b41c38279041609a40dc927107aa01ec4c5933d00a63c2a0a2c60d028a374213cc60d017e301a13bc60d0f763232139c51d074109c603b81e884df2cb40ea40ff8352479404640bf817e106c1308b8901fe01b2135c493092a4a7c8f04263a95a249211ac44513fd0016a6182350fe200148564235a98608d48be87f484b30a4c5fa42418482091624c8145888a10fc2f78263028909060b281ed8f7601b2048d0990fda1ea45038dba80af00fc048805680f30f5499e405787a2015ca5092af257207b403c40e584620392052c00b014908fea468c0680b700fc02d423d8822467a0f0c63d03c108b61fa8b8a815f02bc34d4221815e47b210fc0af1e89087694a800a843347a40054217815e1bfa107d3210015081e7a3800a83fb3c9c00541e78ec60f8a0f1c411062d005e00b937683c318dc1a3413f827e00320ecc04d008e2ff20e2c00d0175070e88b8e6281d72a240758a80837b3e749bb413f87a250ea07fc229100902be1ff800a806701b404f80ff03b2071401981bd038a049c20281c3027e05243778c03015e145c2138f352929070e0938fb70386088c17792c30026472a0ecc0ff038a00cc5fa81410cea2e0a0e2c0bf17f1070e20d85b904c6068411080a0837b106c0f180ba831b03345fc40ff817a37bc05e803d080a020c2f7860d01fe4b0c111818d03aa2cec0e285b91f6e0a3c09f814903864e7c0de83d305fa1a7c95685710b8906361118127080a0c2c12981511f6e18540a4819f294606a207fc1e103aa2cec0e281d901fe06320f0c3870616097c2f7826902ca262c83881fd129502f6103820f017a184c0f38127225202fc0f041e7a58a02fc61d8c1502822e0c3b7877d0f2a15fa05ec041010617bc05e8f5b03ce085c3068dde842f3cfc30d8dba840f081c1074215819a2f92107c6131a0d081e103811b0c26366c019820f080a020c1128fb70292050462b80951829083e79e81e18c1a317204ac517012a1a7a08dc21303c2046a103c0830bde00f405e92a903ce184c6cd85390ede205c5c181411c0d07f60a0819283c7098c0cec04703fa0b3204fcc8700da019404f8c67033a405c5e5804703c63c7c98d8c8883c71d641668bca833b319c0b2820707aa06742ad820b0cf6078c2f7826904c2299413e8ab483c7507c1d0419d840e078c9578571007e) (ReplayFast.packedGroup 6 0x36c02380332376326c17a8e9e8057000c030840700ba0214015808b00a63c5c9428269014203449a385bd0bae15f441083a10f9626d44db898b0b0e028a050c269088a028421f825d131d022e954806180ba018404580bf00660efc06f40bf8066338c5978be0811700cc02e8061000602fc045851728420904a3a80df8066480c3b28fd122623022045c033181200cc0458dda817f000c01981cf03362cbc89881df032e1d6c08a81e70dce0752050c0331dca2ba475f406180ba01840198dd322c2323a030c00300ba00cc0298061014236f483d8c8e8143145c201920e80c300cc6ed803326862ba46de405d80c2017400185bb00160ffc04283fb091611f410b80df015e02fc0508b2f1805028608c85090b76002c1ff808507f611f405040bf815e0464001800b07fe171c0198f17049a02fc070d19900761742057c0af1b9a022c60040af8006002c9428dcd231636d2030c05d000616ec00583ff010a0fec23e8217015e046405f80e1231e0182070c003042e16ec00583ff010a0fec23e805d015e04648c78003017e046482487ed001616ec9a18781199502860a480a0817f04640a485090143412405087ec815f000c10b85bb00160ffc04283fb08fa122c057805c8143106478f87d7094a0282057c30b158e02bc6e6914b180102be6e6830b158e04f4001800b088a4d0c8c59441127101865978bda80bb018402e80e1000616ec00583ff010a0fec249849515ea2cbc57e8bfb049e2cb40de826717f1018602e80e1000616ec00583ff010a0fec245821700c202fc6444061850a1444909405d81c2000c2dd800b07fe02141fd848b042e01740578c4d1b52033459680611d2902be02e80e101aa000c2dd800b07fe02141fd848b0926125457a821709fe0414127816f165a1f54057821d037a084c83b852f003e151454580ea820b022c61c40af8b76002c1ff808507f6122c249849515ea085c127816f165a1f540de821320ee14bc4fb405d8006085c2dd800b07fe02141fd848b01c2083c2978c871802369c05786dd0446017491140e1800616ec00583ff010a0fec245849308fa085c0709285005636a48c58da281c3000c00583ff01c2041499c8c88820b47940828c8328821fda082c149088a52841e8920f089a13845e094bd14b903866d38dcd0006002c1ff8c8715d236d48fd920f1b9e14bc88b80af0496365a007c52f041d00166e98b2f1811000e0988387001e060c0018005006603842228dd30a1210fc4e68273135d038600280331bca003c00280331ba604146ed400f800a000c0078179006603840028125001e000c0bc83870066023c0ba8d7908f605045c0916882eb00cc6308c190282042c0bb84750f11003e092818303b210040418003000a00cc245812702ea145c0f881e901aa003c0b38c0908f620b4a308770801f145c399800f09cd05d60928005006604c41c38ddb02ea3022098c033000a000c6d741258306405c002818300060764954803302b6061c098812482f300cc6d74175819a13fc0a4931b228e05f20b5c5091ba504c627f8dda824b255429187cb035d025e1e890ae8007025c0c18005006604940018dd308f637946bc850902821204086875102f2023c78b9285049236f40b58d9e800700140198dd308f637946478d790486000a092c183000a00cc0ec8401024a2cb4938808f1b3e018460440978306076409883fd000a05d4242851703e2109c36f86e5012d05d60ba818303b204c493880d50066001404781b582b6061c48f4175830600140da8183030a076409881751f7e4ecc9cf86ef0672004c9224175806600140ec92c5030604c4938808f030a076c1c580d502e9076e753806118c905d6134825d13f103260648175005d076600281c7806611ec647821b1bc906d60c2812909160ff40cfc51703c9061e0a081491c4106161fe820c830700cc00281a482ff0e8414090710dee147493f84ed09d610cc8b8908882e72f6429b8c3c80c3011c0304169879e15cca31909b04ee10a208dc61b19bd01860fc82f500c103fe0da8183234205a205dc9211362119c4d7409ba8da3e9a017c9f314b605cc50e402598025374601401d9b6e1064062400f87fa109c54b81f0800b007407f80bb001e00146e88b2f180d00162008025005e001408d8047165e44c46b8875902823c7c8b5809b1b6a096c2b992990c09046e12c8c00800b00940178401000a2cbc89887591e3e18748668dd51b6a03be28e928a800b3004284843f04ba00149da8bfb165a2fe2017c02f165e022c6e6402f9802300c1308573079e0f2c40183c6804b0094597915d1b9d009630d8c04801f02ec00e840101fe020c0078c07008e022c8988dd90eb2145c78f901f1b764a2c12e80ef02fe026a007c0bb003a100407f8185001e009428b928b03b200bc89887591e3e407c6b68141216100be5fa8bfd02d63cec5fc82f127ad00960128187180636dc6b980cd023500962b983cf25160f1ca0f84f1089a515c2d980250c3a3772012c419011643ec5fa400f8176061400e840101fe020c093848b29aa0fec2e0800f033e145c213928b052a10ec1418a95004a0bbc01783b10f8a1d5440c419f81ae061c60187af1b6d061e0458ae917f9061607f81850c3630146ba825d008e44c40a0876d0135061600e80ff010603bc30d8c050116))))) (q (q (q (ReplayFast.packedGroup 6 0x174242870b088a00bc09b824f0faa087478b82210cce035403d801705521a4402185ff0b36485203dc22100163c5c10e85bb07fe020c1fd8af5003e010c2ff80af0082204c07c402f800616ec00583ff001e020c1fd805d090a111438584c915ea00ac93880d5005e01cc03d80b11e62197c15486eb049e06f2058c00b0b76020c1ff870b09920fec2428043234a51b42ff81310ae60874127807f04ca1f2c15d900f017501ee005807324e203542dd808307fe1c2c26483fb15ea088490d824f0ab23e740bf82a90d222da402189e680e7002c1ff85bb0faa4a0428e86f7230a05fc2ce8748805f002c93880d5225216ec1ff808307f612142228213005e007c03d80430bfe02bc10e824f00fe01ca057c6672321010e26e804280f7002c9389129042603542dd83ff01060fec2428221049e05fc039c7cb022a031c96480cd03fe27d2017c00b24e20ffc2dd87d52502147437b817f07ba17fc01787490af21b5434982a900e5017600185bb00160ffc007808307f600ac02e807b014604dc12787d5043a14bc116859b0431028e2dd800b07fe020c05883fa80f7003c001800b00ba4d1c06a85bb07fe020c1fd808b088a01ec297822d01d608642ce87e90d0d01ee001800f00ba002c9a380d501161114015815b0b760ffc04183fb0faa02bc03d85bf092e10cc05189e91436119c50c40a3805605ea03dc003001e0174005934701aa022c3ea80af0b760ffc04183fb08fa01ec05182190e6a4f2a057c00f0006002c02e93470b760ffc04183fb08fa00ac05740a38006003c02e800b268e035404584450056056c06f408b8b76002c1ff808307f6121c068822d01d6116404584bb09660d9c10c408b8b76486c2cd81fc80bb000c2dd800b07fe003c04183fb0056022c222805d026e093c3ea821d1e2e0884297801f045a028406a80a280bb022c222802b02b6000c2dd800b07fe003c04183fb08fa44a4938884301aa084c10e921b049e1a8c24b8dab00ba02be0638b2f015d017602e873b25d60322045c0030b76002c1ff800f01060fec0588003001e041406a85bb0106034400f808b097602fc1ee8218811716ec43980d100161f2c1ff808307f612240599129045a486c29e8563011619b406d81fc822b084c06a89eb144648b40c641058b76002c1ff808307f649c4058c4b1041d010e2718686801f00ac02182f7026a000c00583ff0b76003c08281250162035408a813d1e624bac7e280c903fa23fc2ce82448193059c4f480c9142d04f600583ff0b76178c2d181fc822b000c021802b026a0bdc08a800e8267218c6d841318b762bd47c085dd1f3a01fca234125800600ac0078105003e010c17b8135022b002c1ff85bb041e045441e83fa822b111426d893a820b52bc005402f801616ec2ff83ff0bc61d1c3a1859b05ca21da007c043000600bc00740e1837e0fea02ec3850d7e3462017c05d01aa00bc015815b0086111417b81350006083c39d80de81634d1c005402f805e000c00583ff0b76178c02e81fd01aa00ac0ad8043088a0bdc09a800300160ffc2dd85a30b3601ec1c2860107c205040a4825b033a304a03dc0030ab600ac0ad84450b8e00cc2d18385028205240708e1680bb000c0059347005f00ac0ad8043088a0bdc09a800300160ffc2dd805d0d6a00bc03d83fb112221fca5e8141170a35c203dc6c9001616ec32084970866528488c8731041d00be015815b05ee04d406a807b070a27a450c873b25d611c4017407b8282052410481ed1c2d017601580430006002c1ff85bb0442178c03d81d30aae07240e0811507f604140fe83dd004e0edc1e1802d086e125c05886ab00b90456015815b088a0bdc09a889110fe220ca5e92e11a3104161fd810514ee202c37a8497086e00b451881f315250416a508707255d037e0bd838480f700ac0ad8043088a0bdc09a800300160ffc2dd884307f6224443f94bd0282052403d40a194ee202c8f540438006002c80b80a10006002c1ff85bb0056056c021813301a2037c07583a103fa083c47f83fb097608b42f1857515cd03ae1e7945681bf000c01580a1008604cc068815b01aa002c1ff85bb07421f2c0fe820f28b223fc1fd822d095a036e1e080ba817f002c1ff85bb07f612ec11684b3014750e410c404380160ffc2dd86e725b2178c12581fd041e41cc02180a30b4e166c2ff8601045a17ec7c2883a814741cc0ad945920d64d9c05980a30962029e41d83fa814723fc9b383fb090e08b42bc83c322ce158c016866f01620aec7df83088143000c00580a10d9a145c7e540a1800616ec00583ff0056056c0508133017e03441d087cb01460fec06d81450976088405385e281b7122400583ff0b76022c2f184af041d022e0458a7681a3002c1ff81470db6148c04a40bf8266056c2dd800b15ea0ffc8fd94a107a24abc9078645283e15e400f83a10f96028c1fd84bb20de47cc4f38c911af620546ee40a3911e3e3c45340a18006002c1ff8061172216ec96c824b00160ffc37385e326ce29dc40590730e09025626284c3140210bc223408b8e0a08b415c8f7480c316ec96c824b00160ffc37385e323f652841e892af0af6483ca0f85790ac618cc8f9845b00bb2dfc8d2402b80ba00cc015800500ba000c0308407010a014c04a803300ba00ac0308003011e049c89480331812) (ReplayFast.packedGroup 6 0x19601f8003002e0194a1783d5041640b400a94730b621514037c65d0f8e1daca064065802e09f402cd01b000500ae0158c8c80ab50bc0614043879e05a4a31942b07da515a015cbcb002e00bc22294bd00560f544df40378c363332017c0032036005a015c61b1915005e00480650372017c018800303ba06ac946904f04ba086c0558fb10ed215342a38f230832033c065804b087a1d540d181a91032048c153819280130714001c037000600240158043002e100404185bb07f611f4017806f00aa46a43de93070f02366c02e8e2c80ab000c004802b00b2010c00b8401010616ec1fd847d005e01bc21f8c29183a089401d81a104ba01746108153184e085c6b3807300aa141c616405d8ae6157c407402f80b200bc0018c251cc6441c9838e308087010c0018d8a8087022c004802b00b2005c200800300ba2fdc8d487bd1e3e097430e8f2b002e000c0218d8f01de360202ec5b7087e000c02e91a90f7a4e546c3405d8b6e309c12e83db083211fc9ca906080b301ec00b402b802e00242008083005e000c01580590b762bd41fd847d00ba10fc506806f163a3072037c5bb049a44a40448221020e151435a81ee80bb2dec612825d006a4c1c0ff8e31093e022407c8e6080b300ac00180b7087e186c5068c2a8057005c0048401010600bc0019271020e00ac2dd8f5b041e0fec278847d00b210fc0af920a80b32c74718402b801202dc0178017016a49c40838f170b0a10040018b1d0c3638dc72792bd009a44146d68e6d018639e402d86ed25961a141c486bb15a1002600b802f00060024015805916e6398c9a4805c80b3005c2dd802f000632a4656825d00b22f3c9a491a908c2329202cc003005e32a421f801707aa47ec6528415009a1e0479587bd0ee23ef41d787cd007615141de8ca10ad201f2015c009005e000c015805916e630949b9804700dd01662c28b730072005c2dd8af507fe00bc0018b7b00ba070c114825d209e4abc9078e310a8a15e410e85e3049638fc0768d67010a085c93184a10a5d002600b802f0006002402c809516e63994731805d043605a420c8e60812b005c0178003195232bc5e78cad008e46a412e94dd0f7a32ac78f81691051016600180b7087e016450680b080b3186c6574009802e000c04a80590012000c01791fb16e6017632a8e48801339c402e822926e6086c1e887690ec210643aa8f1f1cd618748bf8e750012040205bc02f0006186c7324095802e00bc0018ca9195e16dc30d8cad23f6329402681e3195602dc1f68305012902de1ea927f012b1874659408f810a09ac3a0408b805e000c6c2406f83fe41b2017c003006636340179017002d00be01780950146023c02f806f01aa022c0214095802e023c0378003008602dc6b3815b012a3e3402f80d5079e507c4f88d8f0c3a523205bc02f0006049c06b8d8707e23602047c06f002e000c5fb802f00f7000c6f78d8880df01bc0178405000601ec2dd80a300c244a46b3803503fe2bb43ac8f1f249a4c1c719407b800601bc01a81ff22ba152c736406f80062fdc01781050006186c6c54037800600cc6c6402f8066000c6c68003006e00ba021c0031b1100de80b806e805f00ac0178003006e010c6b3807b04524dcc7d88fdf0ec2119c78f87a9249a4944725407b8006308442a8c26808700dc02183fd005601842dd801c806f00dca3380438056000c00581bb017206c201bc02b0006023c01b80431ace01ec73588551c9901ee017802b0006023c01b804307ba07f405b404387fa000c03085bb00f500de001802f0056010c05d8c291cd621bc1148036817700bc0158003011e010c0ad80b720e6007c05d8031017e188c73740bf883221bc920859712b102ee3118c2c816f000c05880b722ba39b205bc031083221bc0ff9240816344cc61540439caa010a047c00b031644cc0dd4061810a0daa017c08f005e005c05894870b76000c6b3806104524dcc0cc92210ec2392c9348e3c80c3056c2dd8af507fa000c1e894a1255e018432285790452413c2a2821d21c2178c46988a9016e2352058c08f002e521c001808f005e005c6b38cab10de120c0019343041e32942788a3c811f005c081808e812b000c6c388551b01023e0158043800608a40218d88805f005c081802e803b4dcc3b08f1f219a0072017c48b002e02141fe83fb0b76000c63e802f0a2e483c03d402f8006005c245808507fa0fec2dd8c7d005e01ee02c805d9ce214dc7264059800608a4021d04b1b1500be245808507fa0fec2dd8c7d00b20f449578129283e17e412b822907422a7c13a8a8e8057000c63e4017800601ba007c00b07fe16ec10e83570bc500162dd80a11062092c1104003805600cc0078005020e000c047802f1ba635e423d8c090a1203a2001c017000a003c0158003006600bc09b824f1e2e0692017c00f00a609a480b802b001e00cc0ad818704ba252a00bc0030056001409a800f00a6521c007802b006609046bc88151bb500160078033005e014c93880050066003c001802f0056014c938808f01aa005c0da402f801e000c0198053005e005c0b58003001e00ac029802f002e00cc1208dd3227e35e200bc3ff090a005c0cf402f8056003c0ad8033030e09047cf8928802f0ffc36d8523098a02548e1400f800616ec00583ff001e020c1fd8af50056)) (q (ReplayFast.packedGroup 6 0xfec35180b30b2602147af85f301f60652013c5bb00160ffc2a28f810aba18fc35181e10d4204ec7bd807f1f261982010c009002e1114001801d0032007c01686d10b76092c10e80a1039a2bd437185571026191c047802f03fa009c1e0802107ee10e2017c5bb0bfe23949af40278012092c10e854500160ffc2dd83fb004e08b421b83c30d021b04059802f06b2041c33081711f72129a017cf7325d24692016c1ad0b76002c1ff82210bc6092c2ad855d0aae074c0e881c103923d4401281fd00360f72012c085027600a47bd88a1111a227444492e70e3a2cc200dc3fb0036125435886ab02763dec03f89e702650066004800b07fe16ec9a392890032028410e824b013a4464a7891ea80330024001800b041e13c42dd83ff25124d1c02d82210bc6092c53b880b063e006404293ed02763dec012839d1f250076308800a80372bd41fd8027076e0f0c01686a90035005e00180092036002a004c017005e000c819801d005e005c00480430932012c6038047006d012e9388107000601340488dd8808700bc00180092036374200ec009002e000c0178401203a2b740208e972012020c00e80431b5a35dc12e83351bcd010e2228dad1de204bc12e8389295a2acc5608ea51f3500be00481b8804b3b9c70e84431d81002600b8003001200bc0128401203a10fc056861d1b4100be0128009002e1004001802f008637bc21283cf0095010e1d282790085013601e9271012e063c943404ba06607ac9838d96808741dc1098138805f0164004402b81b20652012c017001210040018add0082402480e86ed088a009401586bd087e2742015c61d1b610096001801700122b740208e972012481408390331b9a369c20c815c803b1abc2b283fa801300940048003002e00740e5802b011a00bc0ea91a90f8a1d54001814b0de620641788192805f000c00b801d02564aec1f683eb02961bdc36c809b205100ae9628112803b002400b80a500563b24295801d005e0754376804d009500ae00b802b0012010c0ea819308ca06a2021d2c5003900ae052802b03aa010c02686ed1d9214ac025c44500962bc2026c6b90d7a06ca021c02b002e000c0218405023e094c95a811c8087005c2028003023e429a015c017001200ac052852b1d9200bc02191a102d9010e023805f29ba03fa017c249088a012c1158aaa8057005c9628025801200768d08150802f005c00e8025005600bc026804320f636ea026c017003a0094015802f000600d4121928d1f623f7c3b487610876119c3aa87a924a20a3428f83fd23be043c6b680c50182368a017c003005e010c28f803507fa121494594270eb6502c576402f800600d48ae8243251a3ec43a98fdf0eca10ec21e84410a8a151c06780cb08e23f4457681f503ee44aca52851f07fa3f84260915b23be043c1028b5d1aea095c1538a9a805700740128017005e01346dd8dd9218e00aa026c035251a090c7d88fdf08ce1d843d492511e3e10ec14680030a4a0ff48ef8db7249a35b2017c01d004a00bc00b40379ba208bc6ce402f805e00dc021d4ad16c900de0178035008e000c29283fd2516377c01581ff224900ae0158dd8805f00d48ae8243251a3ec43a987610eca10ec2a28f1f1fa22bb40fa912b294a000c29283fd23be375c9268d74804b007400b8025005e00dc001851f19062adc3de91a9190d00de01a8c83082a407c3ac87bd07623eac3af402f803a00940178ccf19d24c343e88777005500be012801d006e321c01791a8806f005c1fe80030a4a007401280351906105401783b10876477c86b87590ebe1f443bb8409232500be3de827f1e3e00aa012c025191900ae20c8b74804b005c01280430005009600e915d1915007600e8037180e0094026801d006e091c32a8c2e804b013400e8037002e00bc0128c3518a208ec21f9117148e31742a28054804b013400e8037002e00ac1e7805500ba0094038405d8c66427202ac3cf0af615cc8958f2d0b5500ae017804d003a00dc00b8025003a013401b802a809b007401b801700062f7c5e8804d17aa48a410184150402147c3de87a90776113490880e51799013600b80030086007401b8bdf0c362f7201bc017000600dc026805500b201945ab805d1b7501966ce91171bbd017601c80730476294c0a98e9c80ab01340018017266a0f440c0404d802e000c01b804d00aa2e441f6901b0486091c9bc92211d0d0156a26806e809b00dc0018017266a47ec13e40378006005c01b8cbf00760174667804d20362d5c670815319d1013601b8003002e01746678cbf007633b402c8ce102a633a402a862319e900de001801700ba019428f805516ae406c50181590f7a1ea41d2803728aa095408d8415009a0eec557843f08d22ab49888ab080cb005c03283d528aa501a032c0170006017402c8a0302b21ef43d4806501a6332c65d823119cd019665c8cc904623aea02ed33523f60f4456b401d80ca0074603402b80724a343b38f490ec2090c8258c4f18ae10fc279847f272a4f6404c401d80ca00ac00b801d0486009402e937902e5017683d8bfc804b090c82580030a3e301494583ed00b9007600e8243209601ec00183cf101e40d4022802480f702e462b406580ca00aa039d2350ec21ea49bc816080cb005c0328059295a3c043e287bd0f8e1d5478f876b02c5) (ReplayFast.packedGroup 6 0x12e0018d58808f000c68340438006342a020c0031a6d00f60018d388077000c69040378006356a019c00317dd00c60018d1a805f000c6a2402d80062f92015c00317e1009e0018d60804b000c68b4023800634aa010c0031a6100760018d0880374cbc00bc60d1802374430980170033000c0a74017a68e373a009c0031a05003e3cd9084801b1f4c8d4400580160ffc2dd8083001e4d441fd801d03fa08b42ce801e8007000c0068031002646a43e3808115da1ef478f9379000a00cc23d826d1049003600d80130006011c0028033045e367a001c0050066004c00c8c09087e000c01c800500660ec43e3876b2246367a001c003002e00340028033191e367c21f8b49160649c478b803b1af236bc0838223076209740734019800a00cc6048003001a005c7ad80050046008400c4023827e015a010c005006619546de401b801a3d6c00c4013800a00cc6e98059002d003600280331bca008400d800d002e004c0028033004a008c604402580060014019804115ba3a5c012400d8006003401e8e9711f200140198dd3004b11ec0544021803600140198de50006408c0968017240a00140198021004746846cf4021800a09ea00dc005038d00660028240802f00140294013800a027a004ca7710160c7a002c00900160ffc2dd8003000a020c1fd820f001e178c00d801c801f002c4cc901b26a240cc04183ff0b761a8c6d5830301c23a5c08f8b490026005c07e80190706003a00ec00b07fe16ec04183fb20664d4411689992036083c0fe8f5b15ea08842f1910d0a7a166c2b193671062210c319863501660c0c026858b1d2e047c835801301fa0e0c0c4814d05da0b0a00dc00b07fe16ec28f8529235616641164017889201fa007cf8923490016004800b00064d140048005001e07f400583ff0b7616742d18f1911ca1cbc2f1400f801207f400e800f0006002400280170036083c0c88009003a0014007800b07fe16ec01085e323d623941c085a1002100862cd85a7045a029a00dc00b0b7603ac24c844507fe006c2248a611f7618f418f8459010a2254071843f11f61c7447b401b9ee6002c1ff8b910b76006411085e30ab615642cd860111ca09440498264803347ac034802a801f00242dd807f0012002c2dd8005003a03ac2538bad1b7d0016004800b07fe16ec00b8499003a007c00d80050bc6003c8f582ab057208744728581013a092c108838108920042007c009002e007400f801b00160ffc2dd8499000a178c35a821d223202741a791a528da09941258fa9001e000c10784f121de006423e843f217e00ec1194019893211141fd802301c610fc46e8018800b002c1ff85bb1062001453b880b014206b418f822103a20724012401b8012007400583ff0b764a24010801b0bc647ac22493bb005d006e01080030012002c1ff9289003a007c00b8499088a16ec57a85450036088435a86a123d601a4224866705760acc15588e5277603642bc80af0c8e07340ca8107068a00da00dc0210012002c1ff9289003a007c00b849920d600b400d80270276021418f802f87020042013c009002e126400e80210006002c1ff928920d6007c016801b0496009a016c5dd00160ffc2dd8a611f764d9c18f947b035a092c012401b803e00b412885dd0b76002c1ff81ad034e15740e881c103a6009400d81fc805b17747b9824b06ba4d9c33782a305561c12010c0090b7601fc00e800900160ffc2dd802128da4694944801f04ca4eec2c984a71bc5008601080090b76002c2ff946d234a000c1ff9289002e126457a85dd015e0734409808f005e04ec03f802c805f0084004801d0b76000c3688043016600ba021c0090b76002c57a80210bfe02bc2ee83ff2512073440986d1253e151435a946d234a007400f801709321114083835504ca0aec15593bb01b200de0eb820708661a1c27884aa805f16ec00583ff251251b48d2802d9f4e0994015c2bb055600aa010c0090b7617fc2bc801d003e005c24c822100420944004800b07fe16ec2f185ff0af2005c24c801d003e00842b1866f28da469400192ef00fe3ea41ae80278242210c41d821e8043002c1ff85bb0bc60884a3691a515ea06b42ae81d10392092c01292ef00fe09941fd89e70566438c07880751b610066564871915e5005e004800b0b76005c2228019003a00840758037004e08742a28db50f022eb43de91eb005e0aec15588e51b2e08ec22f859b1e622a92013c037002e0074004800b0b76008407583ff17220064111802d175a47ac22482ab11ca45b47988026806f005c00e8009001616ec01080eb07fe006411085e30446151401687810ec21ef491a802e8043007400c80170042373c3118ce51d36406462a4021803a0064004800b07fe16ec9448831043a0944004800b07fe16ec00c801d251220c42f1821d069e00848f5838105720aac1088010804300242dd8019001600741ff9289106208742f1834f003e005c010401d80060074004402f997200ec0794019802e002400585bb0006007400c80eb0ab60874111802d219a1dc43e6828a805b51047d88cc8804f00841a9801080432eb42538ec0803300240fe80170006002400e8019005a007c6e780211b56111400583ff0b760f742c58027043a0edc1e083c3005e04ec04283fb01ee17cc2c9402f805e3dec49d402f810a))) (q (q (ReplayFast.packedGroup 5 0x224016800b22b201ca007c00f00ba4d2400c400f8086003c3098036804f000402180258c1a0072011c1572131001e1ff85230db6001a010c18500ed003e000808900164584039400b801e002c000801796e60222008c03900ea01fc24081111f69003e00e800f001600648d487c70ed620ac8198088801f0064016861b16ae011a005c01320360062003d493044648d47d7876507ea1f043ab85e2800b001c8414001800a004420380830b76000434f80128003000403d4005800201ec007800b206601cc00882170042101c04185bb07f611f4007800b000a441c6f780168043043403a4017a336412402a80230fe100167ad8047163a014a000c4cb0022001400080110b76132c20381650026028c030887300ea056c03880290216050c1788a148023003c0214001801e010c2658001000b001403940018996003c005816509f2005c0088499005a4a1402e808b0001005e08c810d00e216ec203808307f62bd412787d50442087403e8075045a199c29e90e28017002c0d2401188fe466a007cf5b00a6004400b800f03f200d479982250f2e1e3c0db854524ee008200bcf5b00e2014c11c825f001e00440278f5b004a491c2f78269088a005a012c0710bde09a412f822700e60e1c54693c514c607e4029401781162a42008c00f009e00b2007c00f02ca021c036824d00a6006400790330032003c9a880110032005c9a485b9005a01742a0807a802f2c7430a8026802300640078011285e0082008c24d0049003e1268019001e017c008801700f20f54012c0250c26366a012cf330f2e008e3e093f68043185403f401180320144007c5ef04d209341278019001e009402b8055070e097c4c593c50742258441090a500424d248478022801f093c00c800f00b23ccc3098797007a3f449a48f370081003e2f78269049e006400781f503f607e4015934904be016c00883a105022084019845f089e2642007c25f0bde09a4126824f0032021c4b08213278a4d244c58615070e013401888210b723ccc209806d001e00ea03cd2150031014602f8087093201b405e83d5003500561ea820b00f23ca400a86c705ba4542027cf170031001e2278411087e13cc23f87bd0f861ea43eb87d91e92440c1dc823d09aa11dc0aa84a3000e013c028836f0d32192c16a930f08561eb429d862a800311fc000920a8007000c10a408b80060372044c00318cd01fe0018d0c80fb000c59a407b8006341203ac00319ed01ce0018cf880e3000c67e406f80062cca034c003166d01960018b3880bb000c67f405b80062faa02cc00317d1015e0018d2880ab000c5f34053800633ea026c0031a4d) (ReplayFast.packedGroup 4 0x4b3c00740098006004a003d2710111000e0018019203601ca001c02500f6000c0448007005a430402e801907fa518c83980470c4601fa003c0030112009403d84ff0032005400e800700ea1ff49a1805c800f005400e801907fa001c1ea80090b760182004c05f0932006400d8042800f122c0428015003a01f40328047000e15147d986130085001e023848b010a005400e8003011200e4012807b00fa019400c83fd07661ef43d49343000e01742b580430b7600247d940158006022400a9133008d00560108075000602240b28019046e091c0299405007e021400a40218006022400c8109225e040c0234003804a01ec0b2801900064aa4938928500ea041c3e7805c8007000400e802500f613fc0b28019005a0354001802102b601d42418143231227c44f9805d0a460f3c03f8619008d0086000801d0042187403f40218032148c0104025801601cc012808920b60062012c025005a006428b8027008601ac023861b003a3f2c3664027804a009c3098046804f00b40358018804b00e400c8517090a0ff402f800d284e1d6c066923700c6019c022805d101e07fc023400f80fe022c935400d8032010c012800d008652bc80b8615009500360068027011200b4859882a801b010c007841708fe00b42dc800c801f01ec00e800f004e)) (q (ReplayFast.packedGroup 3 0x5c6f78018801f003c02e8049000a002c039945f2351003e002800b00be035403980cd000600641e7808b0469001600c8009000a0224000800f00f6007423f84f30c1a010c6f7802d006a46a486787c72886017404086b7101e004c02282cd00e5004e00c8401203a518c017400f80320014044840100020024001808b00f6011c00e8023074e041c3e192711e9200b407a8071257646840294005801200e4002802d23521f1c3b59290800b002403d806900de001402e800f23f6010c001808b00323c043de92ed26920072007c019001201ec034806f000a01741e884f308fe000c222808b008e4ce456a80730a52) (q (ReplayFast.packedGroup 2 0x22400882170c1e010a006c00f008d000e0078047019a0064002800d00fe147402f800b01aa1424001808b088a2822006c00f0e12001402f800d0016000c06a80cd0d0a186400e8001042e007c04481351e2227ba003c00f000a002c0238073003a01fc2a486b70a1e12ac00c8107022e001a007c00f005a) (ReplayFast.packedGroup 1 0x24002800b00e6003c00c8005000600b40068001018652bc0218609003900060028003005a0034003807f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29752 : (runProg 6 (evenMask 217) (s29752,get4 s29752 0) p29752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h56 h71 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s29752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R Z5013 u36 36),Z1018,Z1018⟩,⟨(R u101 Z1935 101),(R (R Z6758 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7349,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z193 u72 72),Z4124,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5383,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z6906 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7518,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z668,Z4648,Z668,Z668⟩,⟨(R Z1494 u85 85),Z5970,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2443,(R (R (R Z7045 u10 10) u71 71) u74 74),Z2443,Z2443⟩,Z3257⟩,⟨⟨Z804,(R (R Z4806 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1597 91),Z6366,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2644,(R (R Z7193 u10 10) u74 74),Z2644,Z2644⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5074,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2058 u103 103) u120 120),Z6784,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u56 Z2876 56),Z7390,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4182,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1356 u74 74),Z5462,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2348,Z6932,Z2348,Z2348⟩,⟨(R u121 Z3132 121),Z7560,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z700,(R (R Z4740 u8 8) u72 72),Z700,Z700⟩,⟨Z1511,Z6066,Z1511,Z1511⟩,⟨Z2471,(R Z7077 u71 71),Z2471,Z2471⟩,Z3277⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4838 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1656 u88 88),Z6610,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2683,(R (R Z7214 u10 10) u74 74),Z2683,Z2683⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3982 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1110 24),Z5141,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6855,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2942 121),Z7439,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4348,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),Z5654,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2377,Z6983,Z2377,Z2377⟩,⟨Z3180,Z7786,Z3180,Z3180⟩⟩,⟨⟨Z726,(R (R Z4765 u8 8) u72 72),Z726,Z726⟩,⟨Z1534,(R Z6138 u71 71),Z1534,Z1534⟩,⟨(R u121 Z2532 121),(R Z7141 u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3309⟩,⟨⟨Z916,(R (R (R Z4861 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨Z1799,Z6702,Z1799,Z1799⟩,⟨(R u101 Z2738 101),(R (R Z7266 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3635⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4016 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1158 24),Z5292,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2222,Z6881,Z2222,Z2222⟩,⟨(R u121 Z2974 121),Z7474,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z621,Z4532,Z621,Z621⟩,⟨(R u91 Z1425 91),(R Z5771 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z7024,Z2415,Z2415⟩,⟨Z3201,Z7833,Z3201,Z3201⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4785 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1551,(R (R Z6224 u10 10) u74 74),Z1551,Z1551⟩,⟨(R Z2590 u98 98),(R Z7169 u71 71),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3372⟩,⟨⟨Z935,(R (R Z4891 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 Z1879 37),Z6729,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2799,(R (R Z7288 u10 10) u74 74),Z2799,Z2799⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1030,Z5022,Z1030,Z1030⟩,⟨(R u37 Z1959 37),(R (R Z6762 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2860 56),Z7367,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4138,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5397,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6912 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3089,Z7534,Z3089,Z3089⟩⟩,⟨⟨Z673,Z4672,Z673,Z673⟩,⟨(R Z1499 u85 85),Z5998,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2448 44),(R (R (R Z7050 u10 10) u71 71) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3264⟩,⟨⟨Z810,(R (R Z4814 u8 8) u72 72),Z810,Z810⟩,⟨(R u24 Z1621 24),Z6394,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2649,(R (R Z7198 u10 10) u74 74),Z2649,Z2649⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5082,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6789,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2915 57),Z7395,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4214 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1378 91),(R Z5470 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6940,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3142 121),Z7699,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z707,(R (R Z4751 u8 8) u72 72),Z707,Z707⟩,⟨Z1515,Z6082,Z1515,Z1515⟩,⟨Z2481,(R Z7084 u71 71),Z2481,Z2481⟩,(R u56 Z3281 56)⟩,⟨⟨(R u65 Z872 65),(R (R Z4846 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6628,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2693,(R (R Z7243 u10 10) u74 74),Z2693,Z2693⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3990 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z5177,Z1138,Z1138⟩,⟨(R (R Z2168 u74 74) u98 98),Z6861,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨(R u27 Z1396 27),Z5722,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2381,Z7003,Z2381,Z2381⟩,⟨Z3186,Z7803,Z3186,Z3186⟩⟩,⟨⟨Z733,(R (R Z4769 u8 8) u72 72),Z733,Z733⟩,⟨Z1538,(R (R Z6170 u10 10) u74 74),Z1538,Z1538⟩,⟨(R u34 Z2553 34),(R Z7147 u71 71),(R u34 Z2553 34),(R u34 Z2553 34)⟩,(R Z3315 u120 120)⟩,⟨⟨Z922,(R (R (R Z4867 u8 8) u36 36) u72 72),Z922,Z922⟩,⟨(R Z1813 u103 103),(R Z6713 u71 71),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2755 56),(R (R Z7270 u10 10) u74 74),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4028 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z5353 u36 36),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2229 44),(R Z6886 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2978 121),Z7478,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4546,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),(R Z5780 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2430 u103 103),Z7028,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3206,Z7837,Z3206,Z3206⟩⟩,⟨⟨Z780,(R (R (R Z4789 u8 8) u36 36) u72 72),Z780,Z780⟩,⟨(R u27 Z1565 27),(R (R Z6230 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,(R (R Z7174 u10 10) u74 74),Z2594,Z2594⟩,Z3378⟩,⟨⟨(R u91 Z967 91),Z4904,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),(R Z6737 u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2803 u120 120),(R (R Z7292 u10 10) u74 74),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u88 88),Z5033,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1969 37),Z6773,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2865 56),Z7374,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4154,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,Z5422,Z1329,Z1329⟩,⟨(R u101 Z2317 101),(R (R Z6916 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3101 u108 108),Z7543,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z680,Z4700,Z680,Z680⟩,⟨Z1503,Z6018,Z1503,Z1503⟩,⟨(R u44 Z2452 44),(R Z7060 u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u56 Z3269 56)⟩,⟨⟨Z819,(R (R Z4818 u8 8) u72 72),Z819,Z819⟩,⟨Z1642,Z6526,Z1642,Z1642⟩,⟨(R u56 Z2658 56),(R (R Z7204 u10 10) u74 74),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1102 21),Z5091,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2100 121),Z6798,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z7405,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4292,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1382 91),Z5496,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2359,Z6944,Z2359,Z2359⟩,⟨(R u121 Z3150 121),Z7771,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z717,(R (R Z4755 u8 8) u72 72),Z717,Z717⟩,⟨Z1519,Z6098,Z1519,Z1519⟩,⟨Z2485,(R Z7090 u71 71),Z2485,Z2485⟩,Z3293⟩,⟨⟨Z894,(R (R Z4851 u8 8) u72 72),Z894,Z894⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6666,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2699 u120 120),(R (R Z7247 u10 10) u74 74),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4000 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5199,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2207,Z6871,Z2207,Z2207⟩,⟨(R u57 Z2950 57),Z7459,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z596,Z4468,Z596,Z596⟩,⟨(R u27 Z1402 27),Z5750,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z7008,Z2392,Z2392⟩,⟨Z3193,Z7807,Z3193,Z3193⟩⟩,⟨⟨Z754,(R (R Z4775 u8 8) u72 72),Z754,Z754⟩,⟨Z1543,(R (R Z6198 u10 10) u74 74),Z1543,Z1543⟩,⟨Z2563,(R Z7158 u71 71),Z2563,Z2563⟩,Z3321⟩,⟨⟨Z927,(R (R Z4874 u8 8) u72 72),Z927,Z927⟩,⟨Z1851,Z6717,Z1851,Z1851⟩,⟨(R u56 Z2768 56),(R (R Z7280 u10 10) u74 74),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3651⟩⟩,⟨⟨⟨Z181,(R (R Z4042 u8 8) u72 72),Z181,Z181⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5374 u36 36),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2236 44),(R Z6893 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2982 121),Z7483,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,(R Z4588 u36 36),Z647,Z647⟩,⟨(R u21 Z1455 21),Z5800,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2435,Z7033,Z2435,Z2435⟩,⟨Z3211,Z7841,Z3211,Z3211⟩⟩,⟨⟨Z787,(R (R Z4797 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1580 91),Z6276,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2623,(R (R Z7182 u10 10) u74 74),Z2623,Z2623⟩,Z3385⟩,⟨⟨(R u91 Z980 91),(R Z4927 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),(R Z6744 u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2811 56),Z7302,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5064,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z6777,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2870 56),Z7384,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z298,Z4162,Z298,Z298⟩,⟨Z1348,Z5443,Z1348,Z1348⟩,⟨Z2329,Z6924,Z2329,Z2329⟩,⟨(R u57 Z3106 57),Z7555,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z687,Z4724,Z687,Z687⟩,⟨Z1507,Z6038,Z1507,Z1507⟩,⟨Z2464,(R Z7071 u71 71),Z2464,Z2464⟩,(R u56 Z3273 56)⟩,⟨⟨Z826,(R (R Z4827 u8 8) u72 72),Z826,Z826⟩,⟨Z1651,Z6586,Z1651,Z1651⟩,⟨Z2675,(R (R Z7210 u10 10) u74 74),Z2675,Z2675⟩,Z3524⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3883,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u24 Z1106 24),Z5116,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2112,Z6833,Z2112,Z2112⟩,⟨(R u121 Z2937 121),Z7409,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4312,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),Z5596,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z6953,Z2367,Z2367⟩,⟨Z3173,Z7782,Z3173,Z3173⟩⟩,⟨⟨Z721,(R (R Z4759 u8 8) u72 72),Z721,Z721⟩,⟨Z1528,(R (R (R Z6104 u10 10) u71 71) u74 74),Z1528,Z1528⟩,⟨(R u57 Z2493 57),(R Z7124 u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3300⟩,⟨⟨Z910,(R (R Z4856 u8 8) u72 72),Z910,Z910⟩,⟨(R (R Z1786 u33 33) u36 36),Z6688,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7261 u10 10) u74 74),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4008 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z5252,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2217 u108 108),Z6876,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2954 57),Z7464,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4512,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),(R Z5758 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,Z7014,Z2406,Z2406⟩,⟨Z3197,Z7811,Z3197,Z3197⟩⟩,⟨⟨(R Z771 u71 71),(R (R Z4781 u8 8) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1547,(R (R Z6214 u10 10) u74 74),Z1547,Z1547⟩,⟨Z2578,(R Z7162 u71 71),Z2578,Z2578⟩,Z3351⟩,⟨⟨Z931,(R (R Z4884 u8 8) u72 72),Z931,Z931⟩,⟨(R (R Z1866 u98 98) u108 108),Z6725,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2788,(R (R Z7284 u10 10) u74 74),Z2788,Z2788⟩,Z3666⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4088,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5379 u36 36),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6900 u71 71),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7487,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z656,Z4612,Z656,Z656⟩,⟨Z1476,Z5851,Z1476,Z1476⟩,⟨Z2439,(R (R (R Z7038 u10 10) u71 71) u74 74),Z2439,Z2439⟩,⟨Z3246,Z7850,Z3246,Z3246⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4801 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),Z6318,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R (R Z7186 u10 10) u74 74),Z2632,Z2632⟩,Z3403⟩,⟨⟨(R u24 Z1001 24),Z4968,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1903 101),(R (R Z6750 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2845,Z7311,Z2845,Z2845⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,(R Z5014 u36 36),Z1019,Z1019⟩,⟨(R u101 Z1939 101),(R (R Z6759 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7362,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4126,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5387,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z6908 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7519,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z669,Z4662,Z669,Z669⟩,⟨(R Z1495 u85 85),Z5974,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2444,(R (R (R Z7047 u10 10) u71 71) u74 74),Z2444,Z2444⟩,Z3259⟩,⟨⟨Z806,(R (R Z4810 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1598 91),Z6378,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,(R (R Z7194 u10 10) u74 74),Z2646,Z2646⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z5077,Z1095,Z1095⟩,⟨(R (R Z2059 u72 72) u103 103),Z6785,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z7391,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨(R Z326 u5 5),Z4198,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1357 u74 74),(R Z5464 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2350 u38 38),Z6935,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3136 121),Z7564,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z701,(R (R (R Z4741 u8 8) u36 36) u72 72),Z701,Z701⟩,⟨Z1512,Z6068,Z1512,Z1512⟩,⟨Z2475,(R Z7078 u71 71),Z2475,Z2475⟩,(R u56 Z3278 56)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1657 u88 88),Z6614,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2687,(R (R Z7239 u10 10) u74 74),Z2687,Z2687⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z3984 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u24 Z1111 24),Z5146,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6857,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),Z7440,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4364,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z5661,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z6986,Z2378,Z2378⟩,⟨Z3181,Z7790,Z3181,Z3181⟩⟩,⟨⟨Z728,(R (R Z4766 u8 8) u72 72),Z728,Z728⟩,⟨Z1535,(R Z6154 u71 71),Z1535,Z1535⟩,⟨Z2537,(R Z7142 u71 71),Z2537,Z2537⟩,(R Z3311 u120 120)⟩,⟨⟨Z918,(R (R (R Z4862 u8 8) u36 36) u72 72),Z918,Z918⟩,⟨Z1801,Z6706,Z1801,Z1801⟩,⟨(R u101 Z2740 101),(R (R Z7267 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4020 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1164 21),Z5313,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2224 44),Z6882,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2975 121),Z7475,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z624,Z4536,Z624,Z624⟩,⟨(R u91 Z1426 91),(R Z5772 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,Z7025,Z2420,Z2420⟩,⟨Z3202,Z7834,Z3202,Z3202⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4786 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1552,(R (R Z6225 u10 10) u74 74),Z1552,Z1552⟩,⟨(R Z2591 u98 98),(R Z7171 u71 71),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3373⟩,⟨⟨Z936,(R (R Z4901 u8 8) u72 72),Z936,Z936⟩,⟨(R u37 Z1880 37),Z6730,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2800 u120 120),(R (R Z7289 u10 10) u74 74),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1031,Z5023,Z1031,Z1031⟩,⟨(R u37 Z1960 37),(R (R Z6763 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2862 56),Z7371,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4140,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5400,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z6913 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3096,Z7536,Z3096,Z3096⟩⟩,⟨⟨Z674,Z4684,Z674,Z674⟩,⟨Z1500,Z6010,Z1500,Z1500⟩,⟨Z2449,(R (R (R Z7051 u10 10) u71 71) u74 74),Z2449,Z2449⟩,Z3265⟩,⟨⟨Z813,(R (R Z4815 u8 8) u72 72),Z813,Z813⟩,⟨(R u24 Z1626 24),Z6398,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2651,(R (R Z7199 u10 10) u74 74),Z2651,Z2651⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5085,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R Z2086 u33 33),Z6790,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2929 57),Z7400,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4220,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),Z5474,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z6941,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3143 121),Z7701,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z711,(R (R Z4752 u8 8) u72 72),Z711,Z711⟩,⟨Z1516,Z6086,Z1516,Z1516⟩,⟨(R Z2482 u108 108),(R Z7086 u71 71),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R u56 Z3282 56)⟩,⟨⟨(R Z878 u85 85),(R (R Z4847 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6654,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2694 u120 120),(R (R Z7244 u10 10) u74 74),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3992 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1139,Z5180,Z1139,Z1139⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6862,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2947 57),Z7456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4436,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1397 27),Z5735,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,Z7004,Z2382,Z2382⟩,⟨Z3187,Z7804,Z3187,Z3187⟩⟩,⟨⟨Z739,(R (R Z4770 u8 8) u72 72),Z739,Z739⟩,⟨Z1539,(R (R Z6174 u10 10) u74 74),Z1539,Z1539⟩,⟨(R u34 Z2557 34),(R Z7148 u71 71),(R u34 Z2557 34),(R u34 Z2557 34)⟩,(R Z3316 u120 120)⟩,⟨⟨Z924,(R (R Z4868 u8 8) u72 72),Z924,Z924⟩,⟨(R Z1814 u103 103),(R (R Z6714 u10 10) u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2758,(R (R Z7271 u10 10) u74 74),Z2758,Z2758⟩,Z3644⟩⟩,⟨⟨⟨Z175,(R (R Z4032 u8 8) u72 72),Z175,Z175⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z5354,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2230 44),(R Z6887 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2979 121),Z7479,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4548,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),Z5789,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2432 u103 103),Z7030,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3207,Z7838,Z3207,Z3207⟩⟩,⟨⟨Z781,(R (R Z4792 u8 8) u72 72),Z781,Z781⟩,⟨(R u27 Z1566 27),(R (R Z6231 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,(R (R Z7177 u10 10) u74 74),Z2600,Z2600⟩,Z3380⟩,⟨⟨(R u91 Z971 91),Z4910,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),(R Z6739 u71 71),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2804,Z7296,Z2804,Z2804⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),Z5039,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1970 37),Z6774,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7375,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R Z295 u72 72),Z4156,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1330 u10 10),Z5431,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2320 101),Z6917,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3102 u108 108),Z7544,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z681,Z4704,Z681,Z681⟩,⟨Z1504,Z6022,Z1504,Z1504⟩,⟨(R u44 Z2453 44),(R Z7064 u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3270⟩,⟨⟨Z822,(R (R Z4819 u8 8) u72 72),Z822,Z822⟩,⟨Z1644,Z6570,Z1644,Z1644⟩,⟨(R u56 Z2660 56),(R (R Z7206 u10 10) u74 74),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1103 21),Z5095,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2102 121),Z6800,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),Z7406,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4296,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z5523,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,Z6945,Z2361,Z2361⟩,⟨Z3155,Z7772,Z3155,Z3155⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4756 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1520,(R (R (R Z6101 u10 10) u71 71) u74 74),Z1520,Z1520⟩,⟨(R Z2486 u108 108),(R Z7092 u71 71),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3294⟩,⟨⟨Z898,(R (R Z4852 u8 8) u72 72),Z898,Z898⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6670,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2700,(R (R Z7257 u10 10) u74 74),Z2700,Z2700⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4002 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5201,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2209,Z6872,Z2209,Z2209⟩,⟨(R u57 Z2951 57),Z7460,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z608,Z4470,Z608,Z608⟩,⟨(R u27 Z1403 27),Z5751,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,Z7010,Z2401,Z2401⟩,⟨Z3194,Z7808,Z3194,Z3194⟩⟩,⟨⟨Z757,(R (R Z4776 u8 8) u72 72),Z757,Z757⟩,⟨Z1544,(R (R Z6202 u10 10) u74 74),Z1544,Z1544⟩,⟨Z2568,(R Z7159 u71 71),Z2568,Z2568⟩,Z3322⟩,⟨⟨Z928,(R (R Z4876 u8 8) u72 72),Z928,Z928⟩,⟨Z1854,Z6720,Z1854,Z1854⟩,⟨Z2771,(R (R Z7281 u10 10) u74 74),Z2771,Z2771⟩,Z3661⟩⟩,⟨⟨⟨Z182,(R (R Z4044 u8 8) u72 72),Z182,Z182⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5375 u36 36),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u44 Z2239 44),(R Z6895 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2998,Z7484,Z2998,Z2998⟩⟩,⟨⟨Z648,Z4592,Z648,Z648⟩,⟨(R u21 Z1461 21),Z5815,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u44 Z2436 44),Z7034,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3233,Z7844,Z3233,Z3233⟩⟩,⟨⟨Z789,(R (R Z4798 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1584 91),Z6286,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2626,(R (R Z7183 u10 10) u74 74),Z2626,Z2626⟩,Z3386⟩,⟨⟨(R u91 Z982 91),Z4930,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1899 101),(R Z6745 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2813 56),Z7303,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5065,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z6778,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7385,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4164,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1351,Z5447,Z1351,Z1351⟩,⟨Z2341,Z6926,Z2341,Z2341⟩,⟨(R u57 Z3110 57),Z7556,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z691,Z4726,Z691,Z691⟩,⟨Z1508,Z6040,Z1508,Z1508⟩,⟨Z2465,(R Z7073 u71 71),Z2465,Z2465⟩,Z3274⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1653 u88 88),Z6590,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2676,(R (R Z7211 u10 10) u74 74),Z2676,Z2676⟩,Z3525⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z3976 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u24 Z1107 24),Z5125,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2117,Z6835,Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z7410,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4322,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z5606,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,Z6954,Z2369,Z2369⟩,⟨Z3174,Z7783,Z3174,Z3174⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4760 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1529,(R Z6110 u71 71),Z1529,Z1529⟩,⟨(R u57 Z2499 57),(R Z7137 u71 71),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3302⟩,⟨⟨Z911,(R (R Z4857 u8 8) u72 72),Z911,Z911⟩,⟨(R (R Z1787 u33 33) u36 36),Z6690,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u101 Z2729 101),(R (R Z7262 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5261,Z1148,Z1148⟩,⟨(R Z2219 u108 108),Z6877,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),Z7465,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4516 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),(R Z5761 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2409,Z7015,Z2409,Z2409⟩,⟨Z3198,Z7813,Z3198,Z3198⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4782 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1548,(R (R Z6218 u10 10) u74 74),Z1548,Z1548⟩,⟨Z2580,(R Z7163 u71 71),Z2580,Z2580⟩,Z3352⟩,⟨⟨Z932,(R (R Z4886 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1867 u98 98),Z6726,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2796,(R (R Z7285 u10 10) u74 74),Z2796,Z2796⟩,Z3668⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4096,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5380 u36 36),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6901 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7488,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z657,Z4614,Z657,Z657⟩,⟨Z1477,Z5954,Z1477,Z1477⟩,⟨(R u44 Z2440 44),(R (R (R Z7039 u10 10) u71 71) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3247,Z7851,Z3247,Z3247⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4802 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1591 91),Z6326,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R (R Z7187 u10 10) u74 74),Z2639,Z2639⟩,Z3441⟩,⟨⟨(R u24 Z1002 24),(R Z4981 u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z6753 u10 10) u74 74),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2847,Z7312,Z2847,Z2847⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,(R Z5018 u36 36),Z1025,Z1025⟩,⟨(R u101 Z1940 101),(R (R Z6760 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7364,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4128,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5390,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),(R (R Z6909 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3069 44),Z7531,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z670,Z4664,Z670,Z670⟩,⟨Z1496,Z5986,Z1496,Z1496⟩,⟨(R u44 Z2446 44),(R (R (R Z7048 u10 10) u71 71) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3260⟩,⟨⟨Z807,(R (R Z4811 u8 8) u72 72),Z807,Z807⟩,⟨Z1606,Z6386,Z1606,Z1606⟩,⟨Z2647,(R (R Z7196 u10 10) u74 74),Z2647,Z2647⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R Z5078 u36 36),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6787,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7392,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨Z406,Z4204,Z406,Z406⟩,⟨(R Z1358 u74 74),(R Z5465 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2351 u38 38),Z6937,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3137 121),Z7565,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z705,(R (R Z4742 u8 8) u72 72),Z705,Z705⟩,⟨Z1513,Z6070,Z1513,Z1513⟩,⟨Z2476,(R Z7080 u71 71),Z2476,Z2476⟩,(R u56 Z3279 56)⟩,⟨⟨(R u65 Z859 65),(R (R Z4840 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1658 u88 88),Z6618,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2688,(R (R Z7240 u10 10) u74 74),Z2688,Z2688⟩,Z3568⟩⟩,⟨⟨⟨Z88,(R (R Z3986 u8 8) u72 72),Z88,Z88⟩,⟨Z1112,Z5175,Z1112,Z1112⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6858,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2944 121),Z7442,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4382 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,Z5677,Z1394,Z1394⟩,⟨Z2379,Z6988,Z2379,Z2379⟩,⟨Z3182,Z7793,Z3182,Z3182⟩⟩,⟨⟨Z729,(R (R Z4767 u8 8) u72 72),Z729,Z729⟩,⟨Z1536,(R Z6158 u71 71),Z1536,Z1536⟩,⟨Z2541,(R Z7144 u71 71),Z2541,Z2541⟩,(R Z3312 u120 120)⟩,⟨⟨Z920,(R (R (R Z4865 u8 8) u36 36) u72 72),Z920,Z920⟩,⟨Z1811,Z6710,Z1811,Z1811⟩,⟨(R Z2748 u85 85),(R (R Z7268 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4022 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z5330 u36 36),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2226 44),Z6883,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2976 121),Z7476,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z637,Z4542,Z637,Z637⟩,⟨(R u91 Z1427 91),(R Z5773 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z7026,Z2427,Z2427⟩,⟨Z3203,Z7835,Z3203,Z3203⟩⟩,⟨⟨Z777,(R (R Z4787 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1554 27),(R (R Z6226 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2592 u98 98),(R Z7172 u71 71),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3375⟩,⟨⟨(R u27 Z945 27),(R (R Z4902 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R (R (R Z6731 u10 10) u71 71) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2801 u120 120),(R (R Z7290 u10 10) u74 74),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3792,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1035,Z5026,Z1035,Z1035⟩,⟨(R u37 Z1961 37),Z6768,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u24 Z2863 24) 56),Z7372,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4142,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5420,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z6914 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3099 u108 108),Z7540,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z675,Z4688,Z675,Z675⟩,⟨Z1501,Z6014,Z1501,Z1501⟩,⟨Z2450,(R (R (R Z7052 u10 10) u71 71) u74 74),Z2450,Z2450⟩,(R u56 Z3266 56)⟩,⟨⟨Z815,(R (R (R Z4816 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨Z1629,Z6498,Z1629,Z1629⟩,⟨(R u56 Z2652 56),(R (R Z7200 u10 10) u74 74),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1100 21),Z5089,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u121 Z2093 121),Z6792,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),Z7402,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4252,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),Z5475,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,Z6942,Z2356,Z2356⟩,⟨(R u121 Z3144 121),Z7719,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z712,(R (R Z4753 u8 8) u72 72),Z712,Z712⟩,⟨Z1517,Z6090,Z1517,Z1517⟩,⟨(R Z2483 u108 108),(R Z7087 u71 71),(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R u56 Z3284 56)⟩,⟨⟨Z883,(R (R (R Z4849 u8 8) u36 36) u72 72),Z883,Z883⟩,⟨(R u34 Z1732 34),Z6658,(R u34 Z1732 34),(R u34 Z1732 34)⟩,⟨(R Z2695 u120 120),(R (R Z7245 u10 10) u74 74),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3996 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z5190,Z1140,Z1140⟩,⟨Z2170,Z6869,Z2170,Z2170⟩,⟨(R u57 Z2948 57),Z7457,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4460,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1398 27),Z5736,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z7005,Z2388,Z2388⟩,⟨Z3188,Z7805,Z3188,Z3188⟩⟩,⟨⟨Z751,(R (R Z4773 u8 8) u72 72),Z751,Z751⟩,⟨Z1540,(R (R Z6178 u10 10) u74 74),Z1540,Z1540⟩,⟨(R u34 Z2558 34),(R Z7150 u71 71),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3317⟩,⟨⟨Z925,(R (R Z4869 u8 8) u72 72),Z925,Z925⟩,⟨(R Z1817 u103 103),Z6715,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2764 56),(R (R Z7278 u10 10) u74 74),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3645⟩⟩,⟨⟨⟨Z176,(R (R Z4038 u8 8) u72 72),Z176,Z176⟩,⟨(R u24 Z1202 24),(R Z5363 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2233 44),(R Z6890 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2980 121),Z7480,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4550,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1446,Z5793,Z1446,Z1446⟩,⟨(R Z2433 u103 103),Z7031,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3208,Z7839,Z3208,Z3208⟩⟩,⟨⟨Z783,(R (R Z4793 u8 8) u72 72),Z783,Z783⟩,⟨(R u27 Z1571 27),Z6262,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2616,(R (R Z7179 u10 10) u74 74),Z2616,Z2616⟩,Z3382⟩,⟨⟨(R u91 Z977 91),Z4914,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R Z6740 u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2805 u120 120),Z7299,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),Z5061,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1971 37),Z6775,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u24 Z2868 24) 56),Z7376,(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4158,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1331 u10 10),Z5432,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2322 101),Z6921,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3103 u108 108),Z7552,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z685,Z4708,Z685,Z685⟩,⟨Z1505,Z6026,Z1505,Z1505⟩,⟨Z2455,(R Z7065 u71 71),Z2455,Z2455⟩,Z3271⟩,⟨⟨(R Z824 u72 72),(R (R Z4823 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1645,Z6578,Z1645,Z1645⟩,⟨Z2662,(R (R Z7207 u10 10) u74 74),Z2662,Z2662⟩,Z3519⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3881,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u21 Z1104 21),Z5104,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2106 121),Z6803,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z7407,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4304,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),(R Z5532 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2365,Z6950,Z2365,Z2365⟩,⟨Z3158,Z7773,Z3158,Z3158⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4757 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1524,(R (R (R Z6102 u10 10) u71 71) u74 74),Z1524,Z1524⟩,⟨(R Z2487 u108 108),(R Z7094 u71 71),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3296⟩,⟨⟨Z901,(R (R Z4853 u8 8) u72 72),Z901,Z901⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6674,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7259 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4004 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5210,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2211,Z6873,Z2211,Z2211⟩,⟨(R u57 Z2952 57),Z7462,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4474 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1404 27),(R Z5754 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,Z7011,Z2403,Z2403⟩,⟨Z3195,Z7809,Z3195,Z3195⟩⟩,⟨⟨Z760,(R (R Z4777 u8 8) u72 72),Z760,Z760⟩,⟨Z1545,(R (R Z6203 u10 10) u74 74),Z1545,Z1545⟩,⟨Z2571,(R Z7160 u71 71),Z2571,Z2571⟩,Z3326⟩,⟨⟨Z929,(R (R Z4882 u8 8) u72 72),Z929,Z929⟩,⟨Z1863,Z6722,Z1863,Z1863⟩,⟨Z2784,(R (R Z7282 u10 10) u74 74),Z2784,Z2784⟩,Z3663⟩⟩,⟨⟨⟨Z187,(R (R Z4048 u8 8) u72 72),Z187,Z187⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5376 u36 36),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2242 44),(R Z6896 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7485,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z650,Z4596,Z650,Z650⟩,⟨(R u21 Z1467 21),Z5820,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2437,Z7035,Z2437,Z2437⟩,⟨Z3239,Z7845,Z3239,Z3239⟩⟩,⟨⟨Z796,(R (R Z4799 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1585 91),Z6294,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2627,(R (R Z7184 u10 10) u74 74),Z2627,Z2627⟩,Z3388⟩,⟨⟨Z989,Z4941,Z989,Z989⟩,⟨(R u101 Z1901 101),(R (R Z6748 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2815 56),Z7304,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5066,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2011,Z6779,Z2011,Z2011⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7387,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4178,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1354 u74 74),Z5452,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2342,Z6927,Z2342,Z2342⟩,⟨(R u57 Z3112 57),Z7558,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z696 u10 10),Z4730,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1509,Z6046,Z1509,Z1509⟩,⟨Z2469,(R Z7074 u71 71),Z2469,Z2469⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z828 u72 72),(R (R Z4831 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1654 u88 88),Z6598,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2681,(R (R Z7212 u10 10) u74 74),Z2681,Z2681⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3978 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1108 24),Z5127,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6850,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2940 121),Z7435,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4342,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),(R Z5608 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2374,Z6955,Z2374,Z2374⟩,⟨Z3178,Z7784,Z3178,Z3178⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4761 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1530,(R Z6126 u71 71),Z1530,Z1530⟩,⟨(R u121 Z2516 121),(R Z7139 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨Z913,(R (R Z4858 u8 8) u72 72),Z913,Z913⟩,⟨(R (R Z1788 u33 33) u36 36),Z6698,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u101 Z2732 101),(R (R Z7263 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5268 u36 36),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2220 u108 108),Z6878,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2956 57),Z7466,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4518,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),(R Z5765 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,Z7022,Z2411,Z2411⟩,⟨Z3199,Z7814,Z3199,Z3199⟩⟩,⟨⟨Z773,(R (R Z4783 u8 8) u72 72),Z773,Z773⟩,⟨Z1549,(R (R Z6219 u10 10) u74 74),Z1549,Z1549⟩,⟨Z2585,(R Z7165 u71 71),Z2585,Z2585⟩,Z3353⟩,⟨⟨Z933,(R (R Z4887 u8 8) u72 72),Z933,Z933⟩,⟨(R (R Z1868 u98 98) u108 108),Z6727,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2797,(R (R Z7286 u10 10) u74 74),Z2797,Z2797⟩,Z3670⟩⟩,⟨⟨⟨Z191,Z4112,Z191,Z191⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5381 u36 36),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2276,(R (R Z6902 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7513,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z665,Z4616,Z665,Z665⟩,⟨Z1483,(R (R Z5962 u10 10) u74 74),Z1483,Z1483⟩,⟨(R u44 Z2441 44),(R (R (R Z7042 u10 10) u71 71) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3251,Z7852,Z3251,Z3251⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1592 91),Z6332,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2641,(R (R Z7188 u10 10) u74 74),Z2641,Z2641⟩,Z3443⟩,⟨⟨Z1005,Z5005,Z1005,Z1005⟩,⟨(R u101 Z1933 101),(R (R Z6755 u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2850,Z7315,Z2850,Z2850⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z5021,Z1029,Z1029⟩,⟨(R u101 Z1941 101),(R (R Z6761 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2858 u103 103),Z7366,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z247,Z4130,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5394,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6911 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3074,Z7533,Z3074,Z3074⟩⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R Z1498 u85 85),Z5994,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2447 44),(R (R (R Z7049 u10 10) u71 71) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3263⟩,⟨⟨Z809,(R (R Z4813 u8 8) u72 72),Z809,Z809⟩,⟨(R u24 Z1620 24),Z6390,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u56 Z2648 56),(R (R Z7197 u10 10) u74 74),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5081,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z6788,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7394,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R u1 Z424 1),Z4210,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1377 27),(R Z5466 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z6938,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3138 121),Z7566,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z706,(R (R Z4744 u8 8) u72 72),Z706,Z706⟩,⟨Z1514,Z6078,Z1514,Z1514⟩,⟨Z2477,(R Z7081 u71 71),Z2477,Z2477⟩,Z3280⟩,⟨⟨(R u65 Z866 65),(R (R Z4842 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6622,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2689,(R (R Z7242 u10 10) u74 74),Z2689,Z2689⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3988 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z5176,Z1114,Z1114⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6859,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2945 121),Z7453,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z560,Z4422,Z560,Z560⟩,⟨(R u27 Z1395 27),(R Z5708 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2380,Z7001,Z2380,Z2380⟩,⟨Z3184,Z7795,Z3184,Z3184⟩⟩,⟨⟨Z732,(R (R Z4768 u8 8) u72 72),Z732,Z732⟩,⟨Z1537,(R Z6162 u71 71),Z1537,Z1537⟩,⟨(R u34 Z2547 34),(R Z7146 u71 71),(R u34 Z2547 34),(R u34 Z2547 34)⟩,(R Z3314 u120 120)⟩,⟨⟨Z921,(R (R (R Z4866 u8 8) u36 36) u72 72),Z921,Z921⟩,⟨(R Z1812 u103 103),Z6712,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2753,(R (R Z7269 u10 10) u74 74),Z2753,Z2753⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4024 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5342 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2227 44),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2977 121),Z7477,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4544,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),(R Z5776 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2429 u103 103),Z7027,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3204,Z7836,Z3204,Z3204⟩⟩,⟨⟨Z778,(R (R Z4788 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1560 27),(R (R Z6229 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2593 u98 98),(R (R Z7173 u10 10) u74 74),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3376⟩,⟨⟨(R u27 Z954 27),(R (R Z4903 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z6734 u71 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R Z2802 u120 120),(R (R Z7291 u10 10) u74 74),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),Z5029,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1962 37),Z6771,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2864 56),Z7373,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4146,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1318,(R Z5421 u36 36),Z1318,Z1318⟩,⟨(R u101 Z2316 101),(R (R Z6915 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3100,Z7541,Z3100,Z3100⟩⟩,⟨⟨Z679,Z4692,Z679,Z679⟩,⟨Z1502,Z6016,Z1502,Z1502⟩,⟨Z2451,(R Z7053 u71 71),Z2451,Z2451⟩,Z3268⟩,⟨⟨Z816,(R (R Z4817 u8 8) u72 72),Z816,Z816⟩,⟨Z1635,Z6522,Z1635,Z1635⟩,⟨(R u56 Z2654 56),(R (R Z7201 u10 10) u74 74),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u21 Z1101 21),Z5090,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2096 121),Z6797,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),Z7403,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4272,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),Z5488,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,Z6943,Z2358,Z2358⟩,⟨(R u121 Z3149 121),Z7770,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z713,(R (R Z4754 u8 8) u72 72),Z713,Z713⟩,⟨Z1518,Z6094,Z1518,Z1518⟩,⟨(R Z2484 u108 108),(R Z7089 u71 71),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3291⟩,⟨⟨Z887,(R (R Z4850 u8 8) u72 72),Z887,Z887⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6663,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2696 u120 120),(R (R Z7246 u10 10) u74 74),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3998 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,Z5196,Z1141,Z1141⟩,⟨(R u44 Z2175 44),Z6870,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2949 57),Z7458,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u44 Z585 44),Z4464,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1401 27),Z5737,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,Z7006,Z2389,Z2389⟩,⟨Z3192,Z7806,Z3192,Z3192⟩⟩,⟨⟨Z753,(R (R (R Z4774 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨Z1541,(R (R Z6190 u10 10) u74 74),Z1541,Z1541⟩,⟨(R u34 Z2560 34),(R Z7151 u71 71),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3319⟩,⟨⟨Z926,(R (R Z4870 u8 8) u72 72),Z926,Z926⟩,⟨Z1850,Z6716,Z1850,Z1850⟩,⟨(R u56 Z2766 56),(R (R Z7279 u10 10) u74 74),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3647⟩⟩,⟨⟨⟨Z177,(R (R Z4040 u8 8) u72 72),Z177,Z177⟩,⟨(R u24 Z1203 24),(R Z5373 u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2235 44),(R Z6892 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2981 121),Z7482,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4584 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1447,Z5799,Z1447,Z1447⟩,⟨(R Z2434 u103 103),Z7032,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3210,Z7840,Z3210,Z3210⟩⟩,⟨⟨Z784,(R (R Z4796 u8 8) u72 72),Z784,Z784⟩,⟨(R u27 Z1572 27),Z6270,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2621,(R (R Z7180 u10 10) u74 74),Z2621,Z2621⟩,Z3384⟩,⟨⟨(R u91 Z979 91),Z4918,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1893 101),(R Z6743 u71 71),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2806,Z7301,Z2806,Z2806⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u88 88),Z5062,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1972 37),Z6776,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7383,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4160,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1344,Z5441,Z1344,Z1344⟩,⟨Z2325,Z6923,Z2325,Z2325⟩,⟨Z3105,Z7554,Z3105,Z3105⟩⟩,⟨⟨Z686,Z4722,Z686,Z686⟩,⟨Z1506,(R (R Z6034 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2463,(R Z7068 u71 71),Z2463,Z2463⟩,(R u56 Z3272 56)⟩,⟨⟨(R Z825 u72 72),(R (R Z4826 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1648,Z6582,Z1648,Z1648⟩,⟨(R u56 Z2665 56),(R (R Z7209 u10 10) u74 74),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1105 21),Z5115,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2109 121),Z6830,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),Z7408,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4308,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),Z5587,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2366,Z6951,Z2366,Z2366⟩,⟨Z3172,Z7775,Z3172,Z3172⟩⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1527,(R (R (R Z6103 u10 10) u71 71) u74 74),Z1527,Z1527⟩,⟨(R u57 Z2490 57),(R Z7119 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3297⟩,⟨⟨Z906,(R (R Z4854 u8 8) u72 72),Z906,Z906⟩,⟨Z1765,Z6682,Z1765,Z1765⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7260 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4006 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5247,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2214,Z6874,Z2214,Z2214⟩,⟨(R u57 Z2953 57),Z7463,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4506,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1420,(R Z5755 u36 36),Z1420,Z1420⟩,⟨Z2404,Z7012,Z2404,Z2404⟩,⟨Z3196,Z7810,Z3196,Z3196⟩⟩,⟨⟨Z763,(R (R Z4778 u8 8) u72 72),Z763,Z763⟩,⟨Z1546,(R (R Z6210 u10 10) u74 74),Z1546,Z1546⟩,⟨Z2574,(R Z7161 u71 71),Z2574,Z2574⟩,Z3339⟩,⟨⟨Z930,(R (R Z4883 u8 8) u72 72),Z930,Z930⟩,⟨(R (R Z1865 u98 98) u108 108),Z6723,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2786,(R (R Z7283 u10 10) u74 74),Z2786,Z2786⟩,Z3665⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4052,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1212 24),(R Z5377 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6897 u71 71),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7486,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z651,Z4610,Z651,Z651⟩,⟨Z1470,Z5850,Z1470,Z1470⟩,⟨Z2438,(R (R (R Z7037 u10 10) u71 71) u74 74),Z2438,Z2438⟩,⟨Z3245,Z7848,Z3245,Z3245⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4800 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1586 91),Z6314,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2630,(R (R Z7185 u10 10) u74 74),Z2630,Z2630⟩,Z3390⟩,⟨⟨(R u24 Z995 24),Z4945,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1902 101),(R (R Z6749 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2843,Z7309,Z2843,Z2843⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5070,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6782,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7388,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4180,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1355,(R Z5454 u36 36),Z1355,Z1355⟩,⟨Z2345,Z6928,Z2345,Z2345⟩,⟨(R u57 Z3118 57),Z7559,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z699,(R (R Z4734 u8 8) u72 72),Z699,Z699⟩,⟨Z1510,Z6058,Z1510,Z1510⟩,⟨Z2470,(R Z7076 u71 71),Z2470,Z2470⟩,Z3276⟩,⟨⟨(R Z829 u72 72),(R (R Z4836 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1655,Z6606,Z1655,Z1655⟩,⟨Z2682,(R (R Z7213 u10 10) u74 74),Z2682,Z2682⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3980 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1109 24),Z5136,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6853,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2941 121),Z7438,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4344,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z5610 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2376,Z6956,Z2376,Z2376⟩,⟨Z3179,Z7785,Z3179,Z3179⟩⟩,⟨⟨Z724,(R (R Z4762 u8 8) u72 72),Z724,Z724⟩,⟨Z1533,(R Z6134 u71 71),Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R Z7140 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3306⟩,⟨⟨Z914,(R (R (R Z4859 u8 8) u36 36) u72 72),Z914,Z914⟩,⟨(R Z1791 u33 33),Z6700,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u101 Z2734 101),(R (R Z7264 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R (R Z4014 u8 8) u72 72),Z141,Z141⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5282,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2221 u108 108),Z6880,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),Z7467,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z618,Z4526,Z618,Z618⟩,⟨(R u91 Z1424 91),(R Z5768 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,Z7023,Z2414,Z2414⟩,⟨Z3200,Z7817,Z3200,Z3200⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4784 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1550,(R (R Z6222 u10 10) u74 74),Z1550,Z1550⟩,⟨(R Z2588 u98 98),(R Z7168 u71 71),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3359⟩,⟨⟨Z934,(R (R Z4888 u8 8) u72 72),Z934,Z934⟩,⟨(R (R Z1870 u98 98) u108 108),Z6728,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2798,(R (R Z7287 u10 10) u74 74),Z2798,Z2798⟩,Z3689⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4122,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5382,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u37 Z2278 37),(R (R Z6903 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7516,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z666,Z4618,Z666,Z666⟩,⟨Z1489,Z5966,Z1489,Z1489⟩,⟨(R u44 Z2442 44),(R (R (R Z7044 u10 10) u71 71) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3252⟩,⟨⟨(R Z803 u8 8),(R (R Z4804 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z6338,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2642,(R (R Z7191 u10 10) u74 74),Z2642,Z2642⟩,Z3445⟩,⟨⟨(R u24 Z1008 24),(R Z5012 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1934 101),(R (R Z6756 u10 10) u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7347,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29752 ok29752)
