import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s25775 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644595832) (lf 155655) (lf 155655)) (node (lf 483379) (lf 1117019164847833190) (lf 483379) (lf 483379)) (node (lf 139103322218715) (lf 693631310173945868) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 9445804910420125663264) (lf 2072701) (lf 2072701))) (node (node (lf 1216014783430647814) (lf 138551888470140) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 33539064504349) (lf 1112503466565697548) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345375905) (lf 8117504218126684389388) (lf 141302345375905) (lf 141302345375905)) (lf 70926084087873)) (node (node (lf 846764701413228684) (lf 139650862661696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1468229558850871302) (lf 1071955127940530202) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136904835899593) (lf 1153030364848504846) (lf 136904835899593) (lf 136904835899593)) (lf 3195179)) (node (node (lf 15369314469) (lf 900825489059872796) (lf 15369314469) (lf 15369314469)) (node (lf 5704933395) (lf 846751500762988552) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 130855843250256) (lf 2007219) (lf 2007219)) (lf 3457381))) (node (node (node (lf 1335443) (lf 109961632899100) (lf 1335443) (lf 1335443)) (node (lf 417831) (lf 1135023662652325972) (lf 417831) (lf 417831)) (node (lf 69825498701915) (lf 108861046964236) (lf 69825498701915) (lf 69825498701915)) (node (lf 139105067180253) (lf 9445732855025110859812) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429708439) (lf 1135032463510175844) (lf 14429708439) (lf 14429708439)) (node (lf 9298023808194401697948) (lf 1153057303689166860) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971941) (lf 9445777877827245113356) (lf 59930430971941) (lf 59930430971941)) (lf 1157564759124410560)) (node (node (lf 105014166282395) (lf 15435956326) (lf 105014166282395) (lf 105014166282395)) (node (lf 127556839325832) (lf 1071955128611618852) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726115) (lf 90170288537626) (lf 15906726115) (lf 15906726115)) (lf 3309885)) (node (node (lf 57727112224777) (lf 8412670153098246389800) (lf 57727112224777) (lf 57727112224777)) (node (lf 134155184283858) (lf 127552476479496) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566549) (lf 6936696432321592819738) (lf 8389566549) (lf 8389566549)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 1026927928699289640) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361316282518) (lf 9372081032898448162936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008928926708973726) (lf 8707556834106585333772) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023726655) (lf 8191345275000580702288) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 50029859659795) (lf 10201464856) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819226783) (lf 127555362160654) (lf 12819226783) (lf 12819226783)) (node (lf 61029808365639) (lf 738675003700232206) (lf 61029808365639) (lf 61029808365639)) (lf 3178765)) (node (node (lf 35736342732825) (lf 8412580072309605793816) (lf 35736342732825) (lf 35736342732825)) (node (lf 14832771277) (lf 1044956066809086003) (lf 14832771277) (lf 14832771277)) (node (lf 1135037413930598604) (lf 127554087092256) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3293511)) (node (node (lf 163831125229602) (lf 864790092018352180) (lf 163831125229602) (lf 163831125229602)) (node (lf 6510272537) (lf 8781370829800298774536) (lf 6510272537) (lf 6510272537)) (node (lf 974951) (lf 8191345245313766752282) (lf 974951) (lf 974951)) (lf 3416479))) (node (node (node (lf 756688309476966532) (lf 109963646165050) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16711622809) (lf 12013633548) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 8191093036038052151308) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105473) (lf 8781713150650979549278) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477275) (lf 136350717116456) (lf 33537319477275) (lf 33537319477275)) (node (lf 17248559293) (lf 16577593424) (lf 17248559293) (lf 17248559293)) (node (lf 66527500755045) (lf 891802890870751246) (lf 66527500755045) (lf 66527500755045)) (lf 3293467)) (node (node (lf 1008911880453079196) (lf 9371909843336049639448) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1712209) (lf 76974940848136) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 122058407919676) (lf 62129856946257) (lf 62129856946257)) (lf 3440987)) (node (node (lf 3154436111) (lf 954868681635692608) (lf 3154436111) (lf 3154436111)) (node (lf 14967087323) (lf 8191291192222633558024) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315186360) (lf 8117414157129253093408) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 13087653934)))) (node (node (node (node (lf 1106053) (lf 878287699444989976) (lf 1106053) (lf 1106053)) (node (lf 1532083) (lf 8412679184486756958292) (lf 1532083) (lf 1532083)) (node (lf 123709890928797) (lf 891789696731037708) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889558125) (lf 8560181053094384680996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10403111059) (lf 116557561593940) (lf 10403111059) (lf 10403111059)) (node (lf 68723839311901) (lf 999897532962947084) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214430625952) (lf 9445669791436188024844) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 116061638510494949099438144)) (node (node (lf 990895282853224588) (lf 1638512) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1035945575462789314) (lf 936847139521822752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129425576) (lf 999920069864292366) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440943)) (node (node (lf 1368103) (lf 1135017067730141212) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 999873890375286792) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 129757136912476) (lf 2056403) (lf 2056403)) (lf 3539303))) (node (node (node (lf 9463472261) (lf 963877533110681628) (lf 9463472261) (lf 9463472261)) (node (lf 1564857) (lf 9150593984532266614870) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 127552744914956) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653533) (lf 8117459208518689669180) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677910025) (lf 1135033563021803622) (lf 1677910025) (lf 1677910025)) (node (lf 8523358271) (lf 2023438) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280612) (lf 10334978062) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162371)) (node (node (lf 855771900802187414) (lf 17046683760) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 876635) (lf 936857582130823238) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 120956614574106) (lf 1941613) (lf 1941613)) (lf 3522881)) (node (node (lf 10920940896786378440712) (lf 1026913081534218280) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6376054855) (lf 7305604282303086018568) (lf 6376054855) (lf 6376054855)) (node (lf 16980582645) (lf 6936714446720102334490) (lf 16980582645) (lf 16980582645)) (lf 3473779))) (node (node (node (lf 13356032135) (lf 1135014319756378152) (lf 13356032135) (lf 13356032135)) (node (lf 3825639449) (lf 135798812950536) (lf 3825639449) (lf 3825639449)) (node (lf 6510338141) (lf 7305631306099873546252) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985967) (lf 8560289163674697580624) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10404368998033204142098) (lf 116558702215196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222010401) (lf 140749501890574) (lf 35738222010401) (lf 35738222010401)) (node (lf 131407277777095) (lf 1044919782924828686) (lf 131407277777095) (lf 131407277777095)) (lf 3293453)) (node (node (lf 10625756967207516225560) (lf 109961364242456) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14832738445) (lf 1044957167327445086) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 103365099356196) (lf 69826572574767) (lf 69826572574767)) (lf 3244363)) (node (node (lf 1342130966965370914) (lf 9298167918430513791028) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8120868889) (lf 8707601867903835865096) (lf 8120868889) (lf 8120868889)) (node (lf 2023655) (lf 8781650062872800903194) (lf 2023655) (lf 2023655)) (lf 3383707))) (node (node (node (lf 900812294652502150) (lf 1144021520219095098) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8254890043) (lf 720652909616037900) (lf 8254890043) (lf 8254890043)) (node (lf 6510223393) (lf 9445471633052583362572) (lf 6510223393) (lf 6510223393)) (lf 70927023841345)) (node (node (lf 51131384569883) (lf 105565196386356) (lf 51131384569883) (lf 51131384569883)) (node (lf 17248559265) (lf 15570722920) (lf 17248559265) (lf 17248559265)) (node (lf 66527500754985) (lf 1044925280483049486) (lf 66527500754985) (lf 66527500754985)) (lf 3211553)) (node (node (lf 303139) (lf 7084261378811794538524) (lf 303139) (lf 303139)) (node (lf 184725470322766) (lf 6936606350433440595976) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926084186217) (lf 140750105870396) (lf 70926084186217) (lf 70926084186217)) (lf 3244381)) (node (node (lf 7449468943) (lf 1116998268758130752) (lf 7449468943) (lf 7449468943)) (node (lf 16846151899) (lf 8560280116893024223240) (lf 16846151899) (lf 16846151899)) (node (lf 8523833435) (lf 8560181050895361425440) (lf 8523833435) (lf 8523833435)) (lf 12886040640)))) (node (node (node (node (lf 1597573) (lf 107212585173016) (lf 1597573) (lf 1597573)) (node (lf 11363716799950966136882) (lf 8412724220483030745172) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9298167940976811344076) (lf 1044912086343335948) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727329366109) (lf 8560226089090658467876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910035) (lf 1135023667417153620) (lf 1677910035) (lf 1677910035)) (node (lf 139101174472891) (lf 1044933529236733964) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 8781641047976964751372) (lf 15369789603) (lf 15369789603)) (lf 141304359002305)) (node (node (lf 18144022421519) (lf 123159530176596) (lf 18144022421519) (lf 18144022421519)) (node (lf 1035945575395639430) (lf 1112516662047604768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 1044957166320730126) (lf 1925227) (lf 1925227)) (lf 3424565)) (node (node (lf 15503532199) (lf 8265006123018195828766) (lf 15503532199) (lf 15503532199)) (node (lf 8043744303020015894674) (lf 84671522357256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 129757271130206) (lf 1728691) (lf 1728691)) (lf 3244397))) (node (node (node (lf 1105927) (lf 1134992877333479452) (lf 1105927) (lf 1105927)) (node (lf 1564851) (lf 1035953266137808996) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664121374) (lf 5903651734897633214476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 8781641074365243818044) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101715631349897) (lf 139651063988336) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523341871) (lf 98417296834574) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 13288128526) (lf 134705812644005) (lf 134705812644005)) (lf 3318163)) (node (node (lf 999903581552459926) (lf 5829873772398985314328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1925325) (lf 1062958375723958342) (lf 1925325) (lf 1925325)) (node (lf 68727060930661) (lf 130852219371546) (lf 68727060930661) (lf 68727060930661)) (lf 3227973)) (node (node (lf 11342749833) (lf 1116985074618597416) (lf 11342749833) (lf 11342749833)) (node (lf 1108007568553951382) (lf 8781343808202534502408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 8781388854094412939290) (lf 16980549861) (lf 16980549861)) (lf 3408249))) (node (node (node (lf 145138219294726) (lf 1035923581135798318) (lf 145138219294726) (lf 145138219294726)) (node (lf 3825541145) (lf 720650710592782344) (lf 3825541145) (lf 3825541145)) (node (lf 6510338129) (lf 8560009903114404757516) (lf 6510338129) (lf 6510338129)) (node (lf 141304358756543) (lf 9445777915210640457808) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120407060603027) (lf 123155906297886) (lf 120407060603027) (lf 120407060603027)) (node (lf 96718788228421268288241696) (lf 11006271524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143297191) (lf 846764694902669326) (lf 131407143297191) (lf 131407143297191)) (lf 3244303)) (node (node (lf 123708011454623) (lf 954846691403137048) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449747535) (lf 1153043562411065438) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 122056797306916) (lf 140203773452463) (lf 140203773452463)) (lf 3178833)) (node (node (lf 1548429) (lf 9298023806540972556346) (lf 1548429) (lf 1548429)) (node (lf 1549304248956256280) (lf 8117414143935113560072) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 113643749955258445950943288) (lf 7674584212968361459744) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3277185))) (node (node (node (lf 1155085) (lf 107215269527616) (lf 1155085) (lf 1155085)) (node (lf 1126004373065261234) (lf 806234502648332300) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345490653) (lf 8781496932788888633356) (lf 141302345490653) (lf 141302345490653)) (lf 70927023743041)) (node (node (lf 51131384569869) (lf 105565599039546) (lf 51131384569869) (lf 51131384569869)) (node (lf 1859779) (lf 16577822828) (lf 1859779) (lf 1859779)) (node (lf 66528037642281) (lf 891816085010481166) (lf 66528037642281) (lf 66528037642281)) (lf 3195173)) (node (node (lf 1017911383462019235) (lf 900815593455075356) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 123709085556937) (lf 8190984947447971807240) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577380161132323209296) (lf 127556637229126) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3211615)) (node (node (lf 16040583343) (lf 1035944475950366804) (lf 16040583343) (lf 16040583343)) (node (lf 53332555817045) (lf 8707863076682223829000) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 8707800039481580060704) (lf 16980599003) (lf 16980599003)) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 810733704162213916) (lf 1597575) (lf 1597575)) (node (lf 1098981675520925874) (lf 1026937270790029396) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9298154428528259072156) (lf 84671790792716) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792889672658288700) (lf 8781641061171104284708) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10671562903) (lf 1144037463741677664) (lf 10671562903) (lf 10671562903)) (node (lf 12953559221) (lf 1071933684510515212) (lf 12953559221) (lf 12953559221)) (node (lf 7315693667) (lf 8781650055176219508748) (lf 7315693667) (lf 7315693667)) (lf 141304224751841)) (node (node (lf 52228882882575) (lf 138553498501216) (lf 52228882882575) (lf 52228882882575)) (node (lf 128107132035209) (lf 891811143516471332) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960547) (lf 1153049056546455566) (lf 7449960547) (lf 7449960547)) (lf 3424567)) (node (node (lf 8486285992611741450374) (lf 1008916278968844328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 761941) (lf 108860778528776) (lf 761941) (lf 761941)) (node (lf 8121131109) (lf 140753058660456) (lf 8121131109) (lf 8121131109)) (lf 3309935))) (node (node (node (lf 1543626759) (lf 109961767116830) (lf 1543626759) (lf 1543626759)) (node (lf 1564823) (lf 1117019159479058534) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 7674539165976971395084) (lf 140202833862871) (lf 140202833862871)) (node (lf 9335178535360133824700) (lf 8781641079862801956934) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 828750302635278472) (lf 13423018008) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114341567) (lf 114354578415630) (lf 17114341567) (lf 17114341567)) (node (lf 1099008066820260004) (lf 15570108430) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178761)) (node (node (lf 53328528793629) (lf 900806797093486616) (lf 53328528793629) (lf 53328528793629)) (node (lf 1925339) (lf 1044949474772582480) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 108862389141536) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162439)) (node (node (lf 12416524425) (lf 8264979113515059462196) (lf 12416524425) (lf 12416524425)) (node (lf 6510272597) (lf 8117288043145546956808) (lf 6510272597) (lf 6510272597)) (node (lf 16443547829) (lf 8781496940485470027802) (lf 16443547829) (lf 16443547829)) (lf 3539321))) (node (node (node (lf 110512261111943) (lf 954870335466537012) (lf 110512261111943) (lf 110512261111943)) (node (lf 12953526425) (lf 990890333439754248) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 6936714439023520940044) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106302) (lf 9445732885811436437596) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8043618171440365453450) (lf 116559507521576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559295) (lf 13289021510) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266164902) (lf 1062937480237678606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391763)) (node (node (lf 123708011454617) (lf 8265105198911463276568) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302181903) (lf 1112519965414375528) (lf 5302181903) (lf 5302181903)) (node (lf 139654017630382) (lf 140748495257636) (lf 139654017630382) (lf 139654017630382)) (lf 3342673)) (node (node (lf 15906349221) (lf 1135009369001164858) (lf 15906349221) (lf 15906349221)) (node (lf 6241869851) (lf 8117459179931387346952) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284712) (lf 8707601881097975398432) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 13087506460))) (node (node (node (lf 17985404941) (lf 117661167542358) (lf 17985404941) (lf 17985404941)) (node (lf 1548349) (lf 891789696731340812) (lf 1548349) (lf 1548349)) (node (lf 141302345490593) (lf 8560181039900245147660) (lf 141302345490593) (lf 141302345490593)) (lf 70926889525313)) (node (node (lf 121506572230797) (lf 126456722931776) (lf 121506572230797) (lf 121506572230797)) (node (lf 21744091220) (lf 806234503587856410) (lf 21744091220) (lf 21744091220)) (node (lf 136904835916005) (lf 990900775847247886) (lf 136904835916005) (lf 136904835916005)) (lf 3408169)) (node (node (lf 1315106069458231330) (lf 9297969746852769595420) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15034097868) (lf 9445363544462503018504) (lf 15034097868) (lf 15034097868)) (node (lf 111830139851395718072385586) (lf 120960238452816) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342687)) (node (node (lf 12953444521) (lf 1035953272043389028) (lf 12953444521) (lf 12953444521)) (node (lf 12839366271999406669852) (lf 8781695088973470040072) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 8707863089876363362336) (lf 17114816699) (lf 17114816699)) (lf 15302418532))))) (node (node (node (node (node (lf 286727) (lf 16912572540) (lf 286727) (lf 286727)) (node (lf 417827) (lf 136352864600176) (lf 417827) (lf 417827)) (node (lf 123709890977949) (lf 720652908340822028) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889607277) (lf 8560136017098110894116) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1216014783430770703) (lf 139651400097918) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 68723570860085) (lf 990868890009886732) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013431976714698912) (lf 8191291194421656813580) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 116061638510497148659695712)) (node (node (lf 990879889489084556) (lf 14228717652) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023060679) (lf 806234503990509600) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 990906273405468686) (lf 136904835899561) (lf 136904835899561)) (lf 3244331)) (node (node (lf 125906229469349) (lf 8265006121918684200988) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107619411) (lf 891787497707782152) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 140751448047696) (lf 2056439) (lf 2056439)) (lf 3359079))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 1597587) (lf 1597587)) (node (lf 516135) (lf 1144030862041284692) (lf 516135) (lf 516135)) (node (lf 53332690034719) (lf 114358605185036) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224719085) (lf 9445777891021384646692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 1144039662764933220) (lf 14429642887) (lf 14429642887)) (node (lf 4362592315) (lf 417806) (lf 4362592315) (lf 4362592315)) (node (lf 7047258149) (lf 8781713105571002810380) (lf 7047258149) (lf 7047258149)) (lf 1157564759124213952)) (node (node (lf 122606352326811) (lf 138553901154406) (lf 122606352326811) (lf 122606352326811)) (node (lf 127557309112456) (lf 1153019921904435236) (lf 127557309112456) (lf 127557309112456)) (node (lf 16846266603) (lf 103364428267546) (lf 16846266603) (lf 16846266603)) (lf 3350935)) (node (node (lf 10920940896786378440740) (lf 8412679160297501147176) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16376365269) (lf 129751499767816) (lf 16376365269) (lf 16376365269)) (node (lf 8389566517) (lf 7674566195271317061658) (lf 8389566517) (lf 8389566517)) (lf 3359091))) (node (node (node (lf 11208302727) (lf 1035935127954047016) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 630578718045208584) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479582) (lf 9445426597056309575692) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 115457138711704186634747966) (lf 8560280156475442823248) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 50031738740763) (lf 86871887822876) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 135805256138766) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 846761396367736846) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195149)) (node (node (lf 53330676293657) (lf 864774698855563288) (lf 53330676293657) (lf 53330676293657)) (node (lf 15906513101) (lf 1044956071842349148) (lf 15906513101) (lf 15906513101)) (node (lf 1957999) (lf 129753110380576) (lf 1957999) (lf 1957999)) (lf 3342663)) (node (node (lf 163834346455074) (lf 1008916279774150708) (lf 163834346455074) (lf 163834346455074)) (node (lf 8120885273) (lf 9445453616455050592264) (lf 8120885273) (lf 8120885273)) (node (lf 974935) (lf 8560280126788628873242) (lf 974935) (lf 974935)) (lf 3441021))) (node (node (node (lf 900803497552822404) (lf 102263910432826) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1531963) (lf 16577036300) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 8560027917512914272268) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023841401) (lf 8781713156148537688168) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 51129505521691) (lf 138549740404776) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197728417) (lf 14765416540) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273498665) (lf 936838887815544846) (lf 57731273498665) (lf 57731273498665)) (lf 3326235)) (node (node (lf 1008911880453079192) (lf 9150593950447406153752) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 62128917192783) (lf 5682227753418909384712) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084202601) (lf 127555966140476) (lf 70926084202601) (lf 70926084202601)) (lf 3490139)) (node (node (lf 7449468967) (lf 9298113881832055013440) (lf 7449468967) (lf 7449468967)) (node (lf 14832853203) (lf 8560226073697495678984) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 8560136014899087638560) (lf 2056315) (lf 2056315)) (lf 13087703092)))) (node (node (node (node (lf 1138821) (lf 878297595049787416) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 963886876006727764) (lf 1466531) (lf 1466531)) (node (lf 139103322218701) (lf 936825693675831308) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492573) (lf 9445624768634053771300) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161240211) (lf 116561319690324) (lf 14161240211) (lf 14161240211)) (node (lf 68723570810909) (lf 999876091076919308) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 8191345237617185357836) (lf 6913040483) (lf 6913040483)) (lf 116061638501487749844697152)) (node (node (lf 1302559) (lf 16644636792) (lf 1302559) (lf 1302559)) (node (lf 963880284776317062) (lf 936836691409895456) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 1044956066809085966) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457327)) (node (node (lf 3154452519) (lf 8265096193911231774748) (lf 3154452519) (lf 3154452519)) (node (lf 14295916691) (lf 1062924286097997832) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 130856648556636) (lf 2056371) (lf 2056371)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 85771236016156) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 1117010363386036310) (lf 1515687) (lf 1515687)) (node (lf 69825364451359) (lf 129751768203276) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224522429) (lf 8191246184813662093372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214797321) (lf 1144040762276560998) (lf 2214797321) (lf 2214797321)) (node (lf 4228341807) (lf 87964353036302) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132963) (lf 10737680398) (lf 130307766132963) (lf 130307766132963)) (lf 3195139)) (node (node (lf 999887088878043286) (lf 138555109113976) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 181426532859982) (lf 990900781685899334) (lf 181426532859982) (lf 181426532859982)) (node (lf 62129722712165) (lf 122056126218266) (lf 62129722712165) (lf 62129722712165)) (lf 3547567)) (node (node (lf 10920940896786378424328) (lf 9150611973642008690728) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 122609976631495) (lf 7674539163777948139528) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 7305649328194964455450) (lf 16712114405) (lf 16712114405)) (lf 3506547))) (node (node (node (lf 891803995751907463) (lf 1144021519011135528) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 8120639541) (lf 9127223304) (lf 8120639541) (lf 8120639541)) (node (lf 53332690051153) (lf 7674566187574735667212) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 8781650092559614853200) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10404369013426501156891) (lf 117658213859356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 70922862567457) (lf 140754065293326) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777063) (lf 1062934181702746126) (lf 131407277777063) (lf 131407277777063)) (lf 3326221)) (node (node (lf 10625756967207516209176) (lf 7896161310237346398232) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15906480269) (lf 1062971569863491678) (lf 15906480269) (lf 15906480269)) (node (lf 69826438324271) (lf 108862657576996) (lf 69826438324271) (lf 69826438324271)) (lf 3260747)) (node (node (lf 1548453) (lf 1135006070466281524) (lf 1548453) (lf 1548453)) (node (lf 8120967193) (lf 8781388844198808289288) (lf 8120967193) (lf 8120967193)) (node (lf 2023639) (lf 9445777885523826507802) (lf 2023639) (lf 2023639)) (lf 3441023))) (node (node (node (lf 900812294652502148) (lf 109964250579008) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 94905178124558541550665754) (lf 806232303625043980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838113) (lf 7305757406889440149516) (lf 8657838113) (lf 8657838113)) (lf 70927023808625)) (node (node (lf 33537319477261) (lf 116560312827956) (lf 33537319477261) (lf 33537319477261)) (node (lf 9445602264933595545760) (lf 15570231400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642341) (lf 1062939679260966926) (lf 66528037642341) (lf 66528037642341)) (lf 3277089)) (node (node (lf 319523) (lf 7822131141761518780444) (lf 319523) (lf 319523)) (node (lf 1513271053890756686) (lf 7305541231908302716936) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722695761) (lf 114362497499206) (lf 62129722695761) (lf 62129722695761)) (lf 3277149)) (node (node (lf 61026049777679) (lf 1135012667536048192) (lf 61026049777679) (lf 61026049777679)) (node (lf 14967070875) (lf 8707854069482969071624) (lf 14967070875) (lf 14967070875)) (node (lf 8255135803) (lf 8707755003485306273824) (lf 8255135803) (lf 8255135803)) (lf 13087801408)))) (node (node (node (node (lf 1138823) (lf 711654512359882780) (lf 1138823) (lf 1138823)) (node (lf 11363716797751741530148) (lf 1008922872280514644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8265136760400524181660) (lf 1062926485121253388) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727329366077) (lf 8781587017975575740452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2080579607) (lf 117660831318102) (lf 2080579607) (lf 2080579607)) (node (lf 12685107381) (lf 1044912087350706188) (lf 12685107381) (lf 12685107381)) (node (lf 15504007331) (lf 9445723834631716569100) (lf 15504007331) (lf 15504007331)) (lf 141304358969569)) (node (node (lf 34636831121423) (lf 125358553464916) (lf 34636831121423) (lf 34636831121423)) (node (lf 128107132035271) (lf 1062947929088426016) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1071978764487606286) (lf 7449976939) (lf 7449976939)) (lf 3473717)) (node (node (lf 15503515811) (lf 8412679154799943008286) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 87970057289736) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 130856782774366) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3260781))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1006706695) (lf 1006706695)) (node (lf 1466535) (lf 9150621013826612281444) (lf 1466535) (lf 1466535)) (node (lf 105785658223678075989245982) (lf 6051225687487578062860) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 9445872513900345131196) (lf 8781695117560772362300) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87971199107208) (lf 1135043458626453624) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953575611) (lf 108856349188110) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611234) (lf 13959299086) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326211)) (node (node (lf 1318945) (lf 7084252369413516525592) (lf 1318945) (lf 1318945)) (node (lf 1679499) (lf 1071965574978715718) (lf 1679499) (lf 1679499)) (node (lf 13429788193594314408036) (lf 140747824168986) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741)) (node (node (lf 15637749925) (lf 109962840637486) (lf 15637749925) (lf 15637749925)) (node (lf 1108003719927611542) (lf 6051252706886319079432) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 9445471640749164757018) (lf 16980549845) (lf 16980549845)) (lf 3424633))) (node (node (node (lf 1188972293469052934) (lf 1035935128356700206) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8120639529) (lf 720650715156185096) (lf 8120639529) (lf 8120639529)) (node (lf 8657838175) (lf 8707583855704349605900) (lf 8657838175) (lf 8657838175)) (node (lf 140204578824415) (lf 8781713142954398154832) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6862900449933387776138) (lf 125354929586206) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11806492703664705568800) (lf 12013830180) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266394310) (lf 891800691847462926) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260687)) (node (node (lf 106113677893785) (lf 9150539907251877609496) (lf 106113677893785) (lf 106113677893785)) (node (lf 5436465167) (lf 1062977067421630568) (lf 5436465167) (lf 5436465167)) (node (lf 139654017663206) (lf 127554355527716) (lf 139654017663206) (lf 139654017663206)) (lf 3211601)) (node (node (lf 1941693) (lf 1135017069743407162) (lf 1941693) (lf 1941693)) (node (lf 1794139) (lf 8191201120230085984264) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 8117306070738196004896) (lf 141303956283625) (lf 141303956283625)) (lf 3309953))) (node (node (node (lf 17985404941) (lf 1116999922857476160) (lf 17985404941) (lf 17985404941)) (node (lf 9224227824150620029082) (lf 738667312688955404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025212065) (lf 7674737324360576057356) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590897)) (node (node (lf 88521223397517) (lf 13423296570) (lf 88521223397517) (lf 88521223397517)) (node (lf 21744091220) (lf 15972810803) (lf 21744091220) (lf 21744091220)) (node (lf 13282196226605860044900) (lf 990895278289027086) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227941)) (node (node (lf 1351717) (lf 6862999529118679597084) (lf 1351717) (lf 1351717)) (node (lf 123159329734856) (lf 8559919828922833928200) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577380161132188991568) (lf 129755660517446) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3244383)) (node (node (lf 130854635823270) (lf 116561655234644) (lf 130854635823270) (lf 130854635823270)) (node (lf 68725987057755) (lf 8781650052977196253192) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 8781587015776552484896) (lf 16980598971) (lf 16980598971)) (lf 15033524320)))) (node (node (node (node (lf 1204363) (lf 878300893853155356) (lf 1204363) (lf 1204363)) (node (lf 1098979476296319140) (lf 9150611997831264501844) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976408625308) (lf 87970325725196) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224768237) (lf 9445723847825856102436) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10268893319) (lf 1035953271707844708) (lf 10268893319) (lf 10268893319)) (node (lf 12953559197) (lf 1071955127001006092) (lf 12953559197) (lf 12953559197)) (node (lf 59930162520101) (lf 9445732841830971326476) (lf 59930162520101) (lf 59930162520101)) (lf 141304224751809)) (node (node (lf 52231030431759) (lf 126459138850916) (lf 52231030431759) (lf 52231030431759)) (node (lf 127557309112518) (lf 936847139790258212) (lf 127557309112518) (lf 127557309112518)) (node (lf 8255299691) (lf 1071986461069115406) (lf 8255299691) (lf 8255299691)) (lf 3522871)) (node (node (lf 1384489) (lf 1026930677478359080) (lf 1384489) (lf 1384489)) (node (lf 134155184283858) (lf 114358336749576) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 130857722298476) (lf 8121131093) (lf 8121131093)) (lf 3342703))) (node (node (node (lf 2617368583) (lf 954870333990141982) (lf 2617368583) (lf 2617368583)) (node (lf 2023615) (lf 1135043453861691504) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 8117261023746805940236) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872510601273245884) (lf 9445723866517553774662) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101165808427144) (lf 116558433779736) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819325103) (lf 114361222430734) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611172) (lf 15838576654) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211529)) (node (node (lf 35736342749209) (lf 8264852997332330070040) (lf 35736342749209) (lf 35736342749209)) (node (lf 1794187) (lf 1062963873282097232) (lf 1794187) (lf 1794187)) (node (lf 1639378441600868452) (lf 114359947362336) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211591)) (node (node (lf 15637881001) (lf 837768494254080052) (lf 15637881001) (lf 15637881001)) (node (lf 8120885333) (lf 8191075019440519381000) (lf 8120885333) (lf 8120885333)) (node (lf 16443416757) (lf 8560181047596826542106) (lf 16443416757) (lf 16443416757)) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 107214464221236) (lf 110511187370117) (lf 110511187370117)) (node (lf 16711688377) (lf 98415686041612) (lf 16711688377) (lf 16711688377)) (node (lf 6510321745) (lf 7305649320498383061004) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099733975230) (lf 8781713149551467921500) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8043618172539877081226) (lf 125355600674856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744801) (lf 13959299123) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 1071944679626637326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162395)) (node (node (lf 864779649745649816) (lf 963853890657894424) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7449862223) (lf 1071986465699643500) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983726) (lf 108864268189756) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211609)) (node (node (lf 15906152589) (lf 9298276008120105762874) (lf 15906152589) (lf 15906152589)) (node (lf 8255168603) (lf 8191246156226359771144) (lf 8255168603) (lf 8255168603)) (node (lf 9445854497302812360888) (lf 8781388857392947822624) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 10604339230))) (node (node (node (lf 918820095354028164) (lf 123158725681248) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35738222026805) (lf 891811141905858572) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474257) (lf 8707754992490189996044) (lf 141302345474257) (lf 141302345474257)) (lf 70926889394241)) (node (node (lf 121508719730843) (lf 12885819456) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 891811142845382682) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 999907975236206606) (lf 128108608659657) (lf 128108608659657)) (lf 3424553)) (node (node (lf 1315106070263537698) (lf 7084387479601361141788) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15034097864) (lf 9126920200) (lf 15034097864) (lf 15034097864)) (node (lf 2056437) (lf 122059750096976) (lf 2056437) (lf 2056437)) (lf 3514795)) (node (node (lf 1581225) (lf 125357748256868) (lf 1581225) (lf 1581225)) (node (lf 12839492374438441861148) (lf 8781713103371979554824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 8707908125872637149216) (lf 16846250171) (lf 16846250171)) (lf 15436636262))))) (node (node (node (node (node (lf 286739) (lf 16913031292) (lf 286739) (lf 286739)) (node (lf 417811) (lf 138551887888496) (lf 417811) (lf 417811)) (node (lf 139103053766869) (lf 738667307118739468) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019293) (lf 8117459195324550135844) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 9961593105864873598982) (lf 963886881576763476) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 68723570860061) (lf 990890333708189708) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 8560226075896518934540) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 116061638510497148659564608)) (node (node (lf 8117414157133615939724) (lf 15034024032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007083520135) (lf 891811143248035872) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474212521) (lf 1044949469739221006) (lf 128108474212521) (lf 128108474212521)) (lf 3309867)) (node (node (lf 15369412773) (lf 9298023790048298139676) (lf 15369412773) (lf 15369412773)) (node (lf 6107586579) (lf 936823494652575752) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 122060555403356) (lf 2023603) (lf 2023603)) (lf 3408231))) (node (node (node (lf 1597603) (lf 954870333855924252) (lf 1597603) (lf 1597603)) (node (lf 93696104730989123072213014) (lf 9298276022413756923988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 120955675049996) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719069) (lf 9445795905419894161444) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7895918115861830975622) (lf 126456924340326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592303) (lf 1466382) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 9445795892225754628108) (lf 7852630117) (lf 7852630117)) (lf 1157564758855778496)) (node (node (lf 122606352326807) (lf 16643981424) (lf 122606352326807) (lf 122606352326807)) (node (lf 745551) (lf 936857579513495603) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 108861986488346) (lf 16040943843) (lf 16040943843)) (lf 3375425)) (node (node (lf 10920940888539839889416) (lf 9298122875837170237480) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1761367) (lf 130851011411976) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 8117288053041151606810) (lf 7852564565) (lf 7852564565)) (lf 3391859))) (node (node (node (lf 13355786375) (lf 107213658914856) (lf 13355786375) (lf 13355786375)) (node (lf 4362543157) (lf 630578722608611336) (lf 4362543157) (lf 4362543157)) (node (lf 1144036915530088606) (lf 6051252709085342334988) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711704186634616894) (lf 8781641085360360095824) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738707987) (lf 92369446043676) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325151) (lf 129754385448974) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777123) (lf 891797393312530446) (lf 131407277777123) (lf 131407277777123)) (lf 3244301)) (node (node (lf 10625756950164884652056) (lf 9298023787849274884120) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14027432077) (lf 1044956067815817308) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574823) (lf 130852622024736) (lf 69826572574823) (lf 69826572574823)) (lf 3162443)) (node (node (lf 163834346553390) (lf 109963243290676) (lf 163834346553390) (lf 163834346553390)) (node (lf 8120967253) (lf 6936714436824497684488) (lf 8120967253) (lf 8120967253)) (node (lf 2040055) (lf 9445723842328297963546) (lf 2040055) (lf 2040055)) (lf 3539325))) (node (node (node (lf 900812293645844612) (lf 107214866874426) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228358203) (lf 806229005090111500) (lf 4228358203) (lf 4228358203)) (node (lf 70925010313249) (lf 8707601870102859120652) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841393) (lf 9445795942803289505896) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 33537051025421) (lf 13423198254) (lf 33537051025421) (lf 33537051025421)) (node (lf 17248559289) (lf 14899634270) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642343) (lf 990882084149297166) (lf 66528037642343) (lf 66528037642343)) (lf 3359007)) (node (node (lf 1008911880453062808) (lf 9298275989428408090648) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1513271053890756686) (lf 5903588682303826657288) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 129754989428796) (lf 62129856913489) (lf 62129856913489)) (lf 3178845)) (node (node (lf 4228243471) (lf 9371900858127027437632) (lf 4228243471) (lf 4228243471)) (node (lf 16846135515) (lf 8781587002582412951560) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 8781496943784004911136) (lf 8523849851) (lf 8523849851)) (lf 12483387450)))) (node (node (node (node (lf 1204357) (lf 109964250251288) (lf 1204357) (lf 1204357)) (node (lf 1466515) (lf 9150548947436481200212) (lf 1466515) (lf 1466515)) (node (lf 139103322218653) (lf 990868890009583628) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492541) (lf 8117504231320823922724) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 945853788618670227) (lf 1117009265149542484) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11658900736126696767516) (lf 1112511163147206668) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7181492323) (lf 8560280119092047478796) (lf 7181492323) (lf 7181492323)) (lf 141304359002361)) (node (node (lf 18144022454287) (lf 16913072252) (lf 18144022454287) (lf 18144022454287)) (node (lf 1035937878814244998) (lf 999897534305124384) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020816129196200) (lf 1062970465587003406) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375413)) (node (node (lf 6912548903) (lf 9298113862040845713436) (lf 6912548903) (lf 6912548903)) (node (lf 14698602707) (lf 1071931485486956552) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 140752253354076) (lf 1859795) (lf 1859795)) (lf 3178861))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 11074117765) (lf 11074117765)) (node (lf 1515671) (lf 1026943867859796064) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664186958) (lf 130851279847436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527069) (lf 8781541995173441486908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3825410057) (lf 136352529055856) (lf 3825410057) (lf 3825410057)) (node (lf 4228341791) (lf 98417028366350) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425509) (lf 11006148622) (lf 128108474425509) (lf 128108474425509)) (lf 3227907)) (node (node (lf 999903581619609754) (lf 139654620758136) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1679555) (lf 990900777659367494) (lf 1679555) (lf 1679555)) (node (lf 68727060930667) (lf 127553684439066) (lf 68727060930667) (lf 68727060930667)) (lf 3178821)) (node (node (lf 11342766217) (lf 1035920280788975656) (lf 11342766217) (lf 11342766217)) (node (lf 122609976533143) (lf 8117261021547782684680) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114389) (lf 8191093043734633545754) (lf 16712114389) (lf 16712114389)) (lf 3252619))) (node (node (node (lf 1122313) (lf 954870335063883822) (lf 1122313) (lf 1122313)) (node (lf 4362543145) (lf 12013600776) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329693) (lf 8117288045344570212364) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 9445732879214366670928) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10404369013426366930962) (lf 136349911810076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11806208975238779568160) (lf 12013748250) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 128108608413863) (lf 1071941381091704846) (lf 128108608413863) (lf 128108608413863)) (lf 3162383)) (node (node (lf 106113677910169) (lf 8265096191712208519192) (lf 106113677910169) (lf 106113677910169)) (node (lf 5436465223) (lf 1071978769118249054) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 114360215797796) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3293515)) (node (node (lf 1351821) (lf 8265006138411358617658) (lf 1351821) (lf 1351821)) (node (lf 1549291054145634328) (lf 9445471630853560107016) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2039929) (lf 6936714450018637217824) (lf 2039929) (lf 2039929)) (lf 3473791))) (node (node (node (lf 1155211) (lf 1026927930309902400) (lf 1155211) (lf 1155211)) (node (lf 138001528610971) (lf 720652914179440652) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010214945) (lf 8117414146134136815628) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 51129505521677) (lf 126455917625396) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630403) (lf 15838576691) (lf 1630403) (lf 1630403)) (node (lf 62129454227497) (lf 1071946878649925646) (lf 62129454227497) (lf 62129454227497)) (lf 3326241)) (node (node (lf 11208532131) (lf 8264852999531353325596) (lf 11208532131) (lf 11208532131)) (node (lf 1513271053890756686) (lf 7674476113383164837896) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186193) (lf 120959567364166) (lf 70926084186193) (lf 70926084186193)) (lf 3342685)) (node (node (lf 11142328850567594819598) (lf 9298276011418640646208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675162) (lf 8781641045777941495816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 9445624766435030515744) (lf 17114833147) (lf 17114833147)) (lf 1638595)))) (node (node (node (node (lf 1204359) (lf 878288799225069596) (lf 1204359) (lf 1204359)) (node (lf 846777897163571364) (lf 9150593983432754987092) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9298167940976811344028) (lf 1071933684510212108) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68726792364093) (lf 8191345250811324891172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838725143) (lf 123158389456992) (lf 5838725143) (lf 5838725143)) (node (lf 12685107357) (lf 1112516660705427468) (lf 12685107357) (lf 12685107357)) (node (lf 8634112179769926238370) (lf 8560289126291302236172) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358969537)) (node (node (lf 52229017165839) (lf 126458870415456) (lf 52229017165839) (lf 52229017165839)) (node (lf 114912455614601) (lf 1112518861070893088) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255283307) (lf 1062977062656868366) (lf 8255283307) (lf 8255283307)) (lf 3359031)) (node (node (lf 15503581351) (lf 1026907583976079390) (lf 15503581351) (lf 15503581351)) (node (lf 696403) (lf 90169080578056) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 129757942218856) (lf 2007157) (lf 2007157)) (lf 3309933))) (node (node (node (lf 1543577607) (lf 878300893987373086) (lf 1543577607) (lf 1543577607)) (node (lf 1466519) (lf 1117018059967430756) (lf 1466519) (lf 1466519)) (node (lf 123710025195735) (lf 6936669403027247153164) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345000124) (lf 8560280150977884684358) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101165808427158) (lf 1144052856904466556) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953575599) (lf 108863664209934) (lf 12953575599) (lf 12953575599)) (node (lf 1062977070778040484) (lf 14764703758) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3547567)) (node (node (lf 18144022470681) (lf 8264843990133075312664) (lf 18144022470681) (lf 18144022470681)) (node (lf 1794243) (lf 1153057307581481030) (lf 1794243) (lf 1794243)) (node (lf 1639371844329750628) (lf 90170691190816) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3293509)) (node (node (lf 101716168319113) (lf 1135017068938100782) (lf 101716168319113) (lf 101716168319113)) (node (lf 1108007568553853078) (lf 6936696422425988169736) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 8117414153830718210074) (lf 16980549813) (lf 16980549813)) (lf 3449251))) (node (node (node (lf 145138219417609) (lf 107214061568046) (lf 145138219417609) (lf 145138219417609)) (node (lf 12416622745) (lf 936847137911209992) (lf 12416622745) (lf 12416622745)) (node (lf 6510338081) (lf 8781370831999322030092) (lf 6510338081) (lf 6510338081)) (node (lf 140203773386943) (lf 8560289170271767347292) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043492070650799079562) (lf 136350046027806) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421857) (lf 12617932860) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394278) (lf 936836688792256526) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293455)) (node (node (lf 123705863938201) (lf 9298113859841822457880) (lf 123705863938201) (lf 123705863938201)) (node (lf 6375989319) (lf 1071984266676387944) (lf 6375989319) (lf 6375989319)) (node (lf 131407344877742) (lf 129753378816036) (lf 131407344877742) (lf 131407344877742)) (lf 3244369)) (node (node (lf 1941645) (lf 9298167921729048674362) (lf 1941645) (lf 1941645)) (node (lf 6376104027) (lf 8781496930589865377800) (lf 6376104027) (lf 6376104027)) (node (lf 136905641238713) (lf 8191093047033168429088) (lf 136905641238713) (lf 136905641238713)) (lf 13087473688))) (node (node (node (lf 2195469) (lf 1135014321366990912) (lf 2195469) (lf 2195469)) (node (lf 1126003273486450842) (lf 1112479277309526028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345490641) (lf 8117459182130410602508) (lf 141302345490641) (lf 141302345490641)) (lf 70926889590849)) (node (node (lf 103914654638235) (lf 125356808634426) (lf 103914654638235) (lf 103914654638235)) (node (lf 2654292) (lf 15973376110) (lf 2654292) (lf 2654292)) (node (lf 13282160193960349040680) (lf 1044938474622779406) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309861)) (node (node (lf 55528088969251) (lf 7084360458003596869660) (lf 55528088969251) (lf 55528088969251)) (node (lf 123159329734856) (lf 8707493781512778776584) (lf 123159329734856) (lf 123159329734856)) (node (lf 1007733) (lf 130855172161606) (lf 1007733) (lf 1007733)) (lf 3277151)) (node (node (lf 1433769) (lf 1117009269243183188) (lf 1433769) (lf 1433769)) (node (lf 68725718556701) (lf 9445732839631948070920) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 8560280130087163756576) (lf 17114816747) (lf 17114816747)) (lf 15033983072)))) (node (node (node (node (lf 1335435) (lf 837755301926486044) (lf 1335435) (lf 1335435)) (node (lf 1098981675319574692) (lf 9298185950421209350228) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911)) (node (lf 141304224768221) (lf 8707863092075386617892) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14429659287) (lf 125357412712548) (lf 14429659287) (lf 14429659287)) (node (lf 12685058205) (lf 1071933685114978316) (lf 12685058205) (lf 12685058205)) (node (lf 6778806309) (lf 8707908114877520871436) (lf 6778806309) (lf 6778806309)) (lf 141304224555201)) (node (node (lf 86441664369572614550798358) (lf 15301738596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 114362699792520) (lf 990890335318802468) (lf 114362699792520) (lf 114362699792520)) (node (lf 909419) (lf 1153052355081388046) (lf 909419) (lf 909419)) (lf 3359035)) (node (node (lf 22542605918217) (lf 109962437984296) (lf 22542605918217) (lf 22542605918217)) (node (lf 14765695186) (lf 120955406614536) (lf 14765695186) (lf 14765695186)) (node (lf 8121131061) (lf 140753327095916) (lf 8121131061) (lf 8121131061)) (lf 3441009))) (node (node (node (lf 4764852231) (lf 107212987826206) (lf 4764852231) (lf 4764852231)) (node (lf 2023591) (lf 1144050653250650224) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 8191048000041778364428) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089087) (lf 9445795924111591833670) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 114357195898894) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 15972810766) (lf 1892455) (lf 1892455)) (lf 3227913)) (node (node (lf 53328528793625) (lf 8412426949922274918424) (lf 53328528793625) (lf 53328528793625)) (node (lf 1925259) (lf 1071971072536854608) (lf 1925259) (lf 1925259)) (node (lf 16980484331) (lf 120957017227296) (lf 16980484331) (lf 16980484331)) (lf 3227975)) (node (node (lf 15637749897) (lf 8265006135112823734324) (lf 15637749897) (lf 15637749897)) (node (lf 5839167513) (lf 8560009900915381501960) (lf 5839167513) (lf 5839167513)) (node (lf 991351) (lf 8781541976481743814682) (lf 991351) (lf 991351)) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 1135014320561684532) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524441) (lf 76973800013836) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 7674584201973245181964) (lf 8657838173) (lf 8657838173)) (node (lf 9445881518900173848766) (lf 9445795936206219739228) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 13960110160) (lf 12953559225) (lf 12953559225)) (node (lf 1908841) (lf 1153009474127265806) (lf 1908841) (lf 1908841)) (lf 3195163)) (node (node (lf 1008894837821505688) (lf 9150548914451132366872) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6375989263) (lf 1112519965682810988) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946281) (lf 114361826410556) (lf 62129856946281) (lf 62129856946281)) (lf 3227993)) (node (node (lf 129754989887628) (lf 954873085050912832) (lf 129754989887628) (lf 129754989887628)) (node (lf 6376087579) (lf 9445624753240890982408) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 9445471644047699640352) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13087522846))) (node (node (node (lf 1215997190170861574) (lf 125357748936804) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 35738222026781) (lf 891789700019830796) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890896033) (lf 8781541968785162420236) (lf 123709890896033) (lf 123709890896033)) (lf 70926621089889)) (node (node (lf 121506840682637) (lf 136352327729216) (lf 121506840682637) (lf 121506840682637)) (node (lf 1468229559387799623) (lf 990890334647713818) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 136904835915977) (lf 1044943972181000206) (lf 136904835915977) (lf 136904835915977)) (lf 3457321)) (node (node (lf 11342749859) (lf 900822190524940316) (lf 11342749859) (lf 11342749859)) (node (lf 5839167571) (lf 720650709317566472) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 127557308317776) (lf 2007267) (lf 2007267)) (lf 3375461)) (node (node (lf 12886327464) (lf 1117018065336205412) (lf 12886327464) (lf 12886327464)) (node (lf 12839492372788973043740) (lf 9445804897225986129928) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 8781695102167609573408) (lf 16846119099) (lf 16846119099)) (lf 1597552))))) (node (node (node (node (node (lf 141839281831942) (lf 17047249022) (lf 141839281831942) (lf 141839281831942)) (node (lf 1482931) (lf 8265105231896812109908) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 846753699786244108) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727732019261) (lf 8191246171619522560036) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10109185075051814371347) (lf 1026937276360065108) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 68723839311925) (lf 990868891822161932) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564843680) (lf 8781587004781436207116) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 116061638510497148122693696)) (node (node (lf 990895282651873420) (lf 15302459492) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 127008023044231) (lf 936836688792412192) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 1071971067906097166) (lf 136904835670185) (lf 136904835670185)) (lf 3326251)) (node (node (lf 8412526037914533249156) (lf 954873082634993692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430150867) (lf 990866690986328072) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 127558113624156) (lf 2056419) (lf 2056419)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 963856091493089308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515699) (lf 9372081013107238862932) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 122055186694156) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719037) (lf 9445804912619148918820) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253401) (lf 1117019164512288870) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 974862) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 9445804899425009385484) (lf 7315693605) (lf 7315693605)) (lf 1157563659344150720)) (node (node (lf 122608365609119) (lf 16912449648) (lf 122608365609119) (lf 122608365609119)) (node (lf 876623) (lf 936857586157355078) (lf 876623) (lf 876623)) (node (lf 16846282987) (lf 114359544709146) (lf 16846282987) (lf 16846282987)) (lf 3440961)) (node (node (lf 89464347826474012186542088) (lf 8486529186987256873000) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5839151175) (lf 140746616209416) (lf 5839151175) (lf 5839151175)) (node (lf 7852433461) (lf 8560009910810986151962) (lf 7852433461) (lf 7852433461)) (lf 3424627))) (node (node (node (lf 13355901063) (lf 1116999921246863400) (lf 13355901063) (lf 13355901063)) (node (lf 3825639465) (lf 98415417606152) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 6936696424625011425292) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 9445723872015111913552) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10404224882845128286226) (lf 102265050841116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1581121) (lf 130853897093134) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 990876586591076366) (lf 128108608643271) (lf 128108608643271)) (lf 3260685)) (node (node (lf 10625756967207516225564) (lf 954873082366558232) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15906611405) (lf 1044957166320730163) (lf 15906611405) (lf 15906611405)) (node (lf 62129856897071) (lf 140748226822176) (lf 62129856897071) (lf 62129856897071)) (lf 3195211)) (node (node (lf 163834346553378) (lf 1135017069340753972) (lf 163834346553378) (lf 163834346553378)) (node (lf 6510256153) (lf 8191093033839028895752) (lf 6510256153) (lf 6510256153)) (node (lf 2089207) (lf 8560289133987883630618) (lf 2089207) (lf 2089207)) (lf 3359103))) (node (node (node (lf 7379454317793297612932) (lf 1116994971498381370) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094124059) (lf 1112473779751305228) (lf 4094124059) (lf 4094124059)) (node (lf 8657838161) (lf 8781388846397831544844) (lf 8657838161) (lf 8657838161)) (lf 70927023841377)) (node (node (lf 51129237069837) (lf 102266661453876) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197695649) (lf 15570108467) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243881) (lf 999889283538255886) (lf 62129454243881) (lf 62129454243881)) (lf 3440927)) (node (node (lf 1335331) (lf 9372062965723380514840) (lf 1335331) (lf 1335331)) (node (lf 184724396580942) (lf 6051162634893771505672) (lf 184724396580942) (lf 184724396580942)) (node (lf 70926084202577) (lf 130854501072956) (lf 70926084202577) (lf 70926084202577)) (lf 3195229)) (node (node (lf 7449600047) (lf 9298167925027583557696) (lf 7449600047) (lf 7449600047)) (node (lf 14832853147) (lf 8191345235418162102280) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 7674737335355692335136) (lf 8389615675) (lf 8389615675)) (lf 13087752250)))) (node (node (node (node (lf 1335429) (lf 954870333587488792) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337380) (lf 9298122900026426048596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053717661) (lf 999876089398542348) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889361469) (lf 8191291207615796346916) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1237015) (lf 1135023663659057236) (lf 1237015) (lf 1237015)) (node (lf 11658900736126696718364) (lf 1044912086343639052) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15504023779) (lf 8707854071681992327180) (lf 15504023779) (lf 15504023779)) (lf 141304359002337)) (node (node (lf 52229017165851) (lf 17047289982) (lf 52229017165851) (lf 52229017165851)) (node (lf 8486466154191170060422) (lf 1044933530578911264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020815994978472) (lf 1153042459476590606) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391797)) (node (node (lf 6912598055) (lf 9297996769550045495326) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 1152996279987585032) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 127558247841886) (lf 1859763) (lf 1859763)) (lf 3195245))) (node (node (node (lf 90169349832837) (lf 1116999920441557020) (lf 90169349832837) (lf 90169349832837)) (node (lf 2023609) (lf 9298185957018279116896) (lf 2023609) (lf 2023609)) (node (lf 105784551419033653416149022) (lf 140746884644876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104127525053) (lf 8560280145480326545468) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88520954929289) (lf 138551552344176) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228243487) (lf 87968916439054) (lf 4228243487) (lf 4228243487)) (node (lf 134706081112293) (lf 12616957966) (lf 134706081112293) (lf 134706081112293)) (lf 3252619)) (node (node (lf 999903581619609750) (lf 139654889193596) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1794253) (lf 999907980940656710) (lf 1794253) (lf 1794253)) (node (lf 68726792478821) (lf 129752707727386) (lf 68726792478821) (lf 68726792478821)) (lf 3195205)) (node (node (lf 15637749927) (lf 9150620980841263448104) (lf 15637749927) (lf 15637749927)) (node (lf 1108007568553951430) (lf 8191047997842755108872) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114357) (lf 8707601877799440515098) (lf 16712114357) (lf 16712114357)) (lf 3375481))) (node (node (node (lf 145137145552902) (lf 963877534318641198) (lf 145137145552902) (lf 145137145552902)) (node (lf 8120705081) (lf 16577003528) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051105) (lf 8191075021639542636556) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887615) (lf 8707908152260916215888) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10404369013426501148690) (lf 102265185058846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11806492703664705601592) (lf 12013797408) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143526599) (lf 738678302235164686) (lf 131407143526599) (lf 131407143526599)) (lf 3211535)) (node (node (lf 123705863954585) (lf 8412670144302153367576) (lf 123705863954585) (lf 123705863954585)) (node (lf 6376005711) (lf 1112519964743286878) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567638062) (lf 120957285662756) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342667)) (node (node (lf 1941669) (lf 864793390553235514) (lf 1941669) (lf 1941669)) (node (lf 1549304248956272664) (lf 7305757404690416893960) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8658034793) (lf 7305649331493499338784) (lf 8658034793) (lf 8658034793)) (lf 3539327))) (node (node (node (lf 1269899) (lf 1035935129564659776) (lf 1269899) (lf 1269899)) (node (lf 855787295844221082) (lf 738667308125552652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025212113) (lf 8560136003903971360780) (lf 123710025212113) (lf 123710025212113)) (lf 70927023743073)) (node (node (lf 51131384602653) (lf 138550545711156) (lf 51131384602653) (lf 51131384602653)) (node (lf 1728707) (lf 15839158380) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 1153011673150554126) (lf 66527500738601) (lf 66527500738601)) (lf 3178789)) (node (node (lf 15235063971) (lf 9150296715071022415900) (lf 15235063971) (lf 15235063971)) (node (lf 184725470445649) (lf 8117197971152999383048) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084153425) (lf 122059079008326) (lf 70926084153425) (lf 70926084153425)) (lf 3162463)) (node (node (lf 16040452263) (lf 1026937276695609428) (lf 16040452263) (lf 16040452263)) (node (lf 1810525) (lf 9445723832432693313544) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8560226086891635212320) (lf 16980599019) (lf 16980599019)) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 756690508633669660) (lf 1335431) (lf 1335431)) (node (lf 9002857885867424759972) (lf 8486529211176512684116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9298167940976811278492) (lf 1152998479010840588) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658419772) (lf 8707854084876131860516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893331) (lf 1135030264486920288) (lf 10268893331) (lf 10268893331)) (node (lf 16980091067) (lf 1062947927746248716) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 8707863078881247084556) (lf 1876069) (lf 1876069)) (lf 141304358772929)) (node (node (lf 52228882915343) (lf 15033303136) (lf 52228882915343) (lf 52228882915343)) (node (lf 128106595147913) (lf 1153019921635999776) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 1071984262045827086) (lf 893035) (lf 893035)) (lf 3408183)) (node (node (lf 15503515783) (lf 1116979577060458526) (lf 15503515783) (lf 15503515783)) (node (lf 6241820755) (lf 103363220307976) (lf 6241820755) (lf 6241820755)) (node (lf 8389599349) (lf 130857453863016) (lf 8389599349) (lf 8389599349)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 837756401438113822) (lf 4764803079) (lf 4764803079)) (node (lf 1564839) (lf 1135032458745348196) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 7305604284502109274124) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513899808129212) (lf 8707854103567829532742) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101165338640520) (lf 86871619387416) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575583) (lf 108859637678094) (lf 12953575583) (lf 12953575583)) (node (lf 1099005867797004452) (lf 14898937870) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3383707)) (node (node (lf 35736342749213) (lf 9150287705672744402968) (lf 35736342749213) (lf 35736342749213)) (node (lf 1925315) (lf 999913478498795600) (lf 1925315) (lf 1925315)) (node (lf 1639378441600868458) (lf 103364830920736) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342661)) (node (node (lf 128104447385737) (lf 900822192135553076) (lf 128104447385737) (lf 128104447385737)) (node (lf 9076798001593970114710) (lf 7305631303900850290696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 8560136011600552755226) (lf 16443547861) (lf 16443547861)) (lf 3473785))) (node (node (node (lf 110511187370119) (lf 878307492533633076) (lf 110511187370119) (lf 110511187370119)) (node (lf 16711622837) (lf 1112503466297262088) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 9445453618654073847820) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099734106334) (lf 8781650099156684619868) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8043618172539944263818) (lf 13423149096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575585) (lf 13288128563) (lf 12953575585) (lf 12953575585)) (node (lf 9076843046387410583718) (lf 1044923081459761166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326223)) (node (node (lf 123708011454621) (lf 9371900836136794882072) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449731143) (lf 1071984262649856104) (lf 7449731143) (lf 7449731143)) (node (lf 139654017663150) (lf 130852890460196) (lf 139654017663150) (lf 139654017663150)) (lf 3293521)) (node (node (lf 12684927117) (lf 1035930176393625658) (lf 12684927117) (lf 12684927117)) (node (lf 8255152219) (lf 7674737322161552801800) (lf 8255152219) (lf 8255152219)) (node (lf 141303956185273) (lf 8560027928508030550048) (lf 141303956185273) (lf 141303956185273)) (lf 10470121500))) (node (node (node (lf 17985404941) (lf 116561655914580) (lf 17985404941) (lf 17985404941)) (node (lf 1126004372998078618) (lf 846775145632071692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025113761) (lf 8191246158425383026700) (lf 123710025113761) (lf 123710025113761)) (lf 70926889525345)) (node (node (lf 121506840682651) (lf 138550948364346) (lf 121506840682651) (lf 121506840682651)) (node (lf 2654308) (lf 17181335680) (lf 2654308) (lf 2654308)) (node (lf 13282196226605860028456) (lf 1071960072789655566) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375401)) (node (node (lf 55528894308389) (lf 900818891990007836) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027423944) (lf 8781280757807751200776) (lf 14027423944) (lf 14027423944)) (node (lf 1007715) (lf 140750776959046) (lf 1007715) (lf 1007715)) (lf 3318163)) (node (node (lf 1581231) (lf 1144030867007455316) (lf 1581231) (lf 1581231)) (node (lf 12839492374438441861204) (lf 8707908112678497615880) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 8560289137286418513952) (lf 17114816731) (lf 17114816731)) (lf 15301959780)))) (node (node (node (node (lf 1597579) (lf 864776899690758172) (lf 1597579) (lf 1597579)) (node (lf 466983) (lf 1035944470044786772) (lf 466983) (lf 466983)) (node (lf 53332690034775) (lf 103363488743436) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224768189) (lf 8781650068370359042084) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 14429642899) (lf 1117018065000661092) (lf 14429642899) (lf 14429642899)) (node (lf 16980091037) (lf 1153019920293822476) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 8781695091172493295628) (lf 7315726437) (lf 7315726437)) (lf 141303956119745)) (node (node (lf 88521357615255) (lf 136354743648356) (lf 88521357615255) (lf 88521357615255)) (node (lf 1044949476249747592) (lf 1062947929356861476) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 87971265249306) (lf 16040960235) (lf 16040960235)) (lf 3440955)) (node (node (lf 31338833158153) (lf 1117002670025932840) (lf 31338833158153) (lf 31338833158153)) (node (lf 16376307922) (lf 122054918258696) (lf 16376307922) (lf 16376307922)) (node (lf 8389566565) (lf 140753461313646) (lf 8389566565) (lf 8389566565)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 878307491728326696) (lf 4765048839) (lf 4765048839)) (node (lf 2023575) (lf 1144052852273938544) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479638) (lf 8559982881516640485388) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023726687) (lf 9445804931310846591046) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 32437673631771) (lf 125354526933016) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 120958292295694) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616135) (lf 17180917774) (lf 61029942616135) (lf 61029942616135)) (lf 3326217)) (node (node (lf 53330676293663) (lf 8265006119719660945432) (lf 53330676293663) (lf 53330676293663)) (node (lf 1053962173263921290) (lf 999920075568562268) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16980484325) (lf 122056528871456) (lf 16980484325) (lf 16980484325)) (lf 3260743)) (node (node (lf 8560118005452542083208) (lf 8412580087702768582708) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8120967255) (lf 8707583853505326350344) (lf 8120967255) (lf 8120967255)) (node (lf 1040503) (lf 8560226083593100328986) (lf 1040503) (lf 1040503)) (lf 3375485))) (node (node (node (lf 110512261243017) (lf 1144021519816441908) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622825) (lf 135799081385996) (lf 16711622825) (lf 16711622825)) (node (lf 6510321697) (lf 8117306059743079727116) (lf 6510321697) (lf 6510321697)) (node (lf 9408965512754617893054) (lf 8781695136252470034526) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18143888236557) (lf 11275206696) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559201) (lf 13959618640) (lf 12953559201) (lf 12953559201)) (node (lf 62129454243941) (lf 846766893925957646) (lf 62129454243941) (lf 62129454243941)) (lf 3277083)) (node (node (lf 8265006124671624773784) (lf 9298122867041077215256) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7449731087) (lf 630578715562180616) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202605) (lf 120958896275516) (lf 70926084202605) (lf 70926084202605)) (lf 3277145)) (node (node (lf 1433647) (lf 1144024269400817728) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 8117504215927661133832) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 7305757417884556427296) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 13087604776))) (node (node (node (lf 1216014782356905990) (lf 13423370352) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 68723839311931) (lf 936847138179645452) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474209) (lf 9445624755439914237964) (lf 141302345474209) (lf 141302345474209)) (lf 70926621089857)) (node (node (lf 121508719763613) (lf 138551351017536) (lf 121508719763613) (lf 121508719763613)) (node (lf 1468220762757849094) (lf 1062947928685772826) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 128108608430249) (lf 1071965570347876366) (lf 128108608430249) (lf 128108608430249)) (lf 3162411)) (node (node (lf 11342749829) (lf 9297996768450533867548) (lf 11342749829) (lf 11342749829)) (node (lf 6107603027) (lf 738665108095483912) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 129756331606096) (lf 2007251) (lf 2007251)) (lf 3391845)) (node (node (lf 434227) (lf 126457259884646) (lf 434227) (lf 434227)) (node (lf 12839492374438441811996) (lf 9395355660) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9372081034554964132026) (lf 9445777888822361391136) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 16644137080))))))
set_option maxRecDepth 524288 in
private def p25775 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30d40718c6c9b43368406f80ed1b6936866f080e71b411b0e3de86c29f1b02cc4604f81868a3e027c5c2ef067d09ce10482728ed71dac3cb87329f130f842094f878bee196a7b4c6150a6d1bfe7b486fe9f0b1b0c3de86bb1b4b02ac0274c31986203ac07080ef187530c66d280f101d230c26d2cc4d01ca36927c1c60d0c2a343a7c0c46f06f13dfe1a283788f0f1ed43c34f7d8d4618e42d486a49ef711e432686a28f4b1e942bc4f79819a00140e34f7781c230e27bac49f1d553dce22f83f89ee302ac02a4f6f87f23db63b387528f1f1e3c3de87529e633cc403a4f6b87323bda05cc09901710e1e2e583869ed31eec3964f4588de3d12138c20904e13c5e1f08f168ddb1c8c3764f67867e3d9629385250b250b6e16d82410bae1a9a7b1c3991ec311741fb4f5f868211f41ba4f5d868a3d6e23b83788c4f11e431346558caa110a7acc02b016206d40354f578c9a155a7aac5f304e13d4e17885929ea300a403d4f4f8156052a7a6c44d07f53d2e24083789e930d047a3c47d06f13d161a083789e8711d41bc4f418e461b2a6b7c34f1add1bae3cb86ea8ecf1ef43b343b38b960eca79fcea507f53cf61f084429e770f84326847108853ce6230836e9e6f11b41b74f358b6618ca799c46706dd3cc636587230eb20dba797c0fd00f53cb62e585c708893cae2e585c7087d1356119858f09a93ca61988f278992155227ac4f505ed3c962ea85928dbf1e5c36f46278c9a110a30fc45b18190b9e30f86270b250b6e16d82e704813c8e19683331e43083410580269ce739cc29b4e4d88b6322a229c4531c9a114422d8e589c9b114c72384491c99114e229846708ba390212ec06500c6097405a4f1f831a05fa3cac7770f293c7604f83b09da3171c15f8ed08cb7171c32d4f1b840e095410c4f19809e1b3636687bb0d71200e116822902611ffe40187fe9e2f11cc20b4f15806601d436187bd0d76013a3a7c74f06553c4e1b38f1185ea3c3e39787529e1b01d41b38f0b8d961c8c3ac45dd8b8a17721d1c5c507453c2603a86c500a21af63d686bc8bc317142f04f078f7a1e3a748c5c51d213c161308e909e07026405a426b840209aa780c22d045204a23e3c7c90f8d176e2e2825f0bb53bfe1ee811701913bf61cc82f49deb3bd403a4efb8d9e1cbe3de872e9def3bdc03943a38a0e0e8a1c3c0a1070e0eca77cc0751def0bd477ac6cb0e461cda3f4c73d0f5a1b423e2c76f0f761d42394c7290e561f12388c7b50e211c763e4871c8fb71f5c3f487da9de7064426b4ef181be34c2777c4ab0b253bb62e285030bb53bae16185549d13068c1128e890ded12c625881869dd303c46b14edf857e3b7a108c1ff04213b9e2e385ed0cad1fa609b87e89dc701bc0368ee31dce309c06f8d2a9dcf01bc08a810f19513b9640f867f10553b8e0378cab1a7e3b8608b8d1e9007200c33a87e88dfb1e8437e4edf80de3b7610485f904ed3b6e39387b38f6a1eca10ec20704391ec637e87a10f6d04b638787b0825704ac11c812c9db3051436187bd0dd13b5e2c38630887b0b1421e4ed59a46039c6af46b58d6a1ca221ec06f014210f23d1c5c50b563b4c11585da8d6f1adc3d185789da7123c26b470f8f821c3a768c5f90cb51c5635b871504493b3e39386fb8f6a1bea3c1c7c90f051e7e3d0879e9d9b03b468f4ecb8b160902166c72505993b262e382c30cb619742c58ec783de0902762c5ed0c623b0e0e986349d83039c06f8d3c887b10f40984ebf8412171c2fc8592842f081c10b421b840e086a75ec7830f921bda75dc5170a6d3ae62f686589d6f027405b4eb582da0662759c387073d18ee1f380d4842b081c10a46378c7615ec31b4945841217cc13a49438b8a16ac4ac426f841209ba4a0c943128214c44a249618b8a258225dc5c90326124c26a44b5896a15f425d40bb873232d2059c0bb045a02ca51dc229046e06fa4f4c9e9147619a451e478b8b6e12ca0a6c6970572196a05cc259029a02e2172c2e505b2090227ac73509ea1ac6358878a92c73aa475687918f221cc63d687308eb7096c2f047098e5e1ef43ad41ed83da089438487b50e310c36176830c92bb17141d1c25f0bc10e761ce857f07451c2e2bd85890735191e2df82b10c8e07b43e687a10e15256612f85de92a725644a9895d0772258a4b3c2610bc1258613085de92b3252c4ac83bb1299252e1df83c51295255e4b389610776255a758c5ab0bb13abe3dd86fe9d5b127c17b4eab80ea1abe36286af0e620bda754c49f0a693a9e3638ea58f2e1daa751c4a705ed3a860d080508e0b1ac43824e9f8a3e0cfa74ec2f702f63a6e39a86f58eee1bd2380c7bd0e013a660408e759cea1c0274bc3eb067d39c673880749d2b185429c4e93806e0142748c5a90bb93a3e00b800f1d1b06f403247398f761ce2745c2250e1a3a263e487149d0f06c40324e85807a0202741c1b700c93a061a183769cff020473ec327038539ee3608e798f761b3273bc0af04811b6e3dd86da9ceb1ef43674e738f2a1ddc3644e7182f21b14379c7ad0de509ce15f85f904e539be153813f05a528e62e385511363065426d49af936228e427689ae9363137c27189b09cdb137c50149bf8496093c4df4e6b89be122c2544e69813a0ec20d7c1bb035e0902733c24504f60b3a0bfc48b098505f60be817f004d) (q (ReplayFast.packedGroup 6 0x155a83ac6d70e9d41ce17b87350e6e1bd435f81790006014274dce9b02f141c61cc8f7305571dac17a41ed855607b217cc4a705f141be28b86d8a0db00f41ac807ea0d71cf43a250699d4a3dca3bcc455022a0d7401e83a9085e1de4833c6d720651b4e05586d2a0cb19342a950638a2e070a830c34901f201ea82fc24b0b7941760f48e84a0b71bfc17b5059882e104c2d985ef0b25415e08587d2a0ab0b1c0fe50539f5e39d4742505187720bfa369c0330da53dce1cc8f728e13064c2498170879b0bd438483cca09f0d6c36c504d81be0f74087842f0ee21dcc36e873d0192000417f504b81da3daa1c7c38f07653ef66f0803706aa0ea47de504987c21042823c10f07ba0322822c51d03853c761ab8f1c9d7b063475e8796a0871ef406d504181b640fe3de84449f0b00cc7c2503d802e061a81dc7150dee06a281cc64d09113a7e1768e9e8da7045422a9033028a1bac36950378d7239e4819503580920902819c35d022a01fa818c06f068e147c74b902f85e23ff2816c5130a8e14d2815c51f1d2f01bc74b502983423a4a813c0ab1cd9409624f86af8d5e01ca811c44d07ed39fe0b48e7ea04300a403d501f8992142a187c4cd061d400e2d79002a0330ea480c501d86ba045c041501b88fe105a80cc357097e0bf280bc4a31d5540563618074a027148c2908592843b16e410e50118602077c25e8554a01f1cf43b4500d87520bfa7d7c51d02d23eba805cda30b26148c19f5009892e0bda7edc3571fb5401e0cd8050a00b147c793500384ae1772800c3010fd23a127ffc1a11fba3e940284ffd868e15043168f8b8c42368c7c585929ff70aec3a54ff9835a01827fbc6230b253fd61a38ff38c5215027f8c6c90d821e9e3828e790f4d3fbe00180809fdb1b0403c45f9806e155425e8300857f0afc2fc865e9ddf12bc777474989521dfc3a44feb9cfa1f227f4c68d0c693f9e1af81e90f9116ee2dd8f1a9cef02c473b4fe5875a02927e4c3d51f913f8e7a080729fc33f7c17a4fdb89463f6a7efc7390e593f7625182f69fb70bdc25f872d0e720c027ecc42f1faf1dd439f4fd58d8601ca7e9c7311df93f46326843e9f9f048406c8fcd84e21d2c2c4857b073e10627e5c16903850c2626483089f9311241fc4fc7808a009a7e2c3390c4d3f0e36780809f83145c38c4fbf9f4a0bda7dec6b90e720bfa256c4ad03853eee7cb8060895b1c1c3a7416f82de12b27dcc2e902c53ede3bb87849f6b13b40284fb38b120eca7d8c1bd03f93ebe0f481c29f5b0ba40fe4fab87d6189a7d4c0af03593d5611287ca9e3f0f6436c4f1d897e0c0277fc3010a9a1d063cc87409ccf00ac7334e6d8066013a733c1b100c1252e1d487ac8fa700cc03f44ad895a1f4626284948f9300cc04047c1899606623dec5f9057e09c23ddc1171dfe1ed6000807e8373132418641ad835a06e412047ad807a0bfa3d5c0330d821ea673c80808f4f02043d2c00303851e861a683688f2f170478f45d18796252a0bfc5c102fd130e2e084c28b7b16f42e846458b7e1912321c5bf0c851e062708e6c841f07fc107421383fe084a3bdc2a31ccd1d2e1048f548e471ed43a542258f6a0892359c7230d651c1e39187068dc71c8c37146d78e461b5a38cc7bd0e31001e3de80068de31ef437843df8ef60f7a3bfc7a10f011dde3e087a4810f1f04043476f8f821dfa372c7c90dc91d8e3bb87d28e431ddc39047618f2e1f423afc7970ebd1ab63d686ac8ebb1eb43ae473d8f5a1cf236cc7bb0db11aa63dd86a88e9b1eec3b745798f5615e23a5c7a70af11d263d4857887bf1d8c1ef47478ec20f7a195c74b06551d163a4832a8e331d1c19547178e9a0caa36cc7450655089638c82248d571c5c11240878db2021a003c6ab000d1ace35980068d5b1ab400346a98d52001a782c0f300f60cbc06a4e8586b23a12779c5c51e093bb62e48ef29da70e3c78e4eb98b8e3ae212fc25f1dd91e8e27c87a29d631724769414d8b8e053231dc06f0c75259e2e289669cd31714758475b8b8a1d6a4acc5c512b1035e03780d681a701bc06940d980de036206dc06f01b50c46176831086130bb418446578b8e195a13bc20904ed09d610482748cbf171c32f46598b8e196206ac06f01a90e4617783908bbf17142ef45d98b8a176232ec5c70cb90236106808c8433081c10c44d78b92135a4d8c5c91361136e2e484da89a7172426944d98b921362187c2ed061d0c2e176830a892b0bc424a4171841605c203dc06d00f5250e2e58e68875f172c1d743b78b960eda1d8c5cb07610ed62e583b489ab161426a45038a06250a7d3c39308251dd63cb877489ef173c27b4fa58e5e1aea7d1c4c70b25368e1f28da29f430ea419582ff0e8e1ef439d47998eee1e627cfc4a71d553e7635d86cf009e01fc053810b02b93e5e0208f969f370b5c0f881fc9f3312f42854f9780860902797c06d06923cba7cac5130a9d3a26028804f04a23a227c9c3e108e6110275ecebd03453e4617b87910a693d46036834901fa3d4235fc7230d7d1b2e36587230eb20da2035c1bd00d301a4004806a9f1f0d0423d83789eef18541fd4de1806e36926d1c3e30b25312e7b285528e571cac0758f768e57312c0728da28dc31c14370471b844a1cac38d46dd8f7a1b726dac50f0a1a123c26d4da18ba61a9a61acda1188e) (ReplayFast.packedGroup 6 0x17c40d1519184ae177a8c7c2570b5e085a8c6c3590dbd3b96772882ca317077c0fe5189857609ba8c3c7310e89461617682ef1199460e3fa87f3004d46063468e90a2ff16b44b0517d8ca2049c221517b8746259c030517988b60daa8bac3e122e945de085910ca2eb11bc221512786ba449a8b9c5931eca0bc4862517188c60daa8b7c04500c945b613381c6a2d70e941885169807a3c728b3c51d1e3d3db67b683faa2cb0cdc01340398072044403f51638f32153a3cdc54d0e0f1c1c3cd5161862a457e022830ca2bb0d4c0198369212201428adc34901f24082044c089023e0352882c44b220945660f49118a2af0d442b0836a8f5b0d643d6474988d202ac855451b8a26146c3a450118a3e0d1c8628f87067d1c5e77d8eac8dbf00f473c873920220202195c51704ce0cac38b86df0e0a033400290daa0cf252c01e90670e85455601b83a91fb20bfa8a9c3d901c603227bbc0ef089e0f547bb51518f1e14d28a7c46706cd1eb639c8e79007a1eb403f9149874a440285ed0bd02fd3ffe0198ffea28b00dc1804055a28a36048a483411e8e01527d3c0dd1f4d01568a28d81229201546ba83551e8a364a02acd45229e2e9405980ab22a630b48a88d97039a355c7ee81a10e6e1afc02a5151815645148a88d80a2a735148a78ba5015602cc8a28d8122a2365c7ba8d9b22a602ac03986af0d8a1af402a84ed1181454e07581d31acd454618988b8a29f45146c091490682452e18a8376a29345246ba835919791dae17a876b07ed45268a48d9306ba32f28a4cd8b22960e748a48c2d229b0e6477c5149a292453c8a28d8108ee453212ec045062a018c185809d04b945366a291451b020d14192807b01ba41c28a4cd9b228a36048a6844708ee11d46a28d9f0c1645446168029005a2e940598d5701560e642539149129e0c4c25a5151864a03b41fd8fe39fc61db28a6c399229e45321bac31306e9453e8a28f7f1b01453677c8c2ca29745146c083431b160e741cc914b062a0c4c6cb82f50e661d7c7ad8ba51a8a02cc22f80ab129a0f4423a85cf1b3d452e8a28e811b0145266a28ba5016602ac4a3439187d60eac04583908ed31da48a3c73105e5422e1f08471211507b60f681c6a28b0d4c65e514386a2364a187c34520410126024830ea06b011c81a51418f761b0289fc56f06dd0db6233836ca27b00cc1a98f199e321f4a89dc0df00e544e612c82ea919b02741d9428f82ee0a3a465c8cd11920eec46550ab80660d4c81ed0ab009d0026004903ca26f3abc0e05135869a44ce2348366a26311641b3512fa07a0182896c3590f5944ae223912986a60d9a893c1170fa5449620391238b6618c2890c43b058a197268acd1519d2127c6754d158946129c68a511f861a0eca88ec45106cd36863128da081373efc02740978136025c013511b86a6020288cc35300663c64040511781fe18ac20a501d8ea20da23ddc6db1cf20d743dd44ab8956368a7ead01d1faa1b3a88ac033007a2daa889c09f004d4446267831098c7318c2538c9ca21f18942db8414a21b00cc03e510b86a6020a884c2270bbd274e01e835901090a06145828113a5441e2289105869e0db282fc35306d13bee78783689453167482f47bf8f661e7238ec71d0f7d285619c8a0d8b92171c2a94a0780660142501c0470619254e1798efb1d0917464a985d114060f041de8a14940728341e38a288ba30f242e883c3140d267e2628da29337266c4cf89fb09de280a4cfc4ed09e227f24cdc99d133e13ac4cd51038a260d4436c510182161102834d0690d8d43fe1cc83f6a1fb011418550fb87aa0d3c38c50f98d8a1b0c398875305ea0d9c1c984470829106e01e8300882b1054197841aa1ef0d1403d50f588b60d9a879c34506ed43c675283fe9ce739cc03c463b81ee18ea877c3eb02461102876ce771ff143ae3b583fca1d30c541ba50e784ce1d3c38381c4a09b0d541d4904ca1cb0e64871c2f50ed60fe2870cf0b06d53f3e7e780d4a1bf00cc86ec7c900fe014402782af0126062c74450db8a2e071a86cc03705fd3c4e22d83991e25435e32e8657045243562bd85dc829b17b421c814c9d9f0fac06b45f19d9e0b4a2f7c5ef0be20cfa869c2b10c854346270817ea19f0c5c02281b8a19b0d2407e841292b31a9435185a912b11f162f28642885b1f1421650cb86a60da484c8080a19317b432d50c786860dca7a6c3d51e9941d608b83dd20ea01fa75ec6c50d861cc47518ebd05ed43161f0833ea1870d442b28368a18319342ac50bf9e3a159484387a0a17b05ac0c781c29d7b00dc35d873b009e014418082511d7942ee28f8540a05f147c817833ea1731bf438946f983461be425450b781ee0f9c209476f9cd61be63b786f8a16b16f476d82cea16711c47e850b1a1320d9a857c0ed00e542b61a684691bc242ae8488366a153048c0ae50a78656429675283f6a147171428450a18d5a1b1284dc0f72135427e314847f082e427619c8540a137048c0b0509786a6425c1b350998dae1d6284bc7511cf21f4a84ac10d00fd424e2318366a1231afc3ac508f800e423604386aa9ce30684738508b8c52104283dc35320f542260b48178a10f1cf43aa50859e1601ca841c7950eae0da2840c7a120ff3c2c03a507d87b21c6283dc34d19e13d9e1768f66a0f31cbc17a50778a3e))) (q (ReplayFast.packedGroup 6 0x11cc79e52c1869e114478652bf88d20d3478640d781ee035a148c16105660a443a552bd9f3e3532708ceab094e127c708441f87ce036a01fc56b0ac23aac03a8ef91e1a129424c852b0d821b6439c837f07b6107c3bb82ff05fa1e1401f84c28a370d3475e45198a32146a95dc4a31d354ae63978ea2a56f15ac4b152b5892e3aaa741c02b1d054ace0019062a5630d6c91552ad9dfa0f6495652af88e60f8432a52ada53e1cb2955c5510a1149862b09260a5530d4478952a788b60e647888364a54b077c93251a387aa0d3c308cfc10c211c7e843900c8c231d4c8e8452f8732116c88387530a5e43ea2ddc5bb043216d420a41b5805602c40da46058c0a184413591a30e3d1e4617b85398f2214e2951c739238d411e36e9046a5433bf46bc529f8a260d5c36c529d81c60f64838465d8572197294dc3df0af14a660ef9262a2e718743129172a1e343c439952978bf609d2914c0e104ce48a294ac39908b6487a949c7530e5e0bd43aa86bd0ea21ce41a69291a1b24a3e1de91e6a51b0d34789528b9dfa381293cc0ab24f14a2677e8d88a50f144c29b528587322e72297c3290e5e1d9c179852f07ed4a0e1ee832aa50349946a6527f82da061a29dc7350f2a14ea93ec4a71d3549ee253849f1bad465e8cb8ea2a4f30e641e652778c9a11c43525261894e498293ac2070416061a939c31b121149c6103820b0b02163c25981869f6f0bf417f803f05ee0bd40bf85a5072a3eda937cf13191d49b675187310eaa44d2935c4991f6d49a61d4842ea4cf02641204efb9d460d3477d52659d461cd438292638a2e3f2a930c5131f21497e3a9872f24bb3a8c60e525b87b203a419552599e1e441a92bc60d0a6d0fe61ec83f8a4ab129c3fc43f981c60fe2929c0f907ce106275ac4cb1d6949463ca8538885f043c1ee842ea49f03e406bc3e701ad3b360758d3a9d833b047668d28a49b35f4925c4a31a99246e48d891d09ca247a924c0eb2489491e176831f0fd9491669e80f11a6d490e0728b9086db0d442b3836ca483250c2c88e7697eb112c2308bf4a47f0b7c1748d68a47b0e64571507fa0fe0da291dc4a302d23a6a91cc5c9062148de18d8064a08b05a4822500b868e402a91ac3470a820ce4208523386a215941b2523186ae4362917c51f1ead48b69019130a4570f7436c504f87aa1474827522987ba043c0655227a3960fea912c20d0412036202ac35100a9488e24b8ffc836b06d403052219d4a3f2290fc2f5243b3c3c1b7521b8ea6441290cd0e100e51b2e03a83510d95485e2bd8587096d48562e580a10481428e2e490a2a427128c8fb5211868e18bc07f8f16a41f18fc4944a4b94962a8a906cf0f23a13f4e7e98702a0eb0d7483a42d18cea0b428aac35522a9419e1ac9066a13f0d348494e8d868e427a125c3191d1904b6125812ca3630d147a5517d88f245f27f2c6732361252e1ac894a808f011c7f24087840a021a905c3191d1d46ce26f91b2a35f092c8d7441b86b2106a88bc47f222d3eae0918faa8f2f138c3cb4ef38d323bca0b7c52502dd3b4e2e58ed284bf16ac12f52098a3a071a903c353240924be49689010cea24ba902d20306d13a1e0228e86a4073c3c17b520186263a028ffc3191d0147f623b91d6a3f70c5474051f987ce03dc20b51f5829e18ea85acef30a1d3a1e18a8e8695db1d4c568c4692251292e5768a4b039e2b42576caed0402080c03a86c915af1c1486d4a4b840607fc85a817b1496128c5734a4ba3ea292c102820300ea1b2436087050d523ebc01e8ad715e547de17b8f0f218547d6102820300661aa43608074a3e706dc0345069a0d242ba56bd0cf15ad47c63968efca143081410190a100e53bae7758552a3df048416b8160a3db0c547af51eb86a63c4a38bc56b0e2d47a62b583689f4f0bd47d380728d670d4c102820300660da43598758a3cf00dc02751e5869a45127d4c3e701f61062031d1e500c63ea403251e58086010473b81ad00d1478e22a83a906aa10ba8f0c10b03be0212743c02b1d0d477e13085dca3bb0d4c87a51db8a561b628ecc3a521f90976014825c8de71bcc38151d786860de27e4c3991f914756018900c9f3b00cc7ce51d388020cfa8e8c34f08960d9a898c34f2261473e0cd85cd0a1d473601990329ce305a42518e709ea70bbc7a95037806640dc6d251cb864a0d9a8e4c3510ac20da221dc5550ab20b14293843b0cb5471e01b900ca38b06848ae4e9b9d360bda8e1c12301ad47061a99092a37f0d7403f51bd87260bd28ddc3d5209d46e6289855d0a6946de2b587a09ff70a5c7fd412da35e04b4514500d86aa40328dac09d016918662f38618986b167c2f385310c2d30c66188c34a367063c2a3817ea16b1bd436480748f87468c3e1459d849a13c42ce867f2169469e037806d234d46c62cb84f10b7908462d1821085a3093c2cb827f0bce0b443948616a35f167410751ad8b6a085a8d5c69b04b63a428d4cec50aa5469e602810d186546962d485d8a3471c4410851a180de01b45b1826716d146260379188a33f0b0c32e519d8576155a892c70b2249466e3e38642a33313f42a940cd9d5e1b6c0e281c10652001406651979e1e0daa0afc47302bd205e40b84f1105946563158416a327125c35741b9862606e28c8c5af23213fae3608e790d921c147f545f1849a) (q (ReplayFast.packedGroup 6 0x1e406e81611f1e042c4e98517038a2d5c7144bf99f1e361a5c3c35320fd2d1e73b8164956f014c55b8b471c220d4c38b8f9f1aa52d1e55b8cb30a52014c68a82f70e6a1c1437a8da3170e33a255bcb4500a60ba40d881fd0396077c5a38be91aba2adc6be45bb836200ac07b816523de02c473b85bb24fd2fa60ef823c968f0ba45a281b103fa077c0e58053168e35746828ab7893e145c17b87910e6a1cdc3828f41156d2d1e1748b45036207f40ef81cb00a62d1c17b87350e6e1c147a080791b4633d428b81c516af0a143c84b4780a6127c65c41eb86be00cc36086c51cf21af403f808103d6013a04cc09902c92d160298b45175a3dd48a68b4696933e6c7634b4785d235f4240807d1f1e2fa204cc09902c10276092837902c60cbc04e8440968b2eb40298b4506a61c5c7cf8b46968b3e7c5a24b4780ea1b1435e86c11cf20d4c9598af317f22d5c86f4b45968201d43608eab0d861d4c559835306ce1b1435e8e790e2e08f40f081e51742108e019807f009e042c21180931e762d1c5a48e88968301d436187530d8a1af43608e7906a61c5c1b38ef91d562acc1f88be916822d1486f4bad9dea2eb26d1c517256d2eb60298ead1971059e7ba92b31a2d014e0b38053175a368c5e7c2e9179d368e5f68d4c989718ac3514bed863208625d6c2e900a63ec40ef823d175a0ba40298bcfa54a3ec25d6c16719592eae39c894a970f145c7e5908903be066c7d64ab98a26158429b4a598a26158429a405382ce014c52bcf9f172929561af88ed83d20b6e7f88074843312041bd416d9e220da20b3c21908fe05b416d816706320dea0b3c2e903963ec40ef81b300561e9c23f8da1047a357417480cd02ce01e406e81611ad6349c085812313a635ec368873d1295059e01586c90d821b143828e790e62418c17b81671ad6125c0c389d31e36042c7dc42db84323e3c029816d04320b6c03a86c11cf21b2438288ed17ca07a4831835f1fdd23b69598ba485b70b6c1a08f4a85b705bc0d982e9039607f416d81df047a357216dc47f05d236840fe8f9b03be07bc11e8a5714aa145c0668da305b62eaa10cc16d0366014c174821909020dec0fe83130632072c52c81df090223b41cc82f50e5a1cdc73c8f4100f203740788161179e042c4e948ed83be12045e888ed019a2eb409183eb02c611048be8eb7045607ca52cc2e903fa077c240837b06320c4c7a5833123321934476839905ea1cdc7a0807901e22e5a476cbd917ce252c39d87430d861b5c03c89d301ba042c0b0421985d208647d881df229a08f46bc47a7862e45ba11ec35300ea3aac83f86c90d8214ac3d34219843208f41a980751d563be49598f0d20fe1b045f683f123b508660d982e9043208f68a68bde84330d4c03a8f0d20fe3aac77c86c10a56125c36c90a307a60fc452c80750d821ce41a98f0d088e3be496083b917ce44b43268fd117b21a9426483ab0ba6312a0b6c05302da12041bd831903962e0455e8f8f170d05b62f488ed196611fc174805315723ec40ef81cb02da0b040b080f7195e0334654416d85d2072c23f8fb1005636840d981f3047a08cc115816d00c608640c384970a024b3e35386012557145c3c8529ba56632f2476d29b0bd10b6e07b808904820b6c2eb860111da125c3c8529b88fe06cc02982e91d56125c8518b7b00563ec47cd81ef11da175c5528e771f752af61cc80f11ded2ae69598b8c956f07141428078920b0d8c2d8850e84cb066c844408f87323392029c08f00a609944824ab386a6476c82f4265806601d436286bd009e1b0c3a987311df209949504905811e17a605d8ef888430e64679437f83e2193c2ac43638a1e143424784b8811f023c174847f00fb01f403a41eb81260abc0f58e8884cb0f1c894408f9df20e4c88b852900e2077496785431df20e4c88b8eab0932129424b8f9f00ea1b1435e86c90e0a1b0423f83ef00a6137417481b31f3607f485181df03de23b42eb8265011e2424482850b0a560d8c2a884c90db23af4487837f15662adc67885e90842033494d48eda5561a92132ceab092e150c77c8393222e3e7c03a86c50d7a1b24382847f1b42013426e8661063a132428485d70a2e070c0e2800302d6013c028825103461bdc37d82190f061c9c0bf88ed0ef623e2047cd5d15722aec55e82410a2e070c0e2808f000605ac1328e88a59f014c03a86c30ea632cc8e48cbca5474a8c39640cd84ce03940668fec80a73e3c029518b8d861cbc7d3517780661aec36780510f920f460cd918a80a701d402982e909020dec7a58331233219342a18f9f0626137436086c51cf21af439892cf07a24a2c01981b3009e07f405381df22ee058a967c6c50e623af41ac83551dfa3422029c48105d201d4029807d8d821b140198e790d7a0144027819b014e07f40b181df021601f21e8ccf919f63bf41cc844907aa1ccc3af8ea51f920fdc06e860102ca1a9c05385cd07a146668cc86a480a7014c05d82f4a59b0cb41bc405389020dec1898cb109020ba439b8f4100f203740b280a70d7e00dc029819b09020ba406e816103fa0b040b28099009a07cc11580b6a597104420b839301ba3bda964c3991a794b1e1f380fb082d4b161a0847b06e541261a0846f20913cce2b68f32a5671584365528fa5663692918d28f24614b0e19189089e7b) (ReplayFast.packedGroup 6 0x127c2ae8f909fdb413c0788fec9fdf413c8f846ff8dfe41127e5c32106ed258e2b4851712c53e0e24f8d7c97f318345fc4f63a5463bf27acc4a70f213c8e22b83649c47129c24f8e22940713241848a030aa63bac1d885890cb53c6e1ae86d89e3310e42a94eb58f2a2ae202bc1b300561e9a029cf751d6a015c0298f491b0e38247b5405380ae014c78c8cb89a0f15a4754416782ce341a75ac1cb1d693c666be8ebd1b313c4681a83ad06213bd6289855f0a653ba623e8341082d3aee289855d0a653ad602b8e4797a63aaa704cee91b0d2f4e253849f1aa52d5e0198f1889630f541fb407d970a2d145c7405780ae12c403e4b4981e23632570c0750d8645da3c9c32f06ed0a8615081dc89633d247cf8ef51dfa353a03ec07d00ae014c7cf8d5887b7042c06b4265833649f203ec26500ae01f40de8ebd07b6357416f81fd03be4a021edcebd0c1a3aec6a6405784ca014c02b83db0f2612c45d380750d82367c73c8fe68f2706cc3c9854309ba2e9c03a8eab0856125c6bb89f58626407a3c9c1b31f360c64741806906ee010c1988a0d15ee39da1edc05704ca014c1ed84b1039614a47a486370f262e5c03a86c11cf227d47f38b4893eb157c4fa47938c1a1e4c2af8926896306cc18c920b00563a1c741837b1eb201a4021815903fa07cc11d8db5200612c42ee43db839614a42a18f490c6e0f6c5708b4989ba1e4c5cb80750856249c484860b062638a2570c3db039614a47a486370a8627d255ec3d517a527d626e8793172e01d42158eab0d8a14c439889a5062624324d2cefd1c511e4e26e860d0b7601d42158ef9121a0c4c3b0c3991ad916ee55e8b9c87b73d240d98f9b06323a0c1bd83771eb201a4021804108ee0cc40ac8a0d073a07f473b8ec90b0248f42ee89f713e619ac4fa424387c21eb2066ceb71a4d015e0d981cb04ca014c03e802b0f4e391c02b81b300561e9c78881cb1d7a357430680cd0e6a1e545fc8d80819b3af46ae860d05ee0bd424b8d811ad62b8456e855f0a260d7c01e853716ae1e343c98d270e721d84896894b20a20eec6bd868b08e60b1c2dd40579e2206cc0e58ebd1aba00ac3d38e47019a1cb439b87391e8201e406e80e5036600ac3d38d6b15c22b74693894b07ce02246bd805708e642a2066cf110366072c75e8d5d0c1a00ac3d38e4705ee0bd424b824308e60f840d990a30726072c6ae8f9b15ba0f6c0668d2701ee022402b8e0887b711cc1f08d5d01ba039420a8d270e96470a121c1b300561e9c7cd82f7092e428c6b582f5072a126425281cb1aba01340b984dd1af60d744a583a90e761b0c03c80dd01ca2b6c56f8add1a4e3f041f3808907b60ed435b86f700ae01847dd8015048603640d5874b1349015e01581b31f36018c05880571cee2d2475a4f119dea06cc01587a705ea360c03a83530d823c3439c83b9225a35da723ce471d7a3b1e6ae8abd1af13af62b68b869d6f03940664e479ad22af47238e3b156f01d41a9803d0d823c3477c873920a1027623b809c88430c4c1e8c47706f509961328f49156e014c75b842105be0f4475e860b195a129c75187910e660ca47528f6287a333942538ea30e6a1bd4382926307a2422275ec053197d108666f8d6919e610842538ea30c1611743c887330652429275bcf831d6e3aee25392aa9d6f2af46724ab7956e099229dc4a70a763a8a066c0790d921c84066826703be41541464e099f3603dc1f38415082605740b28331024607dc864855684cb099403e81bd00a600ac3d38e09039632ba739c7010385382665f8cb319621834233856d069a0d943a98f071d75023e17a8ea3011d2f36233856d06c92ade0e58bcd00f21b143988ab697f3157c9434bcd9e9232bc5d6c0f119692ade17a8f49017501f6029807d175a4af4342c07506a62e1c3628f0d1f3e3be42b686bd179a0f1c736426580a6026467184a71d461cd437a870500e2338c1328ce30a524a640fe82df03b902665a28f9f19dd01f602980990d0a137455b807d1b062e6c03a89091ad6157c21546858132014c6598cbf0ada2422215c3591d790266029831d01322eb403ecd831736072c6ae860d00fa2fe42af8d8080fb01d4362873125423aac24b81b30396357430684c90a12145c2e680750d8a1af473686c90ec61b0c3608ef9078e10ac6bd847300fa46ac48c442b9cf200cc1ae917700fe1b64163842b0d092fe603a86c90f2a3aea0f5c1eb00e92eb604c8cb296af18340728e72968b15b42338f308133014c04c8ab7970e15b403a86c50d7a0d4c7868ef9078e39b45d349178e621d541b6409981323bd417a80bb08e64b0465b409980a632fc2b68467122d016e18185d080a72d140298ab7175a0ba42408219062a2d5c5fc849f05ee1cd439687370e0a39e47a0807901ba02640b281610162015c02f805b021607f475b81df13a6352c7d78d7497f32d5c10c831509020ba45fc805f03fa077c03a86c10d8a39e43988ea31d0a382275bc2e903fa12047088f4b1e462d22708c5c50b8e1a925fcc2e902ca3ee406e810b00f21b043628e790e623a8c8368e0896af086418a848105d206c40fe81cb03be2d5c5fc849f05ee1cb439b8e791e8201e406e80f102c2042c4e98d5a97f32af46b14b5785d206c40fe81df0396086418a848117f2127c17b87350e5a1cdc3828e791e82)))) (q (q (ReplayFast.packedGroup 6 0x3be45558aaf19a60d3428b8f0d0e9e0ee48288fb7000617ac0e348f98c3a1a8a472c3b922591f261a083768f573b346ae440d80ea1b0c3a98f0d22520d34670429783de103207dc0fb01b20a5c7d444238396108a36fc5171a0d1a1603a86478d862bb22d7c2e11895108e7238391807e0e442948319037a0dec03485af084516ee2e485c50a19108e755842312110e4672392bd00ea1b0c3a98f9f072200fc9598ad119da433c95f8ce08723014c1c845af9de6241227bc7310eaa2b42206c1f104810dce8e082db9e1642ba01fcf75007d098e2b484f6811f03ac5cb403f807e023c5d0416f9d0a151c20d403f8c8e023c3d5803f039616ec5cb403f8c8e06cc01f808f16f63aac03a84970d921b043828e790db61ce428b88f9121a2e5c47282db06e607a40b7850b097a106c5cc84c9174905be755849700ea1b0439c8e790d921c148518313174a2e440b783e704c62e641ac906d08361b7c08584bd0a4e036c284800d0042083404581870b5e164a131c2630f7a436c2ac8557000612f42939033083609c45ed82bd22e90dce03a86c11cf23aac1a0868512e20dcc4d9840d0a6226d216dc34103be1f2474282db0d0a0d741b9846f17b524360e5864691f303ac0e58b9691cb043402747c9868210aa3d5c053011e2e4a342c31316f63a145cc464794ae023e7ba808e8a370d047e542dd85ba07f2215c31306ed023e04781c500ea1b1435e90271971108e298890c811f023c0d9803f1d56125c02984230856142c77c80ab0a3602cc78a84c9129202ec65e855f258a32fa215c4230626146a211c1b300ea1b04755849700a6108c28584bd0e7239e46558fe7083635142648d38884701d436286bd0d821ce477c8053062632ac69c84230855146e03a86c50d7a02ac6f08f151961108e9188d38811f01d47cf808f084633a21c8cf9f1a69023e01f80751d56125c28d86c50d7a409c03a86c50d7a3aac24b8f9f07223694018803719c20c2c1d286bd1ee2473c047451b8d8a1af43608e791f3e014c6678fe70066376c21580511b9e066c4fa44239f3e014c7c28dd6811f1d7439880ab011e0f3c1a0844706e50e461898de119c1026639b86bf1b4900fe7ba8099007e35f204cc03f01323dd45d041c580a635020b3d2c11bed02663e4803f0f5601d436187530d8e3a9436086db0d921c149598f750a363be41c980530846071489886471a3234440b38ac1158633f43268557067a0cc419c8527039633d4075809907221a146858471118f45cc965468588c61854913409999ea01c466482750132099c08588c71e760422211c0750d861d4c36286bd0d8239e47ba8eab25663e7c0298dfd19ae0d4c3428ebd22522acc5a081e103ca108c6ff47c9807e3dd40ef868519711eae75580530a5249ec68a864780ea1b0c3a986c11cf20d4c78a85f18fa604f489441eb86a61c5a04cc0e5009d01f695980531a89013e13390db000a031a01fc03f173600fc26e8cb31e2a013c05580751f3e014c5838b0b1bce07ac215404f807e014c0278cb3257a00cc03a86c50d7a01440cd8eab092e3e7c26e807d013205ae0558f1481332c1c58581eb1be501f626481fd0ab214240e5816b0572096c175403f809e014c03e8f9f01320d4c78685f1036607f4323846906a63c3477c8eab170e14ac03a8f410e9e0fc43608e791d7a4acc5e08bc314a2294c5db8bb920da00fc0858f3b1775191e755849700a63e7c95983531e1a17c40d98ebd08d22f040b58bc28be311a45d9409980a601f47cf804f16fa2dfc0d992b31d5601d45c684970d861d4c0fe81c522622e3c5c4816b013101f603e811186a63c5477c83c71e1901f67cf804f00a6137495980750d86146c3a9807d19c2334c67f81b32262071467d8d010133193418e88d711ca243c0c5864680fb01d436386eb1d56125c959805300fa06cc04c81fd03960b1c0b58cdb022233da0b5c4c90ab21a54284409980fa06cc03a86c30ea61b1c3758053013207f40e582c7038a35a4088c0eb08d23d3a04ccf3319b901f603a86c30ea64acc7cf8053199e33b489884c919ce15643268098809f077c02785f100fa2e145eb8359007a020480a86ce80fb077c26e805300fa00cc7cf80750d821b1473c86bd1d0a44346f38b29164a04440898e8902d63faa03ec1df00f917c60ef85f1047a2dea3d2c4691e1917c602781df09ba1a1495980750a3632c20e2c56d1e6d013e0278b9b009e077c26e807d00663c5403a86c90d821b143828e790d7a1f24886832701263e7c0ef805320c60714101816b055a3a240558b0a80fb014c03a86c50d7a1b24382928f19a9013e03e804f17d2014c7cf8b7d16fe292452381b325663aac03a8b8d092e1b0c0f881ef09921d4c28485d7226209047888b88809f01f43d281b31f3e077c33084dd25663aac03a84970d921b1438286bd0f561324284851720c60714001816b009e3c2412881a30dee1e0c0bf89210a6207dc49188f90d320a8c2f8814312291eae342929a8f4b077c34280531f3e333c2348eab00ea3cc436486c50a561c1435e87a51b491a161a987ab00e901f603e8b9b00a632cc81a8f1480fb077c342823d00f91a160ef805303ee1a141a98ae08d0b2d1403a86c50d7a1b24382928f19b902663428098a06b02ac69d46f3894e498c3799088a03f0ba47d84ff18a26) (q (ReplayFast.packedGroup 6 0x46346b540cd80ea1b1439882f7092e1b0c3a98ef9072644a422392350c520d4c03a86c30ea61a148a78d468123015401080911df21f4455b91eb1ada433c4638d8a812317340108055068e073c0e981bd00ea1b2436086c50e0a39e439882f7092e02440f38d5d1f5e360428f90cf1f3615046b5874b0c0241b41ed80cc83cf01d4362873105ee125c36187531df20e4c55b83532252111c91a862903ce0c5c8a78d768123353455b88c71a96433c6ab40558b9a0154048428d869a0d9a048c1d3196a32bc1cc8bad1ded01562e68021256a073c0de81d30122428c6598cab195e01d43618753226232dc55287a5124210348188054812306f404841e7837a42d403541e380024032048c1d3068e3be41c98cb3195e4b0465b83e108e64b2c209860101ee3adc654402183ce078c2e680211df24a1403a86c50d7a1b0439c8ef90702074c0e7834308560242134c0ed1abd079e0f185cd00420d0c03a86c90d8a1b1c39087310dd60bdc24b81d303ce293c5268b97118e2e9428f8f490a822e4c3008629174e023c23582cb051a051c1338115172240c45cf41e780ea1b1439882f7092e1af436087391df200cc50383810336231c0f38f4913ea369469c41e7885635d20f1cef90176173401080750d8a1cc417b849703a60d0c35e86c90e42292c5bd8caf039e32b47a48cab01d6078c65e851f0a8218043148cbf05960a3c7b841e382d22a9c03a86c90e0a411490481e703c609a403a86c50e620bdc24e8ef90b4a1af41ca8da51ee21ddc01a819f0d5500860108b9b0a46008403a86c50d7a1b0439c8ef90b9a0e042f48d6a8fa30e646bc45e980ea231c6c0851f039e3c9c6a681df02d23faa291ccb30043173401081110a4604448f58b9c8a4701d436187532252111c1a986c50e620bdc24b8ef9072648d4314914f174d00864b885cd16f617a465780750d8a1cc417b84970d861d4c77c8393004232ac89880eb196e148c65f862908e248d2010c0750d861d4c362873105ee125c6578ef9072600842918cbf0a7b18a423f92348a4701d4362873105ee125c1a386c30ea6073c65681690d921c141b68cbd0a3e1504300852319623c9c0ef8e7d229d148e03a86c50e620bdc35e86c90e420d348408e931e1a1a041474021868e32bc5548aa501ba03947468ca9197e0f9c291836d083200840458cbd0c5a188429e87d10b2525c60e985cc8ebb08ac4b845198b4a0e5c28c45cd807e29240de8a4714a60c641bd844700d2029c03a86c10d8a1ce4398875d05ee125c287850b0b9a12f420d8d7323b20f3a529ca4714a600fc52acd430d0a35fa529ca49148e00fc0388d7f06a647ac6c48f0d1df22adc23383931ae6367402b911703b9292601f8ba31492291c01f8f1514a302ac6a14a49807e292403a86c50e623d249444a49948e00fc6bf803f02222e8a523c03f197526d672a894b1c6926ce91a862906a601d436187530d0a453c6ff49a5850e25da121c46f048525c611481f287030d64948409180ea1b1439882f7092e3c5435e8a0704a2066c3608e791df200cc52589a5251606740ba86a90702024477e89711fce180485d8e3892e301d436080330d522cb47f58eb703ca42324a4cbf517ce115c5f7492384ce1e9419283271ef1103603a86c90e0a11a43d28327069a2524867840d124633124a4cced199a248e0b4916c92430d443d2490f81e23f8c3078f4c8a47035406c81210a451d2e0e9852384e21d2c2918540921311bc8eb4905892e3e62463c51d14a92316506890e8c8f11bc7c445eb86b20d74715449981be191c0394423862e0c2a1c8cf0f2251071690e82f682cf1d448a7407d81d6359a01fcf75007e059c03e8423009a014c03881c5072205cc0d88e871ac603ac03c86c90d821b143ca8e790e721cc417b82f5094a12642f588c7007a3a1420d912d2142063c2e0837d120a042446281a50dee1e0c35b91b30a2a181c29b49058e7244b41d28e7920da042c01e903306b2145c36c83d31b1e11bc22048c780fa35c22f5c07d19710e460e2807d08460e4407580790d8a1cc47518d5287e3045483643919f3e380a0e2c07d038908f693590bc82cf01f42118167047a357407580790d8a1cc47c182f6847b059c03e80750d861d4c7ba8ad11971059e03e805302ce3dd46f7416780fa014c7ba80751df24acc66b8b0f16221b047a08dfd0a2e3af41a9823d0e7237fc3a78f0d03be0f4c22383f111ca37d46f481670c9a10fc2ab83ab067a0cc4463407d807e014c0de8391005601f418c824b00d2010413092b50a1d098613080b482972fe43c7836c80fb108c0a58ec70296108c029890500fa49242f580790d861d4c5688920829700fc211805312461eac6ae8909129234ec86780790d8a1cc417a86c70dd61b0439c8e791ad6419c896906d11ca35ec1de810b02963cec1658d829293248c6594909924632cc4848d80924701f42f58685124301f42f580750d861d4c01f90cf226a32c22f5c03f00a6433c03a8ef90d821b0c39c87530bd644a44728d388bd7433c2a185ea80fb01f403a86c30ea62b4494d4905807e108c02989051a6d245680185dd0b56061a487c241052e07f4486c2b90aad24262898a54920b01d43618753256644d448290cf15a233c2482cad119ed17ae26e80750d8a1cc436087390d921c1475584991e82) (ReplayFast.packedGroup 6 0x47e150811f1f72058c60b82c70c16173c22e85690d15047e52d8a5f023e048c7fc91d5181d013e36d8a5b14be077c05e929f182a07bc0f88e77163a49940858c050396301c074804e93db045c5d3495398560e6461481df093e254a4f4c39d148e12d45f489ee925f16c476b84b8802b003400a8064801f005c007806485430ad4160816284b3096415089e88577086c49742a184b20a8210dc21b13d209645a2421b8cd619c433289ec82fb0c54022830b065a0ccc10d802b00ca0dec23b8ed302f9086e18a821b03ea01a2150c6791481096633f866d0cea28fa10dd161032a172418a804506160d0c1a0834501622fbc1bd848108ee09649208943057615fc2c4821b0c620a821d8c2350b220ec25f7c15506f52fa65f48c62955f2abc03c4be9893e128c632471f8e3e0d9a5f3d00d1fae478a5ebc45106ce2f46843894a978718a480d4bc1a42e15021c0c6dd1cf20e02096c28302592eee77e8bb780660262249c3472115064e0c9849309ad2eb6086906c974f0d741d48fd922592e3e12d85ab0d3e177212cc15904b246d25c4c24904252e160728ca896fb2a142248a889697322c606894b18e92d1633188fe892b148424a438787c23f441c38f3a886f10dc19f4b4181ce01ca598c033237d2c8e15c82b30bfd2c760b1815d05be041a58ac49900a614f2589ce75208914f65778b13229a2bbc5988b130932073c58a805509462c745588b871df215bc1c9853d16452cc624b8b1595de3aac589493387d624ca589c1d514c124ce104820d12652c4639c841a95ff426482e49bb81ee2c424c1c51f068e431249fc0f3204124ce09180da91e313b45c3413d8d5e01d406e90f882730c948714135827204f409a8982827324fc09c893291d323a4478828311fd233e143827f137512665678499119d2bf60368b14919f2a9406588ce95f30824106841e919f163c2c088cf14c201b45a28b7d168200a458981cd15f200c401e8f2116622c6425c925495f30d4c73c807f021640cc0e68b4b15fe2bf43a9872f1d462be25a5c209041a036c1e983eb0db2145c5a54b4196fa0d4c5c28b41006629325a0ce790412083403f903302162d025c2c8cf15992df65a2875123822b8a529c2330462089c11a8a5295fb470457e4b4594c2233c5a24b5d96ba1d448e04b1580522c4a3b3c76706a62c525adc75115a12c5623180e307b245c41fd852d0e31233e1188235017a04a453081d1162a04344674499959e08c411a81d516b602f4094849914b604340e98a7704ce233e10488ce893312645524b5d9cf21b6c1c04b5b83aa2b3c5ad8347041208345308aa5159a0d4c0378b1107ce037406d810b00ee1b0473c906d01062b640f48e9f15e92d6e5528a6106e62b8a5a2c98515992d0606d83eb15c92cb61e0836696533ffc02a4b25868e3a7a58ac26715a92c4e105820d05da3f1a4c2c0f9162125ee4c2828312f518662d1861896230f9c9124abd957a2f42585c2e50d4929660778a5891f30b942388da10b26192c47c4b078e2e30a2363c6c71d4a117c1ff4af18f2a1d5c8bc4aeda2ce47c2570c0791d4e0ffa255c4af09550af61a480f920c20f9c00680d501b20af47e64ac39d6a1cd2559d0fb24352abe8a386c48bd30d1c2f4442f84ce10ba555c3d520d6471a533c60b1de9299612981a294b318541ff42c985923d52279c5cf09e51e6e07280788f1f3c7c3b247738a3a1e6c822442f82d248220f1c78f14b103261d4810f085e0f7407087710ee61b7439e81e30191295e8ad8dae94ab1b840634a5395e22bbc12044f5897e128c27a4a4f94ce29941204a4b88da0d92524d05b2089291e1cc8c2493eb3f7461449b386a20d3c64c49718ade329a46ecc6f01c2314246bcb5b16ba09023e8c56f1e451ed6174847f02c91e2e76a80e501e234a2390cb13162a09022e6c3e1068e11c42e642db85b6427a27ac56509e91bfe2b2856f1c4d1bae37f8fdc8bd318bc96345cd8c524b2a2c1c0db052a035225dc5831d9510368708074851f11d48eb408f811e2e4a0dad243172d032e02a8a4714920a3c0da4005818e032c0028329038d0a3e25d80750d8a1cc417b8fdd0d821ce477c803f081a0a3c0d88e87073238dc20d84df09c6237a206c03f1aaa3a1c20644bb9df200fc7a48412836b01545238a49007e295403a86c50e623f7417b84dd007e355401581b11afe2e1c27684df11ae237418d8305036a399c057849724ea137427684df09d6237447085c92322259c0c382e909760a5c0fe446b859611ac0a3440d9a8635cc01e80750d8239e4121840c8a471e2c2c6839e893b00f47ed441387323622206d0331b210f6e1a0824308de1b043968fa68723045c6c84381821a1ed48a9428f8732385a0f3c3911fb9015601080551df20e646c340918e7a1c0a02ac1e701220154010828f070201d43608e791a8235f44848d8f022a3a0483683151ae10e06010805501220a3c1a980751df23c343628393088e1cc417b849713650a3e1a380750d8a1cc417b8497118e365c28f81cf1e921504926862906a63c342338d9883cf008404881e7174205ac6a041e783ce3d246be41e782222e82066c045062a0c2a048c02119710156010803f1b2900862e6802123fe015404880cd1df21f4477c8685259103362e680210122015403a86c1019a231c6c0851f219e))) (q (q (ReplayFast.packedGroup 6 0x269c0b4826493272ab402a80cb039e252c58187bf8f7e1cea46bcae509323c3c55281150b2208d417d83b7046204bc2c7858111ae2c7c53f81cd03aa0ea425c8b1b13262cea46bc58f0b0208cc1188227046a2a6c0e681d5075212e459088d71327129c4c94b1f822a2c7c879837706822df258fc1150b2208d417d83b70b1e08cc113831909ae2c7c0ea851f16fa154c2aa8f8f1d912c7e2c7858109663c5454b8b1f16a6128c1d489929e2b2ba41d4849f13253c3e11a82fb0932163c2c08233044e3c3c8338abb158e0c6406584d7039e475c28f83430aa615546d38ec90d1e1502787c49920ce2aec74080ca9cf704544614af9954a2b9457186d315f2037c5664b319cf62cc277bc10d11853a9e24c8adc96fb2a145448b7d1d4d26ee24c89bb150a24cc54483d506a63f0429e432b87b20d3429e832b15a93bd627287fc9de71c647e14edb86320f4276cc58122113b2e7f386cf0da21cbc35e8ecb05ed39d67d78e751fcd3b5e0658a96963f073458f4ed583d2432a769d2610a7929de0298a60829729dc0a58a9e9d9b2ba47f8853c967f2cfc8e38b2a9d97138c50348538b02089c2ee485190a2214c7904ec7805649c275ec53d15b923be477827b11ed39b615780930e29031606290da965b00cc1a986bb0e761d4c7368b2d05fd370e019809a9b4f0c6425b4b49863212d2519c2b90cb5038e76080e31849278e64784a718bd038e60d80e318310cf61a989e286770cf48b2433386660cec20c49ad9b1a039c61743c5878a20022a4c54921a51e063c089ac86970d2c2a04a31865e110a500c0551941209e411882d0776209a4ffc055182127f661f8c6f01d232324fcc78b13f2307a4fdc0e501e2370a395c72b1ab923764fd88dd187d27ee4fd8db701d6369a4fdc0e501be378a3c0c781140213ac4ff441f8212107c08049f98f1630640748c24935f2d2461749ad93fa27e427289fa934f269c4d78a35135a28ca268c0ef0c2a28c20ccc1990f82134491b4eb786060eca75ac115089e3a9e1ea8ba68273118c076813883c7078c8e44e9b8946068474d4def822e37ba74fce790db201fc1e991009bc300f478e85651bc13a5619c8fd087b70f841ed4e9380aa31ba5a2c03d06b22d122ecc5d91cd216a42a0476786a6043403f86cf1cf21d443b3442786a61cb43988e790e721d54836912d084e0d9a744c34d169646346b487510ade1e82247c48f096d39f62cc84eb0b7917d62fa865682730e6409c8f129ccb0e6422e90e2955f129c5574e4781e21aba370c267245205a437090da9c73252c7ef8ea29c6f274c711ce75038103261aa80c897cf380c6b442a183d20a823b8c45507ba043c1aa926917ce1dc4000904693cf0bb4190449189da388a0b8c49102e127264e4827b13cd371e2c6858707d92aae93d8e371bf50ffe1cc876907fd28c67518f590e660ca479f496586aa2aaa4afc96512aa0eec4af495992b207f24d6c4e7135526a608a810d1b8d269e4d38a31135213844d64a3189de13a4518471d8e3a16f24d3c4f109ca13ac4d34e37893e128c6ec47cd8a8a1f32715c54313610c1e7698027060e028c1da47cd8c8615c43cf87cc9b9735a41338dca9c4705dc6a94e0388ea3dfa5aec35316b9239677b86c311ca380a70bd06d21320a32701c753051937ce2ab8553032a135a6f7c451212d37a606f87bb0d8244ea6f3c10f01be3b6489d4de1a10e417a4f0c03713c1375e3d68c3586724632472c8e50d810e2e1c5838901b11efe3978fdc8e531e1c3ce471d8f7e15c230bc67904fe0b3c3948c3484d7179c30b871d04d5373e7118e649b5f0b3c76d8a289b2f44c484c90329ae3129c6a9421b8c7a086a5e1c34717851866141861885a30a8c1684bef88e62fba5c4c5a71711359e09392ae871f094c7f2409f813e0e3a584c49916112cee29e8b3a9abf0d1c8174d0786724162674c6bd0e623ed417b4cd58bea0cfa669c0f321ed33361a289de998b0f648714c639f0a42ba625c34f17f31d4488e4bf5822e0f742288ba697df0f8486648e58e7223925ebc12301e60fac81f8ece969700f43268b458aae154c0ef84bd20012c761a98bd68e3f0d5401b84510e3d297e189837a948311d46b04a3f9d0a077c80f4a278d821b1439c87310836137c17b43818ea60e043a84a23894607124f2c4cf0929278e1b490911cd927861a6903c9233117448c49df86320dda3a0c5531dd63e1a363c39901da1b1c857468b8c1618546b4437181ba0c3a027c3430196013a12cc25906e2279433c8a2686e3199433889e284b328844f08669144505f610d825913bd013e027837106820d141ce8a47120502763f4912c809f013c1a180ca809f0dec18c817d06860d041a28331065e077c0278c8d191e31d424f8c0d054232443a0868b0ad2324c0f782e90c9a3f4404e855312a70ecc2c684d68d17077c646849f0e8231d4606868b0216274c3678f070a2e3aa2345c441074a1a2c896474196961a2e39d872f148e0bca150d1690e820a82027c37b063205f41a18341068a013a08fc32f13a64524896404f8732013c63c8c7b093e0bcc39a879503be499428b8c5b03963a54635404f8732077c4a98a5f1822304c52d849f05e61cd439687990e0a1d8c39c82a1182a07bc0f88e7724ca3014015811f18020f6402742a18aba12fc28983570a99) (ReplayFast.packedGroup 6 0xcee0738cc4865707fc1538e8b04350b0620591d285131a3486442658582499a10dc5a3050e083a051c0a3222508363bf8712841700a40dfc1bd0f4d0576194844921fd04be1a983511829036e1748f7a80bb036c530805d0655036e0df80db159e412c57140db87de06fc06d815d068616042c8839f00e20824106812f08de0f8482484930c8e462c31780dd0dd2107c56a8acf15ee042c235412f837e016411a8231025e293457c8ace837f036c0ae83431e8e48f40ae80db068601c402a82f509ba1cdc1bc8f41090201e42c7858b0b0203740e9863513f2489419c8541039e12da0aec05d14a5052e203839a81b73af402ec059149a016411980db039a089c02e81bf17a6163c2c08529097216441cf8ae90b02089c2ef8ad3046a16444cd89a71d6e06844d589a10776268a02ec059149a017406d8345085608d402c858f0b0214a40e684b9044e164405b839f02ba086c0e8820b0295086e11a8591068a10ac1d985290b161604118822703a23d147bf847b0bba196c31982eb0416257c4ab894104362c5c5a88ac91ad20a24369415d868a08c411a8f5d03a209944c280fd08fa04c40ae4265846a16441d985290b16160491e863902960bd41d8872d0e722cfc7a58581044e177434583c31449082e0558ace829714a42c58581247a18e44a789510a62255206dc03f14c1017656e805d039a2b4c24c8517094e05a402f8f9124ca49f42b681df033648fc0fe405f82d2129c28b8ea31eb23a7439a828315ad017653b849880b308cc11880db0a8601640f9805f00ba073c48d8b3b0396082c24c8b15203e052a105c05900be082c06d405d80be016406d826500ba014c24c88c71575099602f80db00b214f4105cabb118e29fa0bec1e90dd5017e02c80db0a86163c2c08233039a075457e84b91676136c0be8ecd00bd05f61188543046607cc2c08227037a14242ee901f0932017e55d8b1b03d2499202ec0db00b229fc7698a7080b3036c2a1817d09aa163c2c0820b096e0cec0cd80591db21e045608d5300ba07a4379826480bb2b041af851d11da2a4202cc33b033608c406d8543046607cc0be84d522c2082c02c805d00be0d8c28681e906e22142286c05515210dc625f86eb16310d8e558923b1581017e11a859101b6150c0be84d522c20ecc19d805f00ba0164118823303e616040368f21073e0d8c0f48aa486c7213c42683bd10150cee06d854302fa13542c78581041612dc11385df134e2b046a9805503d22a44932826583aa2d4a0bec20b06323a040be420b81b6150c11982310b0a3a1c0d8891b063236d40f9837b03fa1a7c429417d8b02089c11a8319037a0d8c1bd806910a6120405a40db82fa14f456e817d01b63a041bb83451dad036e06d8f450b2216041cd817d0b1e08cc18a831909ae246c25b820b04ca0cae0ea8aee8417160411383190bbe163c119831509ae3d142c5820b041a032c02a8343051e269c02e805906763b0c2a042659e8a2a6c5428a9114e22a5c1cc84a323ae147c1a188870fee10dc2a9417d81b6163c2c0859104ca3d141cd817d1db648f448d84b717a6244a0bec0db04ca3d142c085290b1608cc11882270b0a0cac1b88e870362246c0e583190c720dec0348475227217740fe8db50a1a1544065817d153d0dc606d82650b1e160429484b906e22f4c1958f450466089c2c885df073618c439083150196135c5388fdd134e1cd40cd88d78dea4222390d23d13dd18c65488b43161e354c0768399155d0dc62c08227063206f41bd850f08ea1772195c0db04ca3d141b085290b1e162c2c082330462089c2c88207039a2bf47018ccd097207441d085dd0c620bac5e984d7247a286c50b8a19143a26fc339859709ca1c72132c0db1d4e24cc0298a6100522bf40e88f2f15ba2b645718acd15aa03a419540db81b609941b88a6100a63af21b8c1d51676162c0e8858100523cbc31c858f06e212e457e85810b220e8411a83b7247a0ec43908ae48f7f18541ff472187522b621d8ca09141e14c45054371846608c41138235039e073448d8b3b00ae0dc458a8a5b151229ec1a9894b0a2e1cec38c89bb07ba293a1b8c05314fd09961328ae501b60ec40668f49247a0bd439687331d4a1c845d58a5b06e22afa390cb2b14f60dc61b88fc884cb036c1d880cd0b1e160411982650632135c48d84b70e422b1c5998b4d12962c843df8b548e4316047a480cb23ae147c1a18541090246a2132c0db15ea0ddc027899281b7126413280db166e1c8459740db84ca2b6424c826501b61c8453f8afd164d036e46b8265046a08c409784990b1e160406d8b3d15762c9c08a90cf1672246c58d84b70946234a48dc1cf03623b1a06dc8d704ca163c2c08233044e036c18a831900aa032c2ef84d7039e369c58c84a31235036e11a8231025e0824106879301b6250c5638de91601250e4c981df1285264e1bb833106f6163c2c582310aaa155c32d869703fa0ec40de90fd1dd9250e1bb83411d0208341048235046204bc3c980db00e2264c743894301c6040c73d8ab093272ad457d8b2b01ce3f524a1c071046a08c40978591008a0c2c4a180e3020601a473d819b0de62b1246bc26516122c14390c045062a0ec41854265846a08c42c785810466089c17d88d716122c344c98a6b039a075466684b916061c8426b85df161e)) (q (ReplayFast.packedGroup 6 0x3ae2334c6751001198e21c83ae8c33229c275889a879728941e588ac89c7137c2718844848b171c2f68f528437091410d44f58cc62002274c5ab096d0f2e274884486e70cdc19a825b16460baa14ec29d115e22b433a8870863f21ec440867710fd0b6e16d86710cf222d216dc8b10cd222ba14fc671100d0a7614e88750ce621ca14ec67f0cf222ca14dc8010ce6201214ad0c91f3613fc775419585de0bb440083cb077e1f5446687f082df009400880190046460a07dca1b185e05bc19a832d0046065477c839301f6268477c41959a6601d43628731237a285c06f816f032a09e43ec87ef053e0a7414d8295100a1f8c3f587e70b42091430c419594360c7c1f78103134220920b7c6f102de1ff416d8d6914360c7c1968011003213d41258377032a28044d58373036221046558ddd02fa3802420c0eb0d5e13ac40044f5908205bc02a84dd13cd0dce26e82f106e6210c27684f1113613d4453484185b60cb41bb46f18ffa0b6c18f833705e20bb44208a27108e1bc42aa8eed09ae08ac11b82eb03f91bc619682f10022006417681f503de0ddc26b86f112ce01844f34a2789ba211e02a816e908305bc19b84bd0aaa07d4010816f0ffa01541b9c2f109ca139c26f884709ea21020b7c7fd05b6286c18f8337065a004400c816f04960ddc65089ab06e606542aa86f103ea289627284e7108d0656178801100320bb477684d700c208dc0ca913903f91bc619b8555114e07d4278884286e7006416d801102de092c19687fd06ee26ac1b98a1b182e00f465082f105da329c2698ff11e3a12fc652873b114e073c37884f109d626168448c6882df286c5bc8c1706e61ff40b786b9130905be50d83371cf21ce48c6816f194d261650d831f204e315a27ac5ab09650dce18f82ed143631fc6f68d6901d601e4362873106e506460c884da880f1fec2a2880686e70bb450d8c7f00aa032c7ee81cf1c150b6e6b48a1b063e0bb46c18499144e0b6c63f8d0101d60dcc357803f092e289216dca1b1b06289c19a8023069a0b6c8408369182e1d4401e8d971cf21ce464d8bad20da44b4621810b074a410216dcd831ad20c7c50d8a27066e0b6c60b8407194a1584653918d0ea2261489444079436101c550831f09320cdc178801f039e31a417b84971ffa324c84f87530ea21c048c68faf194d0b6e18f8499066e0bc400f80eb05b6032c27a86af1a1e2b2c9114a2794360c7c1768c571bda2adc6554a25866e0bc400f82ed166a38f47fe8e3a943707540e681d11ab235a402f8d9c942f0c7c6a34a0f8726111c90f4a0985163a724dfc7e304f61f9a4d1d18d0ea123968c68b5a90fb47ac64944f591ca01ca18fc9a3066e0bc4008801905da285c27a8f2f03a207340ea86371ad2286c43e831f246e36644df8eed03ea32fc2aa803d14123f6c6cf4a099c4a3fc4713487d896a220443e86151b9e128c71244f5942e268c92382ed09ea285c65089a30022006491b81b118d228947ee44f5942e28244d1801100320bb45079247246e28040cd81b109ea29342b28e3f144e01d2526c35320be48143a884a30e72382c8b48e2689eb347468084f519dd283e50b89a3248e0cdc178801100320bb491b8eed141d289660b84071411285e50484dd00aa285c0ea8c17144a101c17a4a2580ba285c26e805503aa305c1c9839919260bb463f8aa1066e0cd419682f1003e3ff424b84af05ee3e2c39684110e7211cc89683a91935285e0088a171e5e07440e686371ad2201450d868b1b39286e72e805f1c35101e1768c7f066a109c2038c9a942f137402a8c2e941f07d42aa4a099346360a4f7c2ed063a1fb24dfc2ed1aed26ee2898bd31f2126ae008801922f5268e7a4839d0fde26861cc8d8c93370e6419d499383a6032a1e2c3c5230526164c284690196315a4c2c0cb1911108e022842292ff1d4473c81e9221525ee2c78c9092bf2f44883495792f609ec143897e92ab01bc1f38b2492a3048c76740c988aa03224a1c3431e9511361ea844d0ed5246e1a78f228fa30d3c3e84269923609a407580ef184925063c08eb10aa524ce3978b2c8e4708dc26b8eea896712dc0e784b2832f01140cb84d686af0d5c77f422189161e1c391822102fd246e9228c1a910f08a41158227045e08b487645238b6e148a134c88704d21c846364887a48a311a429d1470e890a9e04982a70e29069e12881a721722e22106c20f041a39aa3e1c679059d18663e1861884231c4410847298a8e46cc394857090a30f8420b484f84920842426c3f51a51202e2e0818f1cd91e9e2e4819504811e062a981950aad1c860778c1e8327064c26b82f1004d1bce152818b049a40ea375c51f0aa51ba61cc876a881b0d4c20646d588fe465234acbc309563a3232cc5170a69188e30d86231ea518e61ea860b204517be2f78f348c5f18bc95a85408c67062c53245d98a3e0d0c2ec46318e661cc4752875523960fda2c8c3d51e35163e0f490528b17109c6b085858e5a30d4203454d8c6e14363458a1c89ab3f9c36a87990da200cc28e81e906be3b2c674854c80cf011418b806688d707a4589911a883f41b484c91b688171a5432c44078e5a1cc43d68755088e0a32183c06d00520c1a1e1cfbf140d0ece30a8efd073243c205ac4971fe9025e04b80b48763145c7b443718e7a45a21b1c461227d) (ReplayFast.packedGroup 6 0x6401181ab01f6088c2e385ed029a460c3fe805d0cfa164c2d48800829b0184111814d0fe217b42e382f105de01742c985a907762002111c1ab03f303ec03088070ffa19ac8d588008357018401280110032008c34e869b0789064e2038b4e830f064c20e8425030e1fc20cac185032906a63ef87e302ee1fe20c9c4290fb9007e19b8011003e006401182ed0f02064c2a9419585e212e20c8c191115a064445284e11139064630c84df09ca227a0c6c2f105da06420c3c2ef05da02841db40a5804a004400c80230149019601280110032008c03240a58fd6460c0a187d480cb06548c1406180c2201403281bd13de137405287fd0cc20cb41b083770a0a141c27f87f910021fec29887290ae61f843ce81f90f661fac1278e7c80cb0cb417680651f96491a032c2ed05e2018477687fb0ffa06c403284e509be200412487f880cb01840d882ed05e23bb440281f50ff61ff419b87e10aaa151c02a8c9f03aa12d473185310ff101863ef880500c220043fe832d05da0e3c27887af0f8e061c0d4804d13de0ddc0328320830f029433082f105da088c0c5818d05361f843fd88071362150c3e24065871e1ee435a87b70f3e13c42cb8253014a19841968361259a0ddc38e857308ea150c29887f909f6101c34b82bf0fd6097c3f34061814a1984196806109ba1ff403289ef06c24b341bb869f0d2613f43f5880704b61fea032c4dd0fbe004400c804d00ca140427e87f90ff6167c298818702ee1f8c0d58173231d06ae14c82930fd61f9c12682a30c2d061e3b781a480c3004400c82ed035646443f187df065a0094008801905da1ff41bb832100c225842d587f9030e124214dc2f105da062c0c687e114721fea0d4c25303521ec41c7425f849a0a8c13f87c284b7179415487cc84930bc4274420d846a0832118c0ff0da9087e0768720843713c431942138682191a052c6010149083e1ac8b4a841b08b478841fb8662341a0d3c5bb1b69055e238838682a70d1c3a540a581f6083c05280fb053622b2052c15304b6171405281a705e20bb40fd837305d608c411b82b9056621047a9900310be21a426d85950b560a0c44183a302ad07ee0a9825b034e0cdc13c87ed0cf60e8c27e8501200617742ca857b02ae0ae4205816f83ee15520abc8b1109622ac451885f0a62091c0bb820c82a7198c10d815310ae168c438886b0cf60e8c28084dd09fa20fc436886f048e05dc0c6853109161be20a9d0030cc5029614e8213066a0cb412d815304be055c20c816f043e07ec052421f834e201a052c2d504f2055c011825f02b20cd40a880d504b6171400c85b9014a09040c48edd0fce400c011833501aa087c41a881b10b202fc426421f8402008c19a80d504920a941fa880f1076087c44242a59a5202fc3ee4249840220544048829043f0ab41248093109e170c745416f82ae008c008832d00f60cd40a880d5088e27e40b741fb8b0217720a9c0fb0022006417682a5043e07ec0a992cd00c20c7418f42a581f6069c15282d70426096c15390d508150a9e1098337065a0bb40fb85550f46150410981fb05be210c0ee42a5916219dc44c429d84361faa109c80101f6083e33987fc83ff063c3f0416f82de055c3ec41a7834e201427a80fa834f03ec0128011053a0a9412f81ff2006083c42e85a70eb62e3c26e81a71101083e07d82a504be07fc2d08665053a0094008875b171e137443f81a7874613f40c381a683ff2244332888a834f03ec0d388a1115e217442488a9048e05dc2a287970f0a1c3c10941a78c7a0cdc2a985bf0cca179442d889d108a22940ff824702ee122c0c681a7230a224c1be86b70e1a1df4107860d0951069e42d824703fe16fc4088b89034e355c386864101521c52152c2a50cca199c44a42a5915e19bc44b429d843603ec43a866510e1086e07d821b0c7a0b6a10dc2c701f60a7410d82a51102140433d42a5843603ec45088af04be22442d288810cf60e8c26e84fd1092400c454824d031a2174245817703461be444d86f684bf0bbc439421b81f6229c12f83bd0cd20a9415380fb0cf20bc417682db111622742dc8a390b4221fc44988a50746170c1be84e309162114801885b03fe05dc10d870d0e261adc3bf860309510a9e07d86790b56477c16d888b102216e4423425f8cd203ec12f82a705b603ec33c912110fe19ec27e843a854f229c07d425f81f6097c45342a585de16b4204882f0735097e33480fb0cf20bc417782db10aa20f42dc82a51126170c04a832b113a097c2d5884523be3afc126818b1022219409d820104fe0a9c166432b81f619e443f83a3108a400c126818b10b605dc195440985de102441946698cd203ea1dec0fb058e0a7406e80fb0cf2009400888b3073a400c1de880d0a02141c44e81871116216c422817707ea353a406c82501f50ef606e88b3073a0ef433dc9ab13cd0ef607d867b10f621dc44189670b7220341de887891670cd419682ef10e61062453c8a7115e1a0444b48a78cf219ec44a4663853a03ea2dcc2ef05da198a25cc5b90971226e3c1855f0f2d20ce2d6839a905f03ec19a832d05de20cc20c8675105e21ce2d6839e908f0ef44494843804a004412d891490830cdc15ac2b51219087e196801100f506ae91b9246834b06ac10f81a4904b19e443f414b911616cc0a546f1858a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fca195c32b03220cb4124926119590cb69368d5686570bc401e81d51b3611ac6aa431f88d242b470b8bc9021a295a178c1d519750bbe9019134859f11b422c8e20840b06441778205063e0cac167832d05e20cfa1abc36120ce477461e87511cf21ce48c68e8508360ce40ef84bd0f5a40e42ac433f807a1d9c1b08c3320ce47746308751066f0fac19ace790e721eb4742841b0912077c25e90c0865b0c7c19582ef040a0cb42c78c2c865b092463342cf863e0bbc102819106c20cb48338ad119161d4473c8739175a41b48968c3b02160e941f582cf08890cb6177820518be25ec18f432b863e0bbc10291eb191d0c7e195831f05de08140c882f118090cae177820518190c7e17782051825098613081a685e3129c1784205a51a0c7c6c48d4f1df6158419581d104090cae02f81d11c610c7e0c88ce524da3432183c13b03110bf62e085c305f9083e326820f06723f4422183a5021643643f4906c8603285479542efa51a0bba173c7550d7a00dc80382e685e3480c84f42ef83220754606803d05c23244176caff22690b9e3a987510e5e1ce417b890506010b8628f8c0d231a365c3a88c8b051a086c2368c9285bb131424a42db82ee271216ad18d18090a6601e829885a7268c8ee42cf8c9a12243d64011802217ba160c0110581028e00880a2812f004404b42cd80220c1a163c01120550ae60088436856700444c142ad8022402a154c01120210a9e0088f20854b004486242a380223a5a14fc011067d009e0088026853b3e5c3e042659e162d020c8c26503220a6e0e780ca8323064460d429983d214741ab429387320bca132c1911836095c69a425fa31a059a12dc4a30d5d095e80b805484a73f7495d872d09ce2c42126cd431a6e017c69a41f98ad608220c8cd3903a232ac12681f9040a0642126ccab1a7207440ea8d430492379402f81cd1bb5092682e9099239109161ee89ec845f161475142278ac23b52111c45b1ede477210dc51f041d082657883b0840f0e6422d90e2837706ec16e420580be081203fc03707c23cec238807f1fa108162c58ea280ff042c1d2807f0fd24362101c9331d4507fe28f918c83f307546a141eda1ea00dc1a687530ea21d5473c87390d7a3a1483691e521b201440c782af012a067c112871b0dce1e24261848d0e3243ec1ec811c83570ae434890c88353015462841959e2631320c9ce95041d06460e68d34831b0f84859418982d2145c0f69262830f3f747d29028830715b479c413f80660d4c8ae833d06d2432c0ce819f0ea61d4478387011cf201fc04982af0d5605a428b90db0a6e14d42f3859f09361ddc00383851f8104f601983530ea21d5473c86bd21b904ee10182050d5102d63148347259604f419c80b4826f15bc79b4135826a04fc09d81371269031628b81691d461cd439687050db20314354414d8aca01520a5c0111f0e335432d40fb923a13bc49240d987aa3e82052c2e30d4d01ee1a687ad203901963a887a080c3192c777402595fe4772011c0e11a55007e6978d6501d23622008c01101f601ec03087eb0ffa007c33f88010b5209141139180803f004407d807b0fd60a7c3fe40118022018419b82f105de198434c868f0326007c25e8553004a093c03282070b6a03643fe8807080e0aa405282cf04f2052c31185930bc6190c3e587b3029a008a0a5c22f16b246b40d981850a11036625e82f109ba0f2c0c88183096d029639287c70e4e1ecc0c982a9004a093c00f8061002219842de85750b36190c2a2814a80cb0044030868f100e009400f866100ca1f8c05287cb0f663bd451440a583260aa4012801f097a0044030868f0cc21ff420387e709ca190c51485770f5e1e0c2618ffb03fd01960c982a9004a007c25e801100c21a6433087e3049e0bc413d877b1b5e1c9c26e81910e2216c425b8173235d009600880610d32200200fc01100c21a6440087fd003e1fec2e4802500ca064c00880610d1e198417882ef100e1f8c3ef82a9145216743db89bf0dfa08242f98ffb0b261f842d881a90435019600880610d1e0cdc0c681f50aad009600880610d1e064c2e485b505e20bbc10385930be606ac2f1866105da00943d787c7100e15243218e2b0fc1009603085c90b6a0bc417782070b2618740c9824f0cc216f42cd870b0fdd007e00880610d1e137400f87fa803317b42d48fe8802301ec03082f105de1fac03285c50b52036407d868d259a1ff4403805d0552164c31182e70bc617cc3f381f90fc6095c10b80190022008e0ca87f8803306cc0d8924680230bbc03080650b52036407d85c505e24b3402e82e70c461a34403807b0fd61ff42c985e3055217cc3f381f90fc6095c10b8173004a008c00880192306061c32287cf0d6a1f2c37d87df03fa09342768e6f05a6068c3ee80a5031209920fcc27b0ef635746b287250ac2466a0d5c2a9054621a206cc0d90fe9064e03d87ea829b166427085bc81b301ec3f586810ff901ee1968011035601ec0a68061066e0cd4178802505de006401181f90d221a7417482e100ba1fbc8c188070fb21ff42d9818701b2164c2e48a0d1e56064a06cc335004617cc30e80d9186107e6030805d044616cc12281f882970bbc0a54223829a1fba0d5c061029a0bbc3f785b3081e0e8200fc2f105da007c269414d80c20bc4012801105de) (q (ReplayFast.packedGroup 6 0x2de2124c22f00ca0d3458e8c0d07aa1842117c06500a230aa111cc19022e309a10dc3470659080e17d819100ca1d4473c873920da44b408583a51f26309a0f6c06507e1059e22584b0815b019461680a980a20edc12483bc80a3073c003c00700a2088a003c0a9000e13741a6836105f63f7418d872d0e621ce43aa912d06ce0efc1e083b9121622e48bf8902815301940288bfe813b111419c855a80ff11e46eb40779e76063408583a5013a41b2028c0ad00fe147c05482d300a20d3405481ed015a01fc28f80771c2a086c8c681671c3501de056807f0a3e02a40288007069a0d1c0e9820304360b1c744918d0d821d4403b914f01ca36ca101c1ed00a2354203fc0a9000e378403f40ad800e01440568d5483db2c7405440ad869a15ac83f40a980a232b203fcd5700a3405c003c31f04be08bc02682fb00aa001c099834d06c20f2c028807f077a02a4056831d0b0a147c17382f5231a0a3435c83c723cd02a602a82fb000e08bc1e5807f01520ef203fc03708d60ef2028c065069a07b403f8051040649ba03fc1ed00ca0d3423983070406328c03f8dd702ce3292183c03700ca0d341839293229e305a183cc2d1f56304c0628c0083db01949308c2a815b01941a68a99153a07b464840a988e60f84032834d015230bc8a787ad0ea102a6032834d00fe30b2028c065006e0d3452e8c13181a116c87a89e10ea61d443aa80ad01521c0435e8051033a0c1a1e5c22f00aa019438f8c2684bf0154111422f80ca08bc02a8c1c845f0bec02a800700ca097c2048c9500ca0d344ff83cb00ca08bc64e834724223a4c2078c9f0a3e0acc1638b451dbe1f941338c3e845f0194930822f193d10260328b1d13fd097e17d8055000e097c032834d081210645ba8b5f084a3c4c5b7442580ca0d8417d9211081e2ddc28f82b3168a468476f831d10c11066204806524c22ddc1178b5e881301945b88b1d16bd097e17d8055000e01941a6840908163c4c5ff803d0832323c2358c910a3e086c12f8c928833102c204806508e60edc207841908ce1fcc1598c2c8833102c20483b7081e01941cd821b185d103e01e846a88170ef458e8065184d1026032834d1df63a8c930856d0e5a1cc473c8755051a111c2288409081e102c1d8440f80ca3bec2b68ea30e5a39e43988755051a114420492611d0a08bc0ef901f194d102e1f081bd00ba305460b8f9b05d2407c313927707ea3f42204cc0f147e326a18fc055063d101e68c85671a2d0fd60f785d724290fc658e8b7087973c4c64643c59e26322a1dec06517fd0ede0328c2a87633c4c60643a380ca30ba1d0c61b0d410e6e0328c2c872b15b4525431f80ca30a2111c0651839061e7e28f5680cb07340c3831f05f601c40328395000e088c1a49021007a42fc5d2803d217e3ffc6ab431f863e061e111834900ca0bec0388395000e0e6c81081d519d6061c5c5431f85f601c40328395000e064401e8d9704460d24810839b03aa0c7c7ff8ba280cb088c07c8064873701c41a682fb072a1c5c0034395844601941c8cf2f001a0d240e883e71f9d0c7e111831f1c39088e0e6822286af0f542258f6d22090cae0ea8d9a8447088c0ea928d1b11088e946835683af017c6dc4065839a07440eb8065040b348402f8d2283af0754697806580ca0734099807105f60812032c2fb032201941118f5103ae0d340e881cd065600dc0628cac80cb088c17d819101fa3d440eb834d03a207341958065072211cc5f78f9d072641e21c8cd6100be3542195cb9705e3017c5ca41d783aa0e4417882230692075c5d1902103a232ec06e832b1ac9075e65d834d175a1b3c3688e790dba1af439e8751205245a409b8d551b3636740eb807f1aca48a46c8439185e20bec0998071039a001a178c2f1070f07440ea8d6485e30bc411182fb032209e407e8f5106920d84133831d17ea0e1c78b894511e50e3e0ea8ba2853312fc14c438188c606421bec3911a5d088e0e6928d04460d5e6a792611d46362c65a8427045e3612111c33f03aa07442098d65044647ac665422387b203a41118cba867f07546c44065806e109c893907505ee39e42958064865704345d68267070a1b3a177c10d04ce03840024293893e0a4a176cce500be33ca16acbcb00be2f5211fccf700be33b20edce1900be38c2012c19103b6001c01281cd17fe47745ff87511cf241b40858e8503be0d341f887390702106c25e855906ae072c3de81091d9e309a0edc007039a30920bfc3e90a4e0a7a012c007032200940e68bff03b630b4231817e83b70924648417f95fe455a012c00702fe073c6518c8f004a304a0bfc17f0322076c6cd909f0ea239e482e8cba82ff06440ed8e5b05da3432003c191040a001c1954087847e08ec0948f2c800f44d43a9872f24ba44d43a8854305aa2ffc89a87530e5e0bd41ca82ef0ea21ce473c834d007a2eb474280390836063c0bf8785010e05a400342d598ca147c16a432b865608140c88ad10ea239e482e8c2c86572ffc102c2050656064419f837d073649b41c7439b807a365c6a8438f807a365c1c3c1d51b210e1636e870100090df61a4833f03220df41178469215a385c5ca810d204203e4690437d869201b4159837d01f240848568ba286fb11a470b8373821a34ba18fc06d05660c7a19fc2f1032249b4656432d8a3e) (ReplayFast.packedGroup 6 0x1f4462b821b0c52485c13a816904ce263c0bd828b0009080e8a0879a827304c486782030442092409c8ce5202e342a124c20317fd08860988203219e002c6678c03202e335a101c131219e080c8f5822100aa06646a7422198be0664646420981d6096a103cc611fba3252101c131219e002c8f58dd31bea405c62641ada41a3f72098c25f03aa02b400581ad09ba04c402a8c0883cf03843dd8c4a835b002c0568d4b1ad606440ea80ad04ae302463c819988d2079a098c0ad03220d4c3d28c208017075400540479c8639444878e488017002c0988199008e308a0ccc00b1aba0a340988955219e308c0f68d7d04b63532098c1d30016308c02a8d5d2496391c6bc400b83a6002a092cc11180a303c60b801b8946480c3e8400b8016006c146820312aa082402a400b851a433c00d8c11180a3f74398875504062554294853d001604c461787d1181d011e1a3851f0c5d006e14685290a7a080c005835312aa433c098801b00aa405c9608d508037307461484a305a64812005c0450a3e0acc6b3801b001600740cc80af024a011a0ccc887141a06b44628297033104c610d847f0c520ba409886a7045a16ac2ef4131843611fc31482e904921a9c09885ab12c23ee2101c1d3040e08841708055040633946638cf3041f128c07286ae8407083c02a825b04063302170d1eb00aa1e2c35784a31a9d088610382e100aa32d46568221195d0b9e078921885c30b848f583531e1a119c6c642e19f5647ac02a80750d8a1cc41a98fdd1e1a114470a42d9a3d63232103c1d3051a081c192834f06a6303c6038c0d0732116c3b586010c1e0b2e06d8c16840f0b2c16c89f9040d0b668678c271f5630949538c2905a715bc61742cba19e307c60e8451148e0bd43998ea5184a30a41ea876b1f92128c0b48a08851b02b416580ad1ad60a340568c2104ae354c67083531e1a41fc223856f016a382a146c28d015a0b2e26e805518410a760748202851b02b46b58c21051a33848f58e04851b01d436287311fba33f48f58e3484cb15bc83f425f815a35aa127c26523b909260f8864f05b22562117d19304350886078825a841f03c40738cc28413082412d8cac84132e146574207984a3064101c3d9040d08060de8e8f00d63e6c2dd80af016239dc14b829c83ff39dc03541f9822a3b820f6c0e51a4d069624b821a8147028c1da419389fa1742056c19300aa064c00381cf015a01d20c9c00703aa308a056c6c50e623f746a640a9a42e371c1f6857f096d02763298649090902562518d9480ff077c2fc407b9282485c032865a80ef237c46d84eb11c1019611b8eb11dd501465cb80f11739001e0038051019500960768d8a800f02a41cd840b015a0ef40128077076e001c2b683a2800f02b41de802500ee0edc01e83e1083a01fc1a68369219601ec3a9875103be111c73c873920da2eb4896841b02160e9425e809d0c7a46342888719069a0da43a8873905fa1d5c3b187530e5e02542a1802507de01fc00380650746064c16581cb183d064e1c186870d121824301874704420eec179418f88e216ba04ac3bd007a01fc03280951b2e309a04ac36100ca02b426e83bd004a01dc04a82fb24e502b61de851f11ca01fa012c0ad077a00f417d807f0266009403290bf185902b61de803d05f601fc099802500ca0d840568d97031e323c64591b7083e1d4408683371875063e03f83bd007a01946cb8c2700fe04cc1de834d21261d4439c841b097a44b41d28e791d0a077c01e8b5d00ca02b41b090c1066a12241f58e9f0a2e3102056c0ad077a00f403f806505c102b603f834d21261d440ff83bc812b15ac2b78ca480ff0194056822f077a01fc04a87a10ada102c03b8c2e812b01fc1de81a5040501fe1de81a5032608bc0568065069a01fc3d0836703da15b4223820f23ba324a03fc1a500ca309c6128751015a064c01b834d045e0ef439c912d074a145c74f8447083612f473c8e8503be41b4085809d0c7a0bec0c8807f012a0abc0c787570ec61d4c78381a50a86019483e811d0dce1e1c617856d0c161a0c868853283c3359c1748e11031a3cec93b81250bae0a5c90a84cb2181064e117805d000e02b417d819100ca0d340c981a503c200ac0d88bff03f208041f0847300f615b461742019936145c5e6856d0ea63c1c0e592571ac107e603b847f1f5a2a347cd81ef1cee3eec3da8fb901ee200a0f0c06505f606440c981a516e211cc03280ad032606941178b7116be0f8403b825f00f5069658e83bc83270924117800700ca0d341de81e10362064c0d28c930a2e2f342b687531e0e072c92b8c6c834b0d340328007015a08bc1de81e1036209240c982090a52477422d87570ea21d8c73c87391d0a41b4896841b03be042c1578095074a170c25e81cb013a18dc31e87bd034a15b430588e311ee1a0c34382010b9e1bca0d2c22f000e05cc1a68d690c2a07e492d88e3034a047437286f68413322c64d856d041208960e58d60832702b417d8191069a3eb40ef8e850da239e439e8751225a0d9c1d28447032607b603291dd191507861de8249045e02b417d819100ca0d345228a4316de07b428b845b23ba1d4c3ab87510e3241f43b18e790e7201fc1e98b631d0a41b48968b79024607840f283a5012a15b43058445023a18f437386830d0e093c112425f8ada))) (q (ReplayFast.packedGroup 6 0x2c64c42ef80aa319a09bc03303d2446a092c661039e00140e981370cc2001417082ef05f619846a9836f0ea61d5c3aa86c30ec61af403a812518b22d9c6338c6118be281c8fb863f0c1e13bc34141379aba011c09b8bdf17c22f947f68b6c85f70bf44d9836b0ea61cbc7ee82fb16e50bf65118054845708ac11481f303f904de09b8e1309aa338a17dcd5300aa049464a8c8d15262a3c00542ef9292115c2308d091c2a3ffc72a42e18ade159c02a8c9e84df01bc0834119823209bc037829e84ff4a5c13f42dd81e60e42169c5d900090b3e1a68d6e82ab055403442c580aa31aa159c57d0b0e18d2154c05518f10a3614682a90cf219fc49542a991fa19cc47f4297935a34ca07dc0fb052e19fc338892c852f2494336892884130aec1048d68851b249c492867511f50a1e4d78d68850b09b43c084ba841b08344e789c1050627aa140ce09185109961328281136e0a144e3427f8f7a4674137427b931226944c04265931225f4141897684bf255c4b9897904fe25d2127c5cb247109261d08ff70d4108be43184eb10cd088611089c913a90886110828705062732110c9b904fe26f207dc8fb11fa19ac480407780ee03ec27884ed123d011e0238c84841b233c4e5827b13b1082647488ef04fe0a1c473420393fa27ec6db80e71c5d07c602a8c8483cf205c41541c38c9a11e435241af926225ac1e4896e833b1abc6494005839e00120bcc6cd010105d61f3829e823317f413840798066365a005c079001503963de919d04e102b60778b92800b0754002401d858a4322002c00501ca3532002c0e5015a35ac072851f023213243758eeb02f229fc605800512aa07c461c8013003a3b7c188843d03a606bc6ae8c8304ce05d2002c0e502f232040bc80e5023200145b68c0b006640140ef8efd0e6a1cb43828e791cfd0666018831082f3008408c411b899e154a08cc0e5184606b400280e5202e2f8a072c0ad0236352c08d8c1d0042046c0028b950232046c00285290a7a074c6a9895500ea070436286c31982337c398875301ca0bdc117849719de079c3e88ce682eb045c41b40cf819e0004042411b82ea095c08d417582ea02b40d68c2082eb06b408c8179099214a429e86eb0a3e3bac0f8801306220e9400e863d200a077c4aa81d3035e06641a7819d006605d20cec34f18020f74228819c8333303c6b08c3d006605a41338e23223505e60bc81ad0232255409b8c3f1bde30420bcc1ad02320014294853d03a6080c0d0817906a600cc50386b91cf202040ef81c3184d05e64aa8c0f180e30040f381c302d2099c24b81df033205e2101c1d312aa14a429e8c95187e31bc15981c304ce46243f241f18a3e28341a3829f055212ac10d41c383ce0acc00983e10a3e28341a390770aaa194c26781c30c5a16dc191841108720c2a0f3c2b3003a004c28f8a0d068e1504316862113ca070e2c983ab06460c2a0d7c51f141a401426481f10dd608341888653035e0a5c1d58eef0a120b7479241198232353c08c91eb195907060198eab11e23c2208cc257023106b67388054833b10b41b34175a23639e45fc41198232309209ccc4f0c9a315a08cc1190a3e046c09b91eb18223c9c1d881df064e3bf40b487350e0a070a09bc1a1247504c646b8734823700145b04119800a02b4610811b000a02b46108055023204c40568fff196104c60568ba9049e2e0a08cc119015a046c05680551fba128c39886af0eaa03b41b1819102623ffc67d8fab1a0104c65ed8fab17b90466056811902372f645948cf8823306b402a4079822e112c84b400b8066112c8e890970ea61d5408c811b0e5e1af417a82f7140e0e5c0cf819d02ea423a002c1d5026204e44aa8005001601e40e9872a80f304dc098813912aa00148678d4d1846074c6ae807904b6341203cc0790d821b6c364870504b60bbc6df41a5821a04546954199a26e1bba09cc1d5000a04c486781391c1a320480b8e42827304dc0028131219e04e48258c84827304dc002813903323dac62e4139800a04e20ccc4a30d5e0014611413981da308a09bc005001634ea002c1d50009038608681151b59031e21881df0c7a41da002c131001604e400280c703a6433c4aa80e1026e332467a88dd22761b2436087050db6248a09bc13719820824661413781be44ec357822f0d86128c3a9813719dd03866678cd71a3e3f7439b8f410f36074c66840c797fe00160988139219e002c1a98005018e038434285cd1e1a119c6ff40e186a617343d28353202e09946ee40c7800a04c409c8955018e01541a3851f0c5e405c07080df210a08bc167912881c336a46d680eb210a44c2063c005026204e44aa90cf0016347c0638df703a6347c6f188dd0405031e1a3851f0c5e405c6ea8dcd01ca45040394005826204e44aa90cf0016001415981a51852074c1a98199186631648d380e104ce2b443a987510dba39e40638001212906961598d1f188a31442518fdd02d21fdc39a921703a61c1413a8c4704ce070443181df0ade48bc62b4005826204e44aa90cf001604ac00281e7192a26a422c88d1090e069491641e7801604c4867813912aa04ac00281d30442318461981e718b108862518fdd245a1cd43968c3d1ac21c1436d82ee800b347c6228c51189e128c0fc8fdd0e6a1cb439881d30dea1c1436d8755188e) (q (ReplayFast.packedGroup 6 0x39e482b8f3a82bf0d4c01f852900ba075c2b682fb094e3a8c6e1872d014e39e43e983230216057c07fc0ff03b90c8e02f923e85f711cc63381e118d1075e1a9871706d2481435984a714e604f20cdc03f076d061e253922c8307075c6d8416d995a017c657413786c204dc00283b1197605b409b81870762060c0e68361000a345419141838306468c65b41838336060c17d419b833615b494a419b873a116c1cc891108f232fa0c1c4c90306073466784631dfa3e940cd41839d461cdc39886bf0eaa060c1d08463033749e40cd8da4874333741d09264879b017c67a43c399c2017c67843b1a3d6061a191c4b50646241a0c3c13702da061c65a419b806245aa0c3c1870e9234f20c3c361000a061c6c483b100660d842538ea307861cb4398819b1cf21d5488d912903be3eb4229418786c200146c48187076307346a7418780660d4c2538ea3240a1cb42b68e790fa6446c08581df030e3632165c353094e3a8c6e1872d0e6239e43aa85f083330d4c398872f0eaa44ac7ce4137826e06649548cbc83b732b49308cba833347ac09bc16d067e04dc0b9926103a2076a09bc1372392073470c41378ea239e46c58137196905b61b0816d000a032c0cc41c58ad607120ccc42906c20b2c0b680050832066420f929523d615ac608419986c2001420f84dd000e0664604819114fa29e421291c0833313248f58c030762118c1cc929501560c943b583cd0a620e940cc809a85970b2c214c429065a3c4a214c32d06c205b40028a8715063034647871706ae109e89484258ea64ae409e42cb883205b41b080050596107e8f58c128597116c1cc91eb1dfa0b2c318441986c205b40028a87150630341c18c8f06a61c5c64684c90102077c8608c930ada3ccc09f813c82db05b46c591eb197905b620c805506a215940b6839b017510669548c0d081f0d440f4808180660204858803322320204205c3c720f21b3a1b9d26518cd07ee1a4806d054a149407e8bef08e63c5c0fd801107560632148c0f708e6048c76782911e2d07260f485610a260d4c8e490cb0ea61d4400187011cf2440c0e480c3010508ee528835316ae0dcc6a140799822325403c8c5081170f9c03780d70c760464045823b1ecd10262b388c0880f498c6304189833e06221fbc7491a890fc609180d687971d2462a43c98e9206421e0c4070aca15bc68e43bf8dfe354a1dec3bd0aca25c21dec361001632821ddd0a31f46142a1abc4511c9900e6077835700710ee61b08005174502b60568b9684e31474476411984e217ec08c422b845630721dbc22717fd0d5e305856d06ad0b2e300860b05950ed60028c2a844f00cc11343a386a6496a1d0c1df21810e6e7f3909921850e5e5e984b511a50e4630a84a705f20e4439a832924a10e4687582f88707001c63a40cf87ba045c0674363869e450a110cc1f184e1144110435b80d200548fa435592ce400c4ae8e69225d0cde0038c5a866b001c6a5432d86a60d3c607431f86a6302218ec5cf094228d20e2c49f03890bee0038cb085930d6492d420d8d461a9c1399191041903d609180f502c10ac60038c7c816b11fc05a4147a10a430a01dc7430dae274a01cc35d089e0f547bb80390eca144c78d4039822a0f547bb80ef0eca1db473c874d1e361bb48198039010610c428a81470076434c15882c8854f0d3c38b423585f61d4a119c0071811019e0db8066809708d4119804b054d0c467a88c2286170e647f0894a85c702ec0b642cd88a2465a0aec3170846457c38482cc81b300f406c852d007a0d544a580d9201e05720b2c0071841029623f80ff05c6029488b917f02c9029623f862b01490c1e1d4895b14560f2450542fd87aa112430a83f685f7000c73942ef8ed614b442942e1800a30b20f8d2a71921002e0ea800b1846002c0f88c27000a30b45ff856712360a363a987011f5d08ae17d8b6083e3002c0e78c1c801700840054047966201d2005c0471af6011c6598047001608ac0f8835b0c7e0bba115c0051b01002e0028661039e002c1a3828d008e384c7078d530c7e158c2e78a3d0eb617844ae822a808f008400281cf05c2011c17e83070616231c688430b922e3f72183d0171cbd0bf670f85670d95011e18384571aa615bc023840d19d90b8600281cf05c20bf418586cb17e6344c8e28e5e86172f1c70f8ce709aa354a183c01b00a90bf61a7907e85cf1c147d7428d8bea195c7738bc0808f18fc146400b839e0014005804718ba32046058c8719060f540924047801619840238e4103a63574229860f01e20e6457040478016073c173863f06b6074c6ae890f1a0600847068661008e0bbe2b1851d03d23ebc383854e851b0a3449442e780160014722890f03a63572005c00b000a0b9c4d9828d078a0bbc60a91eb19210b9e00281d32582358417e856706a20b9c4638d0885cf118417342fd9cae47ac68942ef8ace483a146c6610cba195c773919f1f6215ec14685db03f904961af81690a3a07a4256400b801600140928b6d1902302c6438c8307aa0d7c019851d03d23bca092c0210249002e09284dd039e0014177800b00aa0bf45af91eb16dd0bf61b687530ea20bf4380904f1f5e3032005caf300150bbe177856706a201546308c5f14e629bc559816d0a32481217ecc0f05f700cc235400b80aa30545bb8a9d1922) (ReplayFast.packedGroup 6 0xd4c049805f1b5503e65ff80010022059486781eb1851033e07c8416800300040e880010396033a000c01107c2000409f806d0052456c1a481bf039a0a7c25a9297025e060c5e988f504ce368c719412f83c604bc68a413f985a000400880cf00ae30a424f81e2819f03fc09f8c55182a033c633413fa4c23072000c001039a0ac40038c09025f07a42b08513239208d4865400181fe0644008812f22b60d2481080dd027e001c28b8cff1b7a0d4c00082671c5904fe008915b000e49841e181c91b5504be19b9261056103fe008812f008a093c02c84731ea204fc18b805722be13340ff82d7024e03fc0b0413f80223d446d18c28827b11cc84d41398a2e1642097c007025d04de314847f082104a60948c08825f00447a88c2082533ebc62d411d86a209c208dc1e91801044622d84691899042e181843e81d70c0c7e8409b81563512047c4a7172901461b082e0806b116c1cc84a705de4a9a008c01103a2004401a81d30221004602881cd002200d41b0808f000a026c5da8b81178a3594067c4f71d45026e1dc81cd05e1023e02881cd006a023c5c08bd5178a07540f48d6524c615842538eaf0135023e0e681d502150146047803500a22d8205cd0831d51023e008803501722da45c98b81011e033a05ccb930172033c0758b60819f2b443a986c300e62d8205ccb5f12422e32049c267000304341c286cf212a000c0008a55038d021e1f0808708e2063479d864d075a0eac0949173012501461b080050195004601a80510022033c16e80b90223032c5b040b9839e02e207ecb7100a62fc205cc36107ce03dc5e180b9000a03f45ca801b094647dc5fe40b980aa02e207ecb7104ae2f1a067c035019e2e5a061c2670185033e08881cd03aa00d417880351745030e1ee834f0a3a07a43a786d70dc6033a008c05107c211cc008812307e21ef4221401180a200d402e80c30a5204441a480fd17de00440e68f170726180416a8ac305e90446061803500a62d82061c035071e00d406180cb16e9030e0e78361000a04440618b6104b60152088cb6716fe231c5e540c3836a2d82028c035172e030c0288035039a042e1788ba281b7183429d40c380a200d406180bc81af0f542258615073214bc17e90a70a561da2061c0cb23d62d7a05ecb6f00a62faa028c1d5006a0d8400280508173002c5bc405180a22dbc0978f1280a301445d2814700a9026e3c6865881270adc35140798156230201ac07903aa00d403c81d1039a022e0b68cba806b01e40ea8749006a01e409b81d1039a093407e819905ba026c1be8ea3040a045c6a84035826e01e402e808b012600d46558361000a02cc65e8351015644cc3a9872f05ea0e4c2498409197d00d6049813700f207440e6805d011602e40ed803481733364668805f199d00d60558cbb195a2a9c551803481270d8402e813700f2022c0498005081e0fda049c05d026e01e404981d1039a0d4c04583e106920fdc05c8a5121562d5c223810b0caa0464927823a81731d241a980b90e5a1cc473c87550fa60da4085856d1e76351a05ccea31a69024e02e8227011629448ac408b869207540e880fd17de11cc0e68f1707260b7430082f50e6a1cbc3ca8705011600440498ab9070e332c2178cea80230d2407e8f1717de11cc1f0806d1e5600440fd8156812708fc68d408b86a63e7203cc13706c2024c03c80cb00aa00141b1808b038202f405c8cdb08b23c3205cc0cb00aa0d840028363017102f61b0800506c6344c05cc56520fd022e1b080cb000a0d8c02a84dd016a04441e0907e80f301e45ff408187ba439a03cc093065a0d840198081017201e438b808b000a0e6c05e40b980660d8405c808b000a103c05ecc551b2e326205cc4dd006602e46cb845114d229b421340b98e92313a045cc971b2e314a040c08106c2001461681cf045502060498081065a2c1c615408181260cb405c8165026e0174616808b0992020404d81df0216156476880d70445022e045810b0135022e23f82e91b42020404d81df1e523c9c19c82310116088a05cc2271855024e09b83610126032c02a80050b9a137408883c109ba0d84961409397fe024c2078361076a30b204dc353212e44f420587d2812700fc05e80931806026c60884690389026e01f80bd000e024c604819b182a300c09b805d099211a40558f8d0ada305c2388f3b0c9a030c45e80b90d4900d62538ea324ca026c39a9073031600d43828188812702f401f83530e2e024c3a48c50812702f41e4805d026e00fc0cd80bd07961324049856d01b611c479d864d031a43040618301014207bc58540db8e92315a061cf3b031a43041bf83f4812704dc0cd80bd01860cf40558092818700fc0eb856d0186036c01f8529083a0b2c62b8139031e077206dc7491889030e63382cb18a902f605e803f17fd02f6003819b007e04dc02e83530e2e04fc0b980bd193e2a4c5478a95055204f41b4856d1402193406d818d0c4a18741d585931eca046a05ec13f026e04cc0cd803f00ba024c2b68473185a0784617409382e60d4c38b8033000e066c01f841d06d2457419e86b321961d4c3a8818b04a239e40d187d30dee024c15786e5101639b408e8a7d153a02f47e084c9039609fc06189d6827f0d4c38b819b007e04dc0af8c9f15262a3c5e98d53027e0bdc2b6872d1402)))) (q (q (ReplayFast.packedGroup 6 0x141de82e908fe029431491f90d461a9c139809280af00041b081d5000a30b400081d500ae159c01c805900ce324c043cfd31f5d019e1b08011037a00040e98039000a407c0ef875d042a0e7400081d5148e236447581771491016600081d500b1015e000836103aa00146168567007200040ea808900930e4c2498c2e8037075461440038006006c00081d51835006e00d8067002200040ea8049062e0e7452389f280930d4c00081d50036015c1ab83650ea61d44397820713ea413c62f401b8022019c022800106c20754294853d000a006c18b806b001602bc0588c2f0c520ba480f847f0d460b0c32f81f30f4e162488f8048803700041b081d5000a021c6338c99193e006c04a8ca68123318462c80c31865021e00081d506a600e40488095010e18fc48d87570a3a07a48b1409580020d840ea80050c520ba423f86a30d4e029415f8093a31e0882048c00103aa05f464a4087994249647ee4067800207540b2403581223eba001c353000200d40338087000607540494003806a019c0088045062e0c34263842307560eb412780010a5214f41a38709012a01b401482ad004e18b40468003141e494a04ac353006a00440228067062e0c3425e808700020d840028c4518aa07a43b940878022011418b830d099a12f412780010a5214f40ea81bd03fe0b5c09381fd03be0b0c79e80870ee6015a049d2a71899022e00081d5148e022617a82e70e69021e9538c5e80cf00041b081d5000a30b400081d5007201660be8c28807300040ea8c1c806b064401a803880af0d84000800503e100e600081d506a64a9c61240358002075401a8c21007a00041a381d303aa0a4460e8c1f183205a47d7812503d2099c71b870301821ab201ac361000207541704001819600e40658035000232ec56880070ea61cbc02b8001002230ac6aa80291fba06fc6ca4057800235ca01ac0cb006a00e60e68038806b00d40e88038806b00d4000805700b247ac66c40578002015c6a140358002304c1a98f130069016601c8057073200046b2805905ea1cd439986f50e0a3a94033808b000200440b48029073235947d7832b010e36447e4830b02ce35cc14581bf012a05ea043c0f3127e0cbc0448331005202e44a880450f7a0394443828480cf0a740008d2e80b300046aa4057802200047a8833e807300046154035800200d46478001067d00d60008d43000200447a88c2a8003032c000400386920f9c0674001800607340088003007200a40df8001059e00d402b8191030e001c0088029037e352a02bc011005206fc7a881d1000e015c0a38011005206fc02f8e2880af381406b8d48806b004401481bf03a23584003805f1c0d000e01c803502ae015c5ff81cb00b2059408a801100561164867806718e2029c5688d970ea61d6400187010dda05240a2827d21b5016608a845902c1015e01a81570072116402b818700220cdc8678c6680af497c8ab40359836000401c8c27065a016401a8057181a072c06b8c0680af004402b84dd010e309406b80d903960b12043c52f12be31d201ac001065a00d46028147181900d60008039065a00440de80930ac200d416f81fd03be0dcc8678189129638e439d8c5f0a2e43ea01ac08707aa035c01a8c58810f317c71c808680b300440008039184e060c02b82330072060c0c5856d0ac2004402b8c21002201640de8bf514c630b46178c191f36407c174847f01ee07bc5a3418b8022015c4af8c208307004401c8001065a060c6028451232e15b45e78c168313499462d418380720044000832d0126158460e8c2d1c72433c610417f83be101a0b0c97f22ad057e18b81bd01ee0d6c8af91ef099a07fa01cc00102be07340bf803903a2358a01cc16102fe060c0c48d411b0e2b9c65c8aeb007106261a78011069207448ad902101ba358c9418d2c830705fc688818323d639520c1c16102fe37dc0088d1122b604ac4d4839682ff0a9c24f856b240e32da0b0c161039a07446b1816d80be354a0b0c1cd02c200447a8856b0a5e15ac1a782cd1a9d05866d18d8e82bf000461382a71851055e0008c26828f0f5401a413f9d460bcc1cc8c5e8127114492f83648003024c0e68000825f074469b40018022024c014812f037e000409f8191028e0e0419a84d11d461cc43aa91c103a232ba0a3c011005206fc0ab8ea30e621d540a34157800e381209fc011012600a409781bf03a2057c09f907b1e2504fe0ab8615027d055e0088029037e02e40e881571a9102e601481230172027c782415f8022024c01481d1025e06fc00080071c52017c7024157995a0e8c690412f800204bc0ab84b517a60e741cc891282af353c75187310eaa34f40a3cad1196904be25a8bd3012600040e8812f073a116c1cc8a1108f2153209fcf59064e0ca401a412f8126074400080ff1b4638ba07fc05f1a9d02e60e88bd68127001c00880010172024c02b8c20812700440038a47073a49744818731062e1d5404990f518e903e60498f12810f004463a90cf010d02e60008a47185215ac24f82f30e621d548f4836f06a6187a049c34d063d021e648926118bd000600080ff0932004407c806d069207448ad81cd204205fc15280dd04ea1444126808b06a6024c8678087096a2f4c47a80b91b9615b48a88394817315ac05c4093854a14440038d5b000e) (q (ReplayFast.packedGroup 6 0x414092800104b500ee1f7800b1a6a00ec1f380f7011611f41a08ee9216e47bc2d980cb022f0e7c2c6838b096e054a01dcd53011647b406591fd06be34846a58d511296045c1ee83a90e7e1cf401d87450eea152c21940d78686001201ac007010a05e403c803501ae0d7c0228f4503a205dc0644183812a038445b40c997222e5c5cc80c9173d035e1af817700a103060558050812b02ac5ca403580f2333403c81d50416074409280d90182035c0458035012901e60e6807882cf02ac5bd407983aa01e40e8816719760f340b6c55d1375059e6758ff11aa501e60b381d1026602cc03c816c82f3074415e4079896a0d7c03c817917ee05de0f4816080f301e45d180ab02ed01e62ae807902f7017c5cb4179974202ac6b888be82ef128c45f416d826602cc25a8b95015622fc5e98d5482cf059402481e902ce36549328d5282cf3fc46aa8faf0e060dc46b9416583d20364932808a807700ec8b44161806605e46d24043836600ac743920b0632092c8f9837b008611d40d389150baa477a042c0851849055e0f48e991f5d02160038003010a2ffc0ab8f4502bb2d84019815d1cf24734613415fa22a05741218c2082bb1ae46d28b60829b04540a64157839e04dc0ab8c111fe2304a0abc1371d0e05266148c21053215746154085800e02140a48bfe829b043461e414996c20166019835f00b236920a3cb7516d638e45b84145976e3ab209ecea316e902165ff8003010a04de18c87c8810b000c0428c1d093a30a2042c3412296308201ac4a70a260d7c01e8e391d463d6439a872d0c26181c3ca8e790e721b64896841b074e13048168579010a04341ef4007801634f4003800b006a00e465a81d51b123d740e680451a9e35b471c8d84806b3094005c0070016306c01a801b008b0c4c8794041842621442d98eb3008900d660d801b006a32aa014c029037a010412540359e8a075469c81cd026e37646fc8035129504de69a8e391a7d0246092805f01210106034801180860104130400b800e002c0088f4900ce075402881cd05ba0364019835f014a03140454045808a1102000c00103d904a600087aa824f000472941258002357208ec001190d04460008b6c820b00046be40f9800215c206dc0011be103660008d7e81af000456f40cf800235ea061c0011b0103060008ada8173000472540b580022f92052c0011a4d02560008d6a81270004639409180023742045c0011a9902260008c84810300045404067800232ca030c0011a05002e00583191ebd002e0008310800f001c6c3800b000e3fc419f400b984a001e00380610016306a030cf49000d016635c805783d21ea2003c0390036001c001405180022e6a024c345229500b618a8e871d0227a2005c1d51f1e07340e8800b1bf6378c6ff8d530abe036a005cf8f039a07446a18d351a6e351c2ae80da800f07540008f2f005a07446ae80070002002a022c6f1087d00e60008d788037000469d40119e92000a005c16d1c9d001e7f88d7e8007308c000c0110042001c1b08001000a000c65e40078002001c0e7800a8023000c00081d517fd002e00081d5000627fc23492330ea61cbc7ee8cac800f001c00081d5000627fc2b2835100060b8a003c003195600040e780070002075400189ff0aca32b47ee87310eaa0db48838cbf0b9a32da003c00103aa000c4ff8565180a3f74398875524660db48838447182e303c0e982e90c52301c09e820c8007000c0e780008007006c00081d500a2001c2b2805506c200e4008800103aa001c2b2800302660d4c088800b008a120c02b83c505b206f418b922d1332125c0bb81d30a1e463c4e140458022000c099800103aa00e40058045000e159c2b285290a7a093c16c81bd062e108c18683ad0756131c43e84cd05ca01841148651049213e42e981d30776404c10b861b07d217fc1368c31020a47ac13d8c6c8073012401c800308d20d4c1468366807300040ea803900af000c630811512fe44c201cc03900930534003403980020754003856700060d4c000846906ce1d4c397804905e9001e003801b8d0a000a003c00103aa001c028400b81f20e0a003c007000611a4206400780060d4c003803908d20dac3a98701002200040ea9207092e002c0de81d302520c5c287899d231e0b6a005c0392426006c0004003800600840018057001601641b08001000a019c80b8dfc80cf04740014061802206f418b8045000214a429e8423061a0eb41d584c705ca09042eb850f00c2092202cc361000200140a68dda80af000c005802106a6015c12b8361000200146a985651e26386202bc35304ae0d840008005016a0efa005cb8700070044033800300b2002c0c8815d00ad019e001800b18350166001800b00ae0d4c00081d5032200440228317061a1334263842307560eb412780010a5214f41b0800518aa159c62b88f90329015e001800b000207541b08001000a31542b28c50801700041b081d5000a002c616808b0071002e1b0800100ae002c0ea800500b20224653801106c200040e9800b1ad207545508c9b06a614a429e80670a3a07a47d780810e06310c39e815f129635da044c001068e0d84008800505d2407c23f86291b421a8c161865f0b1217dc1cf813680cf00040e981d50a5214f453a809118d203dc34a405980020d1c02b836103aa) (ReplayFast.packedGroup 6 0x128c3078a1c8077117c060839908be074401d812481830e640e6834503a20c3c6668bd306f2037417983ff0e664884034408f8196023c02c40ad98ee18e463f408f8196000c04780cb010e309c75a8c21219e00b2047c0cb185610741ce839908be023c084821f131611d403486371319023e13c80cb0396307494e839905f2129c39a86f50e0a145c0b4926521123d6486d8e9d03ca091c3024087810e309405981cd173a0e7401980ab1b4a22ec35d84132572353a043c105011e0e6422f80b3073a021c06084831299021e5dd81d1015a2e8c5dd81d1039a117c043804502362e5a043cbbb010d023e5dd8051083a2eec1a283791746073422f81d1015a01a404783fe820b2eec5b040af86623c6204dc64d08ea3d0c518837b065e0cc43c08fd1062a154c0508952812b15a4057408797323ad45cf40858572154a034c6150c16025202cc0011859014e6318bae8087026c5d2403585fe1cfc3af83ce805300040614011a0ce356a000c8c70022016400081d500510006008804d0002010c0e680b300a6294401a83ef00d100d601a8069873a104c45d40538022014c5dd8011008607340198035023e353a029c5130002010c0038053000204ba029c1cd0c2a34d41cc8128808700440148bbb010900a60008c1a802b0e744a34011802200540e68b60802300a400a80010a8600440e7804280233a1c0d8802b0021010e00a80291d0e07340a4403b85562962014c003039a00560008543010e014c00a8029008604140ea8b951746117c1cc83ef05f200ec39a87330f2a3a940348a5903a22f9c55e41058a8600040148b9280d3129c53340438002014c00a8543010e00a401a8b9c802b021c0298b6123fe02141cc811708be000460e8c2b037a0c6400a80690f260dec1af85430a26129c17c803b00861cd439983d50f2a3a945338a59012a04142c18f030eba06ea082cc3d08ea310a04aca411ad1021e0298157029e021c0ea800101660fbc1ce8399096a056404a8ba10166128c4a781050221025625a809517922f4c4a7415980022efc0b68bbc810f000412e81d103aa0c3c06e8159010e354a0acc17d02b2117c6a4811b1aa905660008aab1a820e6400082f30e6a1cb43ca8739237245a46f5414f80a6055c01a8b9d000209740ea814e82af014c5b0815723f630744fa872d0e7230a48b48c2082af30ac04283ef073230a45f484b5073a041208dcbd30f7d014e00181d500a60e640ab81d1024a03bc08d41578002006a029c0350071010e3c783f880230c64125801123e500a6024831900510006021813303aa073c00040438266014c03880071fde010a0a9cba31ec635ca021c1570266014c03880070a26054c02981cd0085048e02291b103a212d41f781228087010c2898053026601c400381d11ac218547ac8d5080a7014c0658c2a80a7144c0998053000e054c0298043184d055e0218d9082ab0c648f94153a37647c2094c4a70a720be2091c6370251010e0998043039a04cc0218f5d024504a65e9850c824704cc02181d502c9046e06c8391011504465288ba281af00ac1aa40d586721d02049d0c70009022606b82c68103475c00240579d020012021c0430536045a021c117008602040448421010a0d7c08880331dfa015c3964089810a0fbc001847723fa022409183eb148e110c31e82f50e6a1e646148c2b06be15740f48f94811347f423b808506be024c042839907de0e74044409f8db247c2044c51306be0bd439a872d0f2a1b641ec8c3f093e157475d83f314250206042835f000611dc8fe8f5b0396018c044808101272bb46204081810a3bf4956872f0236002a031c32f024643bc04f8a308087010c06a80028087017408b854300c6010c0014063810a02040314089825231ea040d1fd0291018e01583ef0a86020418d80930112018c1cc84bf046e13641ce89f0829f36246b682a11b0d04a6635925b186d00ee1af85130075047e1af8156822f0d7c1388001183503d67ff8bb881ab0c541e84001918e0002058c5630b9e18fc49290d7125102be305831d0942469451b406ba3fa032a005c6cf0e76047a000c00b010a00047f791fd184d0006000800b010a045c0358c2901620c4c52f821907a230ac52385131dfa1cb405791bb193502c6615839d148e307428980d5025203d4058855f0c16288449784a7143103d623b80f5185d04a60a38b7908ee03d62af845d142503562898a4706be2d8407a80d518ee129c1ea885281eb0ba42408f5b065e03d461092ad183103d609180f521de110c04fc09f208503564b28c26816331fc4b28c9a815f157c30589f3224a2812035ca47073a04a418c8bed037a3b6c1bd879300d600540aa8159029e02bc0588fb101aa3b244f9898713ba27dc3388296825312d45f48912822f3074523839d1856137425a84a1020b157450c40f787fa41441fd403ba30e0be2005c0010116021c01c4001800213741f780550015000600080f702a6041401d8e751725041673a805081ef054c0458d35007711f48eb400182ee000401d83ef0016054c07b8055068e04148a5849d1a710416094825a81ef03dc0be810481ef03dc1a383e708fa3ba485b91ef0c5a045a000c00102ef074c0a9c3ef0196002a000c03b07de002c0008d1f00360d048a58055041e12746ef4001800211f48eb80ca8003))) (q (q (ReplayFast.packedGroup 6 0x1f406a808d075e014416084050326024a028c51f069613ec02b4013802e0754009404b88060202009c0110026038c0818017000a0d0c28f804b00a202a403980b300a6031c74891ab1e02029c02b87db09fa0212053c1351262029c4b440c7800a0d0c28f85410a02015a029c0170026004408180e300a6012a054c0170022012c02882d30026038c0818053800a0d0c28f808100a61f5c14f4053873a10d44654051851e0012025c013002e032402980b300a200440958013073a038c081801701021a640254073a3fe0012028c051002e00141a1851f0a82014c02b80b3002204ac009839d01c6040c00b851f0a0213ec03981af0aaa0c94086811503be05845d74073802204ac1ce8501035e043408a90711b81014e00b800523fe0146008812b00260e740718103002e00141a1851f00e618040288053053e208c4098a47021a1b1c69440538c36001428f8dc707da0e340668df30d1e0202028c0110256038c08180b300a606bc498896b0d3246ac1e3805080a7043408a814d00a63702039c0cf0cc200440958013073a038c08180170a3e00141a185410a52073c10e80a904fe0a7c40e88311046204c40c85a1021a044c141826a809706940d74023928201948644013802e00147a280170a3e0014008802303a6040403e8013011a04ac1a181cf005e01cc310862d009602d43ed404b941a0a7c025899f01a901ce01180170a3e004c0028343039e00bc00881d3020201f4046812b0a8212bc0638333073e162403984fb0fb628cc2a940c78a3e00145068343053e012c255408d8626280a009c01700460014009851a80b700141a1851f039e01ec2a04013802e004401181d3020201f416980b30026188402d808d016b28cc0fb9076811b005c00881d3020204ac3ed405b800a0d0c28f829f05820354202805b0125004e008801703a6040400283430a3e15040468013066616dc75991110965023600b851f000a073c1a18541242e004401181d3043a00bc13f810100fa0b4c14f83e301aa1c2404682651ac240dc5cb408d860a009c046822d04720bac32d8208804b0f9400283430a3e00942a0840101010096012894080fb00141a1821b0c5211ec01c407390423b8c41c4039882e10548878389073d009632d80d5046e3ac2011c017000a00448ff91fb03a63e3c484810105a604ac012803900463bdc69540259ac23a4c6b481150b9e2352008c01703aa0044063807d016a00040128072816b00046488bbb16ed01f60008011018e005c05a80d708de17a402c807d00e7000403986c50d7a409c5d240d780022e9400090371b2502d6000811d02d602d2063c011018e00046c5904b1859031e00b8011000200a406380d71aea0f6c61640d788de0d1c87440c78002364c00091fb20ce35d2008c0110107075400b40118022005c28f8005068601bc14f83d30112031c077808301c241a406b40e1802e022428f8005068601bc14f83d30022031c0779069002e020c0778f730eca001428f91fb231a31da041c0ef022a117c7b980830ec9031e00b80890a3e00141a1806f053e0f4c1f380e10021020e1ae8e790e9a031c04140e184f209a40708d850da62e72070cd8504f209a40848017000a0e748fd87790ec2232206bcbbb16e1004600b81d50022005c28f8005068601bc14f83e70112033c6b082690da62e5a067c1d3002d004600b8089002e00148fd81d300223582064c485010103066c58bbb174902e622f8d8a815f04ac05288b6814f029c0a18050808311bc02040a5821a04546e440a186820cbc32684751fa228c47be80a11f65028e23a837b0c9a11d47a18553065e03aa043c313099210ac18480af06f5014649d8991028225b201cd067184237a469240178072005c02880011e8a030a028c051002e00e400080a3039a07440bc8043016604ac0c1808717f640dc7304087894e02940e680011d46021c39b80450d7e12d4813893d021a2ec2052c001016a40dc05c40a38002073406180491b36022e0008d751b2638e46ab4051802e00ee0658058802f00e400b803b1e8a07340e8812501b200f602f808a8077005c01c803b039a07440bc812b007a02cc0288182810f3a8c39b86bf204e0322028c0511a5e04340438ba280a33a8c39b86bf204e05ea01ec34906f23e3c0bc81d1039a01b4666902100920374201829f0a2200f46978d910ee235ca01ecbd3007a3a8c7c8872d00be35a46b085eb0ad238e49158dba807b03846a980351ab100ee01c80170076033c81b8050807707340e8915b014a049201ac5cf093e15a44cb8e691329005e06580030072032c1a080c11e8a452c00b8c27184200ec60c4017807203047a2813701960d048a58c2906f2111c7c7806f07ce0a7c2928105002e029c6138c21185e0d7401e83a90b9e00d200bcc29022200ac0d880d71cce005c0cb80a3134e148c6158c27184230bc2b4830682233074615805f183d041601c8f4501960d048a58c2b184e308471c81cb1839030601c80cb02ba0d04237815f06ea2d8461581451851029606c808b014a1b840674087815622da01dc3dd0ef100e6065803b010e309419f8039039a33340248d871ada353c047c517093e05a41298f908077032c043808f007603640e690f303a233340248b491b2a03047018d911d6a35ca060cd65073a0e6431b8d551b3a) (ReplayFast.packedGroup 6 0x1347a481cb06f63d6c0318321066200b431b80390d16246463f8d690592310a01cc27f18da30ec1338c930c1a27644ea867d0d02276c4e884fd02dd00b67ad82e90141009600b80210006004401680251e9200e41cc8efd0e663a9402080ad1ec6318464d80458c16013c1948f58808300447a480391dfa1cb439c87350e0a3d2c198804518ee0d648a284bd02fe155201ccc5f18ea38e4645402d98f6325c7a48f63191d009601284dd006600440008f490396309477e87350e5a1c1439c813b027231dc5458d6106b244b48a2851720de18541d383d700a21e4200bcc2b005a008400180110072010425a8be905ee1cd435884771e920dec7ad832f0662005c051865300920e640258ca108ba182c5089123145d012e025845d0ad228b2025c2f70e6a1bd463481a11309012662f8c8d19260684131403980060044020802d0042000c5f484b505ee1cdc35f804905ee1cb401c8139192900e617b872d007204e46308095193500e60088481184e0e6417b80390e59012600880331e92317c7508c8c805b30ac001802d00820042016c02100060044023802508ee0dec7ad832f0662005c0518653039603940168c8d19423a4c22e83b301ba2544101402d9d5a127c39a8795005a1a2c9554025808e00946468c95008b0d741ea8517013d0096756849f0e6a1cb43ca8025005a04e464d8517009500b636f8c92804b3ab43968e79093e00440198481004a00b4756872d093e30941cc803988920f542c8876b0a5a28b2012c025005b322c28b87910c2a0892012c01105d20d7496780110b56140c4b081fd23c2058a010c0cb00420094001801116ea2d9c0168b6b222a051c1ac813d08ee1cb439c82ff074a43bc0628b62805b000c0088041004200945ba851700710096065804518ca2a5c00880031e92009464e8fdd0e5a1ce40168c7b1296106c64b84bd1eb60cc4024404f8c163d82024cf5b009e1552022c0110006016476d8011000601640228049008e2fa425a813f0e5a1ce47ad8331009e155425e841b18b631e463a809518fd016600180110092011c02e802517d204fc396873900b204e463b8c61011e325202ccc5f18ea023c4da4049a3da433c18a89e88043032c01040479e920042010c021185501165f6809a80830c4c043842b04320cc450140398022000c7a480bd16e6127c14987350e5a1e542c8804b01fa2de423b83d11eb61934190832f0662005a010c1cb16c200440018f49073a291c48183190041009618c82008043309460f8c290a2e185424f85390525000e065800280230044012401b8e723a9407b4011804207540108041008e006c0088d3d007200446a08045068a0de4024841d1a86145c02c84a70f2207440344059839a004469a404980223bf43968d3f06ba0f548378152808f016401c40418042075400d802109ba00440e6839d259212d455589128043012401080490082011c00d80110352453407a8dd2809300e4024851f0082011c008801b189a2d946228efd02d21cb474d8c51240246346244049808e00440208049003601cc01f801100022d94622851702d2129c93e8f5900be3a6c74e8f91033e182c07c82110f3901ce01f8c4c8083011c03980410072475c22391ff23f60d0c28f8011073201f419d8d1f00de022414f81d307a6438c0788ddf0616358203ec399088e00e41a1851f003600446288c4513ea3124396830b1cf21ce4627841b0136022425e82d318ae347c2aa85531dd6173c1ec81df013a0ae413b90e313a602fc4334041802201240208039008e00440d480110036032c622808f005a3122023c011008e073c02440738036004469e4051894a08f2025c60b0ad214ca024c0cb18a5011e00885290196306a00dc0110002351400d8f450071006e00d807d009601cc026804901660144023407d80e600cc00d801102f2073468f8d431a6a34fc1ae80c480e7012401c80111726006c02cc011199a3502024c049003600440e68d3503aa068426e8d43155604c4756404980b2137400d8349002205e40e6812b1f1e0de42238b9303aa012425a8aab1a7e004468f81f907ba2e9c4ca8deb0ad237b202cc01b0022001406d81cd03a20242012c0110002351200dc00100223514008801b0049011e0088d4080373d1400d4025804a010626e8055008100960128041008e0c8402b80ca808f010402a80250082004402c80cb00e6011c7ff81cf1ba9011e0fc804680e7074c5da924304b6073c5d9405992aa032a021c06f02e9009601c804323fe010c02c803900e6242428f83410022347c0e991fb1f1e0094169805b053e008c4a287f7039e0154251822f04ce3732039c04300722424008804300b200e468f8c4f03f20f7400891fb010231242238ba680b30f9c01c806f06820a7c28f8043819601060088c1a8073004400d40178216154a009c51f03b201ea008c083002e004401c8103002600a448480130022000402c8d311bd2364a01cc01300020104014830f01820004009801700820044014830f008602cc01c80ae8083004c00b8001005201cc01c80b9002e004c008802900e600e400080591b16266c698403986860f8401c804080e70044009812b0002029402c8ef1118500e61a1862908f6105c01c909c80a716c4247404b8a3e00141a1806d00960a7a028c51f000a0d0c036829f07c6)) (q (ReplayFast.packedGroup 6 0x4602683ef001a004400e40058012004c00f80050946073c0104005803e0f9c03780090026009c01d8003005e0174012800d06820bdc396873923f601240119019003a147c0028d5e8013009c01d80091eea007a004c035005a009c01d8133001a3e7c01092b5005601bc0044035804e00ec00680df204a04dc00f4027800600bc099800d004e456c187825d005a03743b88022804f07540098003005e1154099800d003202cc0008179025600b41ee810f22aa24e449d802308f60c4c0198035003d000e001803b1f02003200bc00b01e2009a007c01d000e00bc02a8049016200ca003c00d007e137400b801d008e00ec0ea800f000e00e2023c003002e002a001c003001900fe0068017003a011c022803e808f011c01c81d5007d011e2378f7f007f015401d4017802e011c01f803a802f00747f78013008e00ec00c81cf035a014c00b404783aa0074023801280970f540254049868611ec314804880a7075401d804f209600a2028c02d00660f640738e64809f003423b804f1efe00ea027c06b0019012e22490e4809301d496586c506721cc48048540800f0fbc0388006808f0034022c1d1008a129c0078513004e18543c84045839a0082020c1d1004d003e00581cd02f23d1401085131d461cb401692b1005d002618c81b702aa3a0c007809704aa0022000c00102cd00f600080ba807700045ff403980023432019c001197d00be0008cb6805b00046544029800232aa013c001195d00960008aa8804700046584021800232b200fc001197100760008cbc80370004680401980022dea00bc00119cd004e0008cba80231f240008b9d00c200446068055019647ec67c84bf039e33947ee84a30e6a1cb43588739203234241478d0f0ac613ca008c001039a07540e882ed1a19003600080668017000465a400780f2001a001c90901950006000914d00150006006800300020754616400b800600046c580470015003600180011b36004c1ce800d000600040618011039a000c0008d8b0732048c7ae808a80270044001800100263d240934013802200347a48016801b000c01d400b800600a2002c94100ca052a001c00303aa000c002801123fa000c005800d00ae00141a1851f09fa14043758eeb05121502006c00300ae0044001800d003e002c009801907de00141a1851f00360a542a0401b800a0d0c28f84fb01aa0a7c0e9826e8033001428f808d07de0e741a18019035628cc15a858902960ebc0378827052e0e6444788890ce6223200cc0050686277c28f81330036006401085408033432400e8018804300141a1851f09f60354775829f2192074c3ff82868037001428f83430a52006c2a884ff03f9006e76880d51dd60a7c8648831103a20b4168881e8027000c83b81f70006001428f800b003e023407d8b451aed002e00180050686147c00683ef003e0b4c00580130a82006c86482371dd6135c2be8ec48037000c006801f05a6002c00283430a3e0fbc00985411be6074c1594013800a0d0c28f807b00262504032802302e6052c0c281810059006611c82290071002e001801f05a600341f78005002247ec00c801b0bda196c0e7800a80370044001800d07de007c1698019000a47ec1a183770a3e41dc2a98303060a14fc0e781d303ea00bc384802707de0e7403b82811195006600291fb06860ddc28f8541039e074c0179217043a002c07280b50cb60aec3c08553050e35a40b88305004e097a006c025003e003400180050686147c00883770042150414a801f0006001428f8025011a0d0c00680210a82074c1bb801920ee07dc00d4021800600148eb844706860ddc28f808d09f6140437585551dd6052c03781d3020e27e401081f71dc90096001801f05a600cc00680050a3e004401291fb1b0e002c01e90c920ee154c02981f500ed009e083806f053e0344013403d800a0d0c28f854103a6125c90b80b50cb60aec143819c804b147c02d81d30049007e008801f0005006e5a280fb1c75006600c801a8067073c001402d80de041c13f89f9106220ac40e882d1032079c339812c804b0acc6f987232191007e4a18004803713f4375400d8022000c7a480048007000c01280111eba00b40128003068a00447a5801b001a074477e87331d4a36441f7801f1f9100361f7839d082600346ce402d804a004400d8f491b1100361a2837900da334c07981d1007a003431b8119029609640a880d2804b006c06c40219cb237141228e3a803700b400d8003068a00447a5802500423d741bc844707321a2c019868b073235642268d508067129c3c883290ed500b60088003003600840e88f49068a3d2c8798f5b005a0c4c07f80331a9100b607f802c807b0d1449f80f3047208a416b8121007302dc0ad40339ac238e4714402d9ad2258c717402583a2000a010c1cd0005006e001801783a2073401e8124801728ec7cd40038196006c0018011004a11dc00b8021009a3d241bd8f5b06420cc40168efd0e5a1ccc39787391d4a00cc005803918f5002e1988359001500e61cc8c7f008a316a019c2e920ca13f40e1402d8662278c63a82f706b21cb43978739001701fc005401b800600440128477002e0084019803918f60d647a481cb191e3d6c6b28063005a3bf46208ca50e5a1ccc1ec80e90c1e006a01cc0030022009423b80170042) (ReplayFast.packedGroup 4 0xa00240278029001600340048001000e0064007839d08be00f4001809b08ea0a3c00e8a130aba004a001c00d0012001c00c8001007a004418a8023073a003c0058003006607541a1803b00a20224151801d0a42158c25f84d3143d00460038019001a00241bb834306f611d4001400f8016007a003c00b003e02ac0068009000e00cc23a804d009e02cc22f8001007a0e744a6400780161984004804d000e013c00080b30156173c46085690026075404482d30076040c76089368007002c004804f003e00a40098033093e182c23283ff001a037407680028017002c00c800f229a00ea007cccd0019002e0058023006e0024027802901323bf2005c009009e01340598029015600040068313007a0052004c00d000a002401d81d5001600bc00983d50892011400e8ccd00323bf47b187370dd2008c35f860b0372003c0188da50051003e00683451e9610ac00d400b801200ec0ea8005000200f4017801f00260a4c3998ea505fa0102004c005000200bc0258993002d0016000800a80070c3c01d4001800200347a480288003000c017800d08aa009c01d8005003200047de8de7004600b40658955001d0016013803b000600bc22a800d0012004c002802d209a47ec01140058012004c0068341000a0c64008851f0085))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25775 : (runProg 6 (evenMask 217) (s25775,get4 s25775 0) p25775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h34 h36 h38 h44 h71 h72 h74 h85 h86 h88 h98 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s25775 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4040 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5780 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2358,(R Z6885 u71 71),Z2358,Z2358⟩,⟨Z3158,Z7488,Z3158,Z3158⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4584 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1506,Z6072,Z1506,Z1506⟩,⟨Z2481,Z7010,Z2481,Z2481⟩,Z3284⟩,⟨⟨(R Z718 u74 74),(R (R Z4858 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6286,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2687,(R Z7144 u71 71),Z2687,Z2687⟩,Z3519⟩,⟨⟨(R u86 Z922 86),(R Z5138 u36 36),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u57 Z2074 57),(R Z6737 u71 71),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2934 121),(R (R Z7270 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1368 27),(R Z5812 u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2385,(R (R Z6908 u10 10) u74 74),Z2385,Z2385⟩,⟨Z3192,Z7560,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z557 91),Z4688,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1549,Z6100,Z1549,Z1549⟩,⟨Z2554,Z7033,Z2554,Z2554⟩,(R Z3312 u120 120)⟩,⟨⟨Z753,(R (R (R Z4894 u8 8) u72 72) u120 120),Z753,Z753⟩,⟨(R (R Z1868 u98 98) u108 108),Z6394,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2732 101),(R (R Z7174 u10 10) u74 74),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3603⟩,⟨⟨Z1005,Z5384,Z1005,Z1005⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6760 u10 10) u74 74),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2952 57),Z7296,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4292,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1393 91),Z5872,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2430 u103 103),Z6929,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3220,Z7803,Z3220,Z3220⟩⟩,⟨⟨Z631,(R (R (R Z4747 u8 8) u72 72) u120 120),Z631,Z631⟩,⟨(R u91 Z1596 91),(R Z6154 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2606,(R Z7054 u71 71),Z2606,Z2606⟩,Z3372⟩,⟨⟨Z789,Z5006,Z789,Z789⟩,⟨(R u101 Z1933 101),Z6657,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2800 u120 120),(R (R Z7198 u10 10) u74 74),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3649⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5604 u120 120),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u44 Z2230 44),Z6791,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7383,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3875⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4474 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1430 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,Z6954,Z2449,Z2449⟩,⟨Z3264,Z7846,Z3264,Z3264⟩⟩,⟨⟨Z674,(R (R Z4796 u8 8) u72 72),Z674,Z674⟩,⟨(R u88 Z1647 88),(R (R Z6204 u10 10) u74 74),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2649,(R Z7086 u71 71),Z2649,Z2649⟩,Z3447⟩,⟨⟨(R Z827 u72 72),Z5035,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z2011,(R (R Z6714 u10 10) u74 74),Z2011,Z2011⟩,⟨Z2862,(R (R Z7243 u10 10) u74 74),Z2862,Z2862⟩,Z3737⟩,⟨⟨(R u21 Z1160 21),(R Z5721 u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2304 101),Z6858,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3103 u108 108),Z7438,(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5790,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2368,(R Z6892 u71 71),Z2368,Z2368⟩,⟨Z3169,Z7535,Z3169,Z3169⟩⟩,⟨⟨(R u65 Z443 65),(R Z4606 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1516,Z6082,Z1516,Z1516⟩,⟨(R Z2487 u108 108),Z7015,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3289⟩,⟨⟨(R Z723 u74 74),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1812 u103 103),Z6318,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2695 u120 120),(R Z7158 u71 71),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3539⟩,⟨⟨Z936,(R Z5155 u36 36),Z936,Z936⟩,⟨(R u121 Z2096 121),(R Z6743 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1379 91),Z5820,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,(R (R Z6913 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3198,Z7699,Z3198,Z3198⟩⟩,⟨⟨(R u44 Z574 44),Z4704,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1560 27),(R (R (R Z6104 u10 10) u71 71) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2563,(R (R (R Z7037 u10 10) u71 71) u74 74),Z2563,Z2563⟩,Z3317⟩,⟨⟨(R Z771 u71 71),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u37 Z1885 37),Z6571,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,(R (R Z7182 u10 10) u74 74),Z2753,Z2753⟩,Z3619⟩,⟨⟨(R Z1014 u24 24),(R Z5404 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u44 Z2175 44),Z6770,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2973 121),Z7309,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4308,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1397 27),(R Z5960 u71 71),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2436 44),Z6937,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3239,Z7808,Z3239,Z3239⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4759 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1618,(R Z6166 u71 71),Z1618,Z1618⟩,⟨Z2626,(R Z7064 u71 71),Z2626,Z2626⟩,Z3378⟩,⟨⟨(R Z802 u8 8),(R (R Z5017 u36 36) u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1940 101),Z6675,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2815,(R (R Z7204 u10 10) u74 74),Z2815,Z2815⟩,Z3665⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5636,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2239 44),Z6803,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7390,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z3881⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4512,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1456 21),Z6041,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u44 Z2453 44),Z6958,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3268⟩,⟨⟨Z681,(R (R Z4827 u8 8) u72 72),Z681,Z681⟩,⟨(R u88 Z1652 88),(R (R Z6218 u10 10) u74 74),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2656,(R Z7091 u71 71),Z2656,Z2656⟩,Z3470⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5062,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6720,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2870,(R (R Z7247 u10 10) u74 74),Z2870,Z2870⟩,Z3745⟩,⟨⟨(R u21 Z1164 21),(R Z5747 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2316 101),Z6870,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3117 57),Z7457,(R u57 Z3117 57),(R u57 Z3117 57)⟩,(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1330 u10 10),Z5796,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2376,(R Z6897 u71 71),Z2376,Z2376⟩,⟨Z3175,Z7542,Z3175,Z3175⟩⟩,⟨⟨(R u27 Z515 27),Z4616,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1530,Z6086,Z1530,Z1530⟩,⟨(R u121 Z2523 121),Z7025,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3294⟩,⟨⟨Z729,(R (R Z4869 u8 8) u72 72),Z729,Z729⟩,⟨(R Z1817 u103 103),Z6336,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2700,(R Z7163 u71 71),Z2700,Z2700⟩,Z3566⟩,⟨⟨(R u91 Z971 91),Z5261,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2112,(R (R Z6748 u10 10) u74 74),Z2112,Z2112⟩,⟨(R u121 Z2944 121),(R (R Z7284 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3813⟩⟩,⟨⟨⟨Z88,Z4182,Z88,Z88⟩,⟨(R u91 Z1383 91),(R Z5853 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2406,Z6917,Z2406,Z2406⟩,⟨Z3205,Z7721,Z3205,Z3205⟩⟩,⟨⟨Z608,(R Z4720 u120 120),Z608,Z608⟩,⟨(R u27 Z1571 27),(R Z6114 u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2582,(R (R (R Z7044 u10 10) u71 71) u74 74),Z2582,Z2582⟩,Z3326⟩,⟨⟨(R Z776 u71 71),Z4904,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 Z1892 101),Z6590,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2764,(R (R Z7186 u10 10) u74 74),Z2764,Z2764⟩,Z3635⟩,⟨⟨(R u88 Z1027 88),(R Z5412 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2219 u108 108),Z6777,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2977 121),Z7318,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4402,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1402 27),Z5969,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2440 44),Z6942,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3247,Z7814,Z3247,Z3247⟩⟩,⟨⟨Z651,(R (R Z4777 u8 8) u72 72),Z651,Z651⟩,⟨Z1629,(R (R Z6177 u10 10) u74 74),Z1629,Z1629⟩,⟨Z2639,(R Z7071 u71 71),Z2639,Z2639⟩,Z3385⟩,⟨⟨Z813,(R Z5025 u120 120),Z813,Z813⟩,⟨(R u37 Z1961 37),Z6686,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2850,(R (R Z7210 u10 10) u74 74),Z2850,Z2850⟩,Z3689⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),Z5661,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6833,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3074,Z7403,Z3074,Z3074⟩,Z3890⟩⟩,⟨⟨⟨Z247,(R Z4540 u120 120),Z247,Z247⟩,⟨(R Z1495 u85 85),Z6046,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2464,Z6990,Z2464,Z2464⟩,Z3273⟩,⟨⟨Z691,(R (R Z4838 u8 8) u72 72),Z691,Z691⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6224 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2665,(R Z7119 u71 71),Z2665,Z2665⟩,Z3489⟩,⟨⟨(R Z878 u85 85),(R Z5105 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z2048,Z6726,Z2048,Z2048⟩,⟨(R Z2884 u24 24),(R (R Z7261 u10 10) u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3752⟩,⟨⟨(R u88 Z1183 88),(R Z5756 u36 36),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2330,Z6875,Z2330,Z2330⟩,⟨(R u121 Z3137 121),Z7465,(R u121 Z3137 121),(R u121 Z3137 121)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1356 u74 74),(R Z5803 u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2380,(R (R Z6901 u10 10) u74 74),Z2380,Z2380⟩,⟨Z3181,Z7555,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z544 91),Z4672,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u86 Z1537 86),Z6093,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u34 Z2547 34),Z7029,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3302⟩,⟨⟨Z742,(R (R Z4887 u8 8) u72 72),Z742,Z742⟩,⟨Z1863,Z6366,Z1863,Z1863⟩,⟨(R u37 Z2712 37),(R Z7169 u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3575⟩,⟨⟨Z985,(R Z5375 u36 36),Z985,Z985⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z6755 u10 10) u74 74),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u57 Z2948 57),(R (R Z7289 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4214 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1388 91),(R Z5863 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z6924,Z2414,Z2414⟩,⟨Z3209,Z7785,Z3209,Z3209⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1586 91),(R Z6137 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2592 u98 98),(R (R (R Z7049 u10 10) u71 71) u74 74),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3351⟩,⟨⟨Z781,(R Z4927 u36 36),Z781,Z781⟩,⟨(R u101 Z1901 101),Z6614,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7193 u10 10) u74 74),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3642⟩,⟨⟨(R u88 Z1032 88),Z5591,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u44 Z2224 44),Z6787,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2981 121),Z7351,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3864⟩⟩,⟨⟨⟨Z177,Z4436,Z177,Z177⟩,⟨(R u91 Z1426 91),Z6006,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,Z6948,Z2444,Z2444⟩,⟨Z3259,Z7836,Z3259,Z3259⟩⟩,⟨⟨Z669,(R (R Z4790 u8 8) u72 72),Z669,Z669⟩,⟨(R u88 Z1641 88),(R (R Z6198 u10 10) u74 74),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2645,(R Z7079 u71 71),Z2645,Z2645⟩,Z3403⟩,⟨⟨Z822,Z5029,Z822,Z822⟩,⟨(R u37 Z1971 37),Z6696,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7214 u10 10) u74 74),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3696⟩,⟨⟨(R u86 Z1139 86),(R Z5703 u120 120),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u37 Z2285 37),Z6850,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3099 u108 108),Z7408,(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R Z4560 u36 36),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1500,Z6065,Z1500,Z1500⟩,⟨Z2471,Z7005,Z2471,Z2471⟩,Z3279⟩,⟨⟨Z706,(R (R Z4854 u8 8) u72 72),Z706,Z706⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6238,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2675,(R Z7139 u71 71),Z2675,Z2675⟩,Z3509⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z5125,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z6730,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2929 57),(R (R Z7266 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3757⟩,⟨⟨(R u88 Z1232 88),(R Z5774 u36 36),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2351 u38 38),Z6879,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),Z7480,(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4042 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5783 u36 36) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2359,(R Z6886 u71 71),Z2359,Z2359⟩,⟨Z3160,Z7518,Z3160,Z3160⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4588 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1507,Z6077,Z1507,Z1507⟩,⟨(R Z2483 u108 108),Z7011,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3285⟩,⟨⟨(R Z719 u74 74),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1799,Z6294,Z1799,Z1799⟩,⟨Z2688,(R Z7146 u71 71),Z2688,Z2688⟩,Z3521⟩,⟨⟨Z924,Z5141,Z924,Z924⟩,⟨(R u57 Z2076 57),(R Z6739 u71 71),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2935 121),(R (R Z7271 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1371 27),(R Z5813 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2386,(R (R Z6909 u10 10) u74 74),Z2386,Z2386⟩,⟨Z3195,Z7563,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z558 91),Z4692,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1554 27),(R (R (R Z6101 u10 10) u71 71) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2557 34),Z7034,(R u34 Z2557 34),(R u34 Z2557 34)⟩,(R Z3314 u120 120)⟩,⟨⟨Z754,(R (R Z4896 u8 8) u72 72),Z754,Z754⟩,⟨(R (R Z1870 u98 98) u108 108),Z6398,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3613⟩,⟨⟨(R Z1011 u24 24),Z5391,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6761 u10 10) u74 74),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2953 57),Z7299,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4296,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,Z5953,Z1394,Z1394⟩,⟨(R Z2432 u103 103),Z6931,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3233,Z7804,Z3233,Z3233⟩⟩,⟨⟨Z634,(R (R Z4751 u8 8) u72 72),Z634,Z634⟩,⟨(R u91 Z1597 91),(R Z6156 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2616,(R Z7057 u71 71),Z2616,Z2616⟩,Z3373⟩,⟨⟨Z796,(R Z5008 u120 120),Z796,Z796⟩,⟨(R u101 Z1934 101),Z6658,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2806,(R (R Z7199 u10 10) u74 74),Z2806,Z2806⟩,Z3651⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5610 u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u44 Z2233 44),Z6792,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7384,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3876⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4498 u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1447,(R (R Z6036 u10 10) u74 74),Z1447,Z1447⟩,⟨Z2450,Z6955,Z2450,Z2450⟩,⟨Z3265,Z7849,Z3265,Z3265⟩⟩,⟨⟨Z675,(R (R Z4797 u8 8) u72 72),Z675,Z675⟩,⟨Z1648,(R (R Z6210 u10 10) u74 74),Z1648,Z1648⟩,⟨Z2651,(R Z7087 u71 71),Z2651,Z2651⟩,Z3449⟩,⟨⟨(R Z828 u72 72),Z5039,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z2019,Z6715,Z2019,Z2019⟩,⟨Z2864,(R (R Z7244 u10 10) u74 74),Z2864,Z2864⟩,Z3739⟩,⟨⟨(R u21 Z1161 21),Z5723,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z2307 101),Z6859,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,Z7440,Z3105,Z3105⟩,(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5792 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2369,(R Z6893 u71 71),Z2369,Z2369⟩,⟨Z3172,Z7538,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z450 65),(R Z4608 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1519,Z6083,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z7022,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3290⟩,⟨⟨Z724,(R (R (R Z4865 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨(R Z1813 u103 103),Z6319,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2696 u120 120),(R Z7159 u71 71),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3540⟩,⟨⟨(R u27 Z941 27),Z5158,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2100 121),(R Z6745 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4174 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1380 91),(R Z5832 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2398,(R (R Z6914 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3200,Z7700,Z3200,Z3200⟩⟩,⟨⟨(R u44 Z583 44),Z4708,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1564 27),(R Z6109 u71 71),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2568,(R (R (R Z7038 u10 10) u71 71) u74 74),Z2568,Z2568⟩,Z3319⟩,⟨⟨(R Z772 u71 71),(R (R Z4901 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6578,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2754,(R (R Z7183 u10 10) u74 74),Z2754,Z2754⟩,Z3620⟩,⟨⟨(R Z1015 u24 24),Z5405,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2207,Z6771,Z2207,Z2207⟩,⟨(R u121 Z2974 121),Z7311,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3840⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4312,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u27 Z1398 27),(R (R Z5961 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2437,Z6938,Z2437,Z2437⟩,⟨Z3240,Z7810,Z3240,Z3240⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4760 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1622,(R Z6168 u71 71),Z1622,Z1622⟩,⟨Z2627,(R Z7065 u71 71),Z2627,Z2627⟩,Z3380⟩,⟨⟨(R Z803 u8 8),Z5021,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1941 101),Z6678,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2821,(R (R Z7206 u10 10) u74 74),Z2821,Z2821⟩,Z3666⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),(R Z5648 u120 120),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨(R u44 Z2242 44),Z6804,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7394,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z3883⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4516 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1470,Z6042,Z1470,Z1470⟩,⟨(R u44 Z2454 44),Z6983,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3269⟩,⟨⟨Z685,(R (R Z4829 u8 8) u72 72),Z685,Z685⟩,⟨Z1655,(R (R Z6219 u10 10) u74 74),Z1655,Z1655⟩,⟨Z2658,(R Z7092 u71 71),Z2658,Z2658⟩,Z3472⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5064,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6722,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2871,(R (R Z7257 u10 10) u74 74),Z2871,Z2871⟩,Z3746⟩,⟨⟨Z1167,(R Z5748 u120 120),Z1167,Z1167⟩,⟨(R u101 Z2317 101),Z6871,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3124 57),Z7458,(R u57 Z3124 57),(R u57 Z3124 57)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1331 u10 10),(R Z5798 u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2377,(R Z6898 u71 71),Z2377,Z2377⟩,⟨Z3176,Z7544,Z3176,Z3176⟩⟩,⟨⟨(R u27 Z518 27),(R Z4636 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u86 Z1531 86),Z6087,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 Z2529 121),Z7026,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3296⟩,⟨⟨Z732,(R (R Z4870 u8 8) u72 72),Z732,Z732⟩,⟨Z1850,Z6338,Z1850,Z1850⟩,⟨(R u37 Z2703 37),(R Z7165 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3568⟩,⟨⟨(R u91 Z977 91),Z5286,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2117,(R (R Z6749 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u121 Z2945 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4184,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1384 91),Z5854,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2408,Z6918,Z2408,Z2408⟩,⟨Z3206,Z7728,Z3206,Z3206⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4724,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1580 91),(R Z6133 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2588 u98 98),(R (R (R Z7045 u10 10) u71 71) u74 74),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3327⟩,⟨⟨Z777,Z4910,Z777,Z777⟩,⟨(R u101 Z1893 101),Z6594,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2774 u38 38),(R (R Z7187 u10 10) u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3637⟩,⟨⟨(R u88 Z1028 88),(R (R Z5547 u36 36) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z2220 u108 108),Z6779,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2978 121),Z7319,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4404,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u27 Z1403 27),Z5971,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2441 44),Z6943,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3251,Z7815,Z3251,Z3251⟩⟩,⟨⟨Z665,(R (R Z4778 u8 8) u72 72),Z665,Z665⟩,⟨(R Z1631 u24 24),(R (R Z6178 u10 10) u74 74),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2641,(R Z7073 u71 71),Z2641,Z2641⟩,Z3386⟩,⟨⟨Z815,Z5026,Z815,Z815⟩,⟨(R u37 Z1962 37),Z6690,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7211 u10 10) u74 74),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3690⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),(R Z5670 u36 36),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z2276,Z6834,Z2276,Z2276⟩,⟨Z3089,Z7405,Z3089,Z3089⟩,Z3891⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4544,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1496,Z6047,Z1496,Z1496⟩,⟨Z2465,Z7001,Z2465,Z2465⟩,Z3275⟩,⟨⟨Z699,(R (R (R Z4839 u8 8) u36 36) u72 72),Z699,Z699⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z6225 u10 10) u74 74),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2668 u36 36),(R Z7122 u71 71),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3491⟩,⟨⟨Z883,Z5115,Z883,Z883⟩,⟨(R (R Z2058 u103 103) u120 120),Z6727,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R Z2885 u24 24),(R (R Z7262 u10 10) u74 74),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3753⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R (R Z5757 u36 36) u120 120),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2332,Z6876,Z2332,Z2332⟩,⟨(R u121 Z3138 121),Z7466,(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4140,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1357 u74 74),Z5804,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2381,(R (R Z6902 u10 10) u74 74),Z2381,Z2381⟩,⟨Z3186,Z7556,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z546 91),Z4676,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u86 Z1540 86),Z6094,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2548,Z7030,Z2548,Z2548⟩,Z3303⟩,⟨⟨Z744,(R (R Z4889 u8 8) u72 72),Z744,Z744⟩,⟨(R (R Z1865 u98 98) u108 108),Z6370,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u37 Z2714 37),(R Z7170 u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3579⟩,⟨⟨Z989,(R Z5376 u36 36),Z989,Z989⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6756 u10 10) u74 74),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7290 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1389 91),(R Z5869 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,Z6926,Z2418,Z2418⟩,⟨Z3210,Z7786,Z3210,Z3210⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4742 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1590 91),(R Z6138 u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2593 u98 98),(R (R (R Z7050 u10 10) u71 71) u74 74),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3352⟩,⟨⟨Z783,Z4930,Z783,Z783⟩,⟨(R u101 Z1902 101),Z6618,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7194 u10 10) u74 74),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3644⟩,⟨⟨(R u88 Z1033 88),(R Z5594 u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u44 Z2226 44),Z6788,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2982 121),Z7366,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3866⟩⟩,⟨⟨⟨Z182,(R Z4456 u120 120),Z182,Z182⟩,⟨(R u91 Z1427 91),(R Z6030 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2446 44),Z6950,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3260,Z7840,Z3260,Z3260⟩⟩,⟨⟨Z670,(R (R Z4793 u8 8) u72 72),Z670,Z670⟩,⟨Z1642,(R (R Z6201 u10 10) u74 74),Z1642,Z1642⟩,⟨Z2646,(R Z7080 u71 71),Z2646,Z2646⟩,Z3441⟩,⟨⟨(R Z824 u72 72),(R Z5032 u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1972 37),Z6702,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2858 u103 103),(R (R Z7239 u10 10) u74 74),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3726⟩,⟨⟨(R u86 Z1140 86),Z5705,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u37 Z2290 37),Z6851,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3100,Z7409,Z3100,Z3100⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z4564 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1501,Z6066,Z1501,Z1501⟩,⟨Z2475,Z7006,Z2475,Z2475⟩,Z3280⟩,⟨⟨Z707,(R (R (R Z4855 u8 8) u72 72) u120 120),Z707,Z707⟩,⟨Z1765,Z6258,Z1765,Z1765⟩,⟨Z2676,(R Z7140 u71 71),Z2676,Z2676⟩,Z3510⟩,⟨⟨(R (R Z908 u2 2) u22 22),Z5127,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z6731 u10 10) u71 71) u74 74),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z2931 121),(R (R Z7267 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3763⟩,⟨⟨(R u88 (R u86 Z1238 86) 88),(R (R Z5775 u36 36) u120 120),(R u88 (R u86 Z1238 86) 88),(R u88 (R u86 Z1238 86) 88)⟩,⟨(R Z2353 u38 38),Z6881,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3149 121),Z7483,(R u121 Z3149 121),(R u121 Z3149 121)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4044 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5784 u36 36) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2361,(R Z6887 u71 71),Z2361,Z2361⟩,⟨Z3166,Z7533,Z3166,Z3166⟩⟩,⟨⟨(R Z326 u5 5),Z4592,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1510,Z6078,Z1510,Z1510⟩,⟨(R Z2484 u108 108),Z7012,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3287⟩,⟨⟨Z721,(R (R (R Z4861 u8 8) u36 36) u72 72),Z721,Z721⟩,⟨Z1801,Z6314,Z1801,Z1801⟩,⟨Z2689,(R Z7148 u71 71),Z2689,Z2689⟩,Z3524⟩,⟨⟨(R u86 Z927 86),Z5146,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u57 Z2083 57),(R Z6740 u71 71),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2938 121),(R (R Z7278 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4156,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1377 27),Z5814,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R (R Z6911 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3196,Z7565,Z3196,Z3196⟩⟩,⟨⟨Z560,(R Z4696 u120 120),Z560,Z560⟩,⟨(R u27 Z1558 27),(R (R (R Z6102 u10 10) u71 71) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2558 34),Z7035,(R u34 Z2558 34),(R u34 Z2558 34)⟩,(R Z3315 u120 120)⟩,⟨⟨Z757,(R (R (R Z4898 u8 8) u72 72) u120 120),Z757,Z757⟩,⟨(R u37 Z1879 37),Z6569,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),(R (R Z7179 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3614⟩,⟨⟨(R Z1012 u24 24),Z5395,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2170,(R (R Z6762 u10 10) u74 74),Z2170,Z2170⟩,⟨(R u57 Z2954 57),Z7301,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4300 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1395 27),Z5955,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2434 u103 103),Z6932,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3234,Z7806,Z3234,Z3234⟩⟩,⟨⟨Z637,(R (R Z4752 u8 8) u72 72),Z637,Z637⟩,⟨(R u91 Z1598 91),(R Z6158 u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2621,(R Z7059 u71 71),Z2621,Z2621⟩,Z3375⟩,⟨⟨(R Z799 u8 8),Z5010,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1935 101),Z6659,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2811,(R (R Z7200 u10 10) u74 74),Z2811,Z2811⟩,Z3661⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5613 u36 36) u120 120),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u44 Z2235 44),Z6795,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7387,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4500 u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1449 21),Z6038,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2451,Z6956,Z2451,Z2451⟩,⟨Z3266,Z7850,Z3266,Z3266⟩⟩,⟨⟨Z679,(R (R (R Z4816 u8 8) u36 36) u72 72),Z679,Z679⟩,⟨(R u88 Z1650 88),(R (R Z6214 u10 10) u74 74),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2652,(R Z7089 u71 71),Z2652,Z2652⟩,Z3460⟩,⟨⟨(R Z829 u72 72),Z5054,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6716,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2865,(R (R Z7245 u10 10) u74 74),Z2865,Z2865⟩,Z3742⟩,⟨⟨(R u21 Z1162 21),Z5724,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z2310 101),Z6861,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),Z7442,(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5793,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2371,(R Z6895 u71 71),Z2371,Z2371⟩,⟨Z3173,Z7540,Z3173,Z3173⟩⟩,⟨⟨(R Z455 u74 74),Z4610,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1524 u22 22),Z6084,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2499 57),Z7023,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3291⟩,⟨⟨Z726,(R (R (R Z4866 u8 8) u36 36) u72 72),Z726,Z726⟩,⟨(R Z1814 u103 103),Z6330,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2698 u120 120),(R Z7160 u71 71),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3563⟩,⟨⟨(R u27 Z945 27),Z5163,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2102 121),(R Z6746 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R (R Z7282 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4178,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1381 91),(R Z5839 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2403,(R (R Z6915 u10 10) u74 74),Z2403,Z2403⟩,⟨Z3201,Z7703,Z3201,Z3201⟩⟩,⟨⟨(R u44 Z585 44),(R Z4712 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1565 27),(R Z6110 u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2571,(R (R (R Z7039 u10 10) u71 71) u74 74),Z2571,Z2571⟩,Z3321⟩,⟨⟨(R Z774 u71 71),(R (R Z4902 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u101 Z1890 101),Z6579,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2755,(R (R Z7184 u10 10) u74 74),Z2755,Z2755⟩,Z3632⟩,⟨⟨(R u88 Z1021 88),(R Z5408 u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2214,Z6773,Z2214,Z2214⟩,⟨(R u121 Z2975 121),Z7315,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4388,Z141,Z141⟩,⟨(R u27 Z1399 27),(R (R Z5962 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2438,Z6940,Z2438,Z2438⟩,⟨Z3245,Z7811,Z3245,Z3245⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4765 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1627 u24 24),(R (R Z6170 u10 10) u74 74),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2630,(R Z7066 u71 71),Z2630,Z2630⟩,Z3382⟩,⟨⟨Z809,Z5022,Z809,Z809⟩,⟨(R u37 Z1959 37),Z6682,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2829,(R (R Z7207 u10 10) u74 74),Z2829,Z2829⟩,Z3668⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),Z5656,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6805,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3052,Z7400,Z3052,Z3052⟩,Z3884⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4532,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1489,Z6043,Z1489,Z1489⟩,⟨Z2455,Z6986,Z2455,Z2455⟩,Z3271⟩,⟨⟨Z686,(R (R Z4833 u8 8) u72 72),Z686,Z686⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6221 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2660,(R Z7093 u71 71),Z2660,Z2660⟩,Z3475⟩,⟨⟨(R u65 Z859 65),Z5066,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6723,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2873,(R (R Z7259 u10 10) u74 74),Z2873,Z2873⟩,Z3749⟩,⟨⟨(R Z1173 u24 24),Z5750,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2325,Z6872,Z2325,Z2325⟩,⟨(R u121 Z3132 121),Z7460,(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1354 u74 74),Z5799,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2378,(R Z6899 u71 71),Z2378,Z2378⟩,⟨Z3178,Z7552,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z531 27),(R Z4660 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u86 Z1534 86),Z6088,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2537,Z7027,Z2537,Z2537⟩,Z3297⟩,⟨⟨Z733,(R (R Z4884 u8 8) u72 72),Z733,Z733⟩,⟨Z1851,Z6340,Z1851,Z1851⟩,⟨(R u37 Z2708 37),(R Z7167 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3572⟩,⟨⟨(R u91 Z980 91),(R Z5299 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z6750 u10 10) u74 74),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2946,(R (R Z7287 u10 10) u74 74),Z2946,Z2946⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4204,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1385 91),(R Z5857 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2409,Z6921,Z2409,Z2409⟩,⟨Z3207,Z7783,Z3207,Z3207⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4732,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1584 91),(R Z6134 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2590 u98 98),(R (R (R Z7047 u10 10) u71 71) u74 74),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3339⟩,⟨⟨Z778,Z4914,Z778,Z778⟩,⟨(R u101 Z1898 101),Z6600,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7188 u10 10) u74 74),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3639⟩,⟨⟨Z1029,(R Z5549 u36 36),Z1029,Z1029⟩,⟨(R Z2221 u108 108),Z6782,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2979 121),Z7347,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z4408 u120 120),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u91 Z1423 91),Z5998,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2442 44),Z6944,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3257,Z7833,Z3257,Z3257⟩⟩,⟨⟨Z666,(R (R Z4781 u8 8) u72 72),Z666,Z666⟩,⟨Z1635,(R (R Z6190 u10 10) u74 74),Z1635,Z1635⟩,⟨Z2642,(R Z7074 u71 71),Z2642,Z2642⟩,Z3388⟩,⟨⟨Z816,Z5027,Z816,Z816⟩,⟨(R u37 Z1969 37),Z6694,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7212 u10 10) u74 74),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3691⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),Z5691,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R u37 Z2278 37),Z6837,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3093,Z7406,Z3093,Z3093⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z4548,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1498 u85 85),Z6048,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2469,Z7003,Z2469,Z2469⟩,Z3277⟩,⟨⟨Z700,(R (R Z4843 u8 8) u72 72),Z700,Z700⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R Z6226 u10 10) u74 74),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2670 u36 36),(R Z7124 u71 71),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3495⟩,⟨⟨Z887,Z5116,Z887,Z887⟩,⟨(R (R Z2059 u72 72) u103 103),Z6728,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u57 Z2915 57),(R (R Z7263 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3754⟩,⟨⟨(R u88 (R u86 Z1228 86) 88),(R Z5758 u36 36),(R u88 (R u86 Z1228 86) 88),(R u88 (R u86 Z1228 86) 88)⟩,⟨Z2348,Z6877,Z2348,Z2348⟩,⟨(R u121 Z3142 121),Z7475,(R u121 Z3142 121),(R u121 Z3142 121)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1358 u74 74),Z5805,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2382,(R (R Z6903 u10 10) u74 74),Z2382,Z2382⟩,⟨Z3187,Z7558,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z548 91),(R Z4680 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u86 Z1543 86),Z6095,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u34 Z2551 34),Z7031,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3306⟩,⟨⟨Z747,(R (R (R Z4890 u8 8) u72 72) u120 120),Z747,Z747⟩,⟨(R (R Z1866 u98 98) u108 108),Z6378,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7172 u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3589⟩,⟨⟨Z992,(R (R Z5378 u36 36) u120 120),Z992,Z992⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6758 u10 10) u74 74),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z7291 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4240 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1391 91),(R Z5870 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,Z6927,Z2427,Z2427⟩,⟨Z3211,Z7795,Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R Z4744 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1591 91),(R Z6139 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,(R (R (R Z7051 u10 10) u71 71) u74 74),Z2594,Z2594⟩,Z3353⟩,⟨⟨Z784,Z4931,Z784,Z784⟩,⟨(R u101 Z1903 101),Z6622,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u86 Z2788 86),(R (R Z7196 u10 10) u74 74),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3645⟩,⟨⟨(R u88 Z1034 88),Z5601,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 Z2227 44),Z6789,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7368,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3868⟩⟩,⟨⟨⟨Z183,Z4464,Z183,Z183⟩,⟨(R u91 Z1428 91),(R Z6031 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2447 44),Z6951,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3262,Z7841,Z3262,Z3262⟩⟩,⟨⟨Z671,(R (R Z4794 u8 8) u72 72),Z671,Z671⟩,⟨(R u88 Z1643 88),(R (R Z6202 u10 10) u74 74),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2647,(R Z7081 u71 71),Z2647,Z2647⟩,Z3443⟩,⟨⟨(R Z825 u72 72),Z5033,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1973 37),Z6704,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2860,(R (R Z7240 u10 10) u74 74),Z2860,Z2860⟩,Z3727⟩,⟨⟨(R u86 (R Z1146 u85 85) 86),(R Z5708 u36 36),(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u37 Z2291 37),Z6855,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),Z7410,(R Z3101 u108 108),(R Z3101 u108 108)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z4568 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1503,Z6067,Z1503,Z1503⟩,⟨Z2476,Z7007,Z2476,Z2476⟩,Z3281⟩,⟨⟨Z712,(R (R Z4856 u8 8) u72 72),Z712,Z712⟩,⟨(R (R Z1786 u33 33) u36 36),Z6270,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2681,(R Z7141 u71 71),Z2681,Z2681⟩,Z3512⟩,⟨⟨(R u86 Z910 86),(R Z5128 u36 36),(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u57 Z2067 57),(R Z6733 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R (R Z7268 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3775⟩,⟨⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R Z5776 u36 36),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R Z2354 u38 38),Z6883,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3150 121),Z7484,(R u121 Z3150 121),(R u121 Z3150 121)⟩,(R (R (R Z4036 u8 8) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z4048 u8 8) u72 72),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5789,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,(R Z6890 u71 71),Z2367,Z2367⟩,⟨Z3167,Z7534,Z3167,Z3167⟩⟩,⟨⟨(R Z429 u10 10),Z4600,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1513,Z6079,Z1513,Z1513⟩,⟨(R Z2486 u108 108),Z7014,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3288⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1811,Z6317,Z1811,Z1811⟩,⟨Z2693,(R Z7150 u71 71),Z2693,Z2693⟩,Z3525⟩,⟨⟨Z933,(R Z5148 u36 36),Z933,Z933⟩,⟨(R u121 Z2093 121),(R Z6742 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),(R (R Z7279 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4158,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1378 91),Z5816,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R (R Z6912 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3197,Z7566,Z3197,Z3197⟩⟩,⟨⟨Z565,Z4700,Z565,Z565⟩,⟨(R u27 Z1559 27),(R (R (R Z6103 u10 10) u71 71) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u34 Z2560 34),Z7036,(R u34 Z2560 34),(R u34 Z2560 34)⟩,(R Z3316 u120 120)⟩,⟨⟨Z760,(R (R (R Z4899 u8 8) u72 72) u120 120),Z760,Z760⟩,⟨(R u37 Z1880 37),Z6570,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2740 101),(R (R Z7180 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3616⟩,⟨⟨Z1013,Z5403,Z1013,Z1013⟩,⟨(R u44 Z2172 44),(R (R Z6763 u10 10) u74 74),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2956 57),Z7303,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4304,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1396 27),(R Z5958 u71 71),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,Z6935,Z2435,Z2435⟩,⟨Z3236,Z7807,Z3236,Z3236⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4756 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1606,(R Z6162 u71 71),Z1606,Z1606⟩,⟨Z2623,(R Z7062 u71 71),Z2623,Z2623⟩,Z3376⟩,⟨⟨(R Z801 u8 8),(R Z5012 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1939 101),Z6673,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2813,(R (R Z7201 u10 10) u74 74),Z2813,Z2813⟩,Z3663⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5615 u36 36),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u44 Z2236 44),Z6801,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7388,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z3880⟩⟩,⟨⟨⟨Z191,Z4502,Z191,Z191⟩,⟨(R u21 Z1455 21),Z6040,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u44 Z2452 44),Z6957,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3267⟩,⟨⟨Z680,(R (R Z4826 u8 8) u72 72),Z680,Z680⟩,⟨Z1651,(R (R Z6217 u10 10) u74 74),Z1651,Z1651⟩,⟨Z2654,(R Z7090 u71 71),Z2654,Z2654⟩,Z3463⟩,⟨⟨Z830,Z5055,Z830,Z830⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6717,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2867,(R (R Z7246 u10 10) u74 74),Z2867,Z2867⟩,Z3743⟩,⟨⟨(R u21 Z1163 21),Z5736,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z2311 101),Z6869,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z7453,(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,Z5794,Z1329,Z1329⟩,⟨Z2374,(R Z6896 u71 71),Z2374,Z2374⟩,⟨Z3174,Z7541,Z3174,Z3174⟩⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨(R Z1526 u22 22),Z6085,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2516 121),Z7024,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3293⟩,⟨⟨Z728,(R (R (R Z4867 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨Z1815,Z6334,Z1815,Z1815⟩,⟨(R Z2699 u120 120),(R Z7162 u71 71),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3564⟩,⟨⟨(R u27 Z954 27),Z5256,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),(R Z6747 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),(R (R Z7283 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4180,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u91 Z1382 91),Z5841,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2404,(R (R Z6916 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3204,Z7719,Z3204,Z3204⟩⟩,⟨⟨Z596,(R Z4716 u120 120),Z596,Z596⟩,⟨(R u27 Z1570 27),(R Z6111 u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2578,(R (R (R Z7042 u10 10) u71 71) u74 74),Z2578,Z2578⟩,Z3322⟩,⟨⟨(R Z775 u71 71),(R (R Z4903 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u101 Z1891 101),Z6582,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2758,(R (R Z7185 u10 10) u74 74),Z2758,Z2758⟩,Z3633⟩,⟨⟨(R u88 Z1022 88),Z5409,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2217 u108 108),Z6774,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2976 121),Z7317,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4392,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1401 27),(R (R Z5964 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2439,Z6941,Z2439,Z2439⟩,⟨Z3246,Z7812,Z3246,Z3246⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4772 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1628 u24 24),(R (R Z6174 u10 10) u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2632,(R Z7068 u71 71),Z2632,Z2632⟩,Z3384⟩,⟨⟨Z810,Z5023,Z810,Z810⟩,⟨(R u37 Z1960 37),Z6684,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2830,(R (R Z7209 u10 10) u74 74),Z2830,Z2830⟩,Z3670⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),(R Z5659 u120 120),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6830,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u44 Z3069 44),Z7402,(R u44 Z3069 44),(R u44 Z3069 44)⟩,Z3886⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4536,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1494 u85 85),Z6045,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2463,Z6988,Z2463,Z2463⟩,Z3272⟩,⟨⟨Z687,(R (R Z4836 u8 8) u72 72),Z687,Z687⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6222 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2662,(R Z7094 u71 71),Z2662,Z2662⟩,Z3488⟩,⟨⟨(R u65 Z866 65),Z5070,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6725,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2876,(R (R Z7260 u10 10) u74 74),Z2876,Z2876⟩,Z3750⟩,⟨⟨(R u88 Z1181 88),(R Z5755 u36 36),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2329,Z6873,Z2329,Z2329⟩,⟨(R u121 Z3136 121),Z7464,(R u121 Z3136 121),(R u121 Z3136 121)⟩,(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1355,Z5802,Z1355,Z1355⟩,⟨Z2379,(R Z6900 u71 71),Z2379,Z2379⟩,⟨Z3180,Z7554,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z541 91),Z4668,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u86 Z1535 86),Z6090,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2541,Z7028,Z2541,Z2541⟩,Z3300⟩,⟨⟨Z739,(R (R (R Z4885 u8 8) u72 72) u120 120),Z739,Z739⟩,⟨Z1854,Z6346,Z1854,Z1854⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7168 u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3574⟩,⟨⟨(R u91 Z982 91),(R Z5307 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u34 Z2122 34),(R (R Z6753 u10 10) u74 74),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2947 57),(R (R Z7288 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4206,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1387 91),(R Z5858 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,Z6923,Z2411,Z2411⟩,⟨Z3208,Z7784,Z3208,Z3208⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4734 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1585 91),(R Z6135 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2591 u98 98),(R (R (R Z7048 u10 10) u71 71) u74 74),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3341⟩,⟨⟨Z780,Z4918,Z780,Z780⟩,⟨(R u101 Z1899 101),Z6610,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7191 u10 10) u74 74),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3641⟩,⟨⟨Z1031,(R Z5588 u36 36),Z1031,Z1031⟩,⟨Z2222,Z6784,Z2222,Z2222⟩,⟨(R u121 Z2980 121),Z7349,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3862⟩⟩,⟨⟨⟨Z176,Z4428,Z176,Z176⟩,⟨(R u91 Z1424 91),Z6000,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,Z6945,Z2443,Z2443⟩,⟨Z3258,Z7835,Z3258,Z3258⟩⟩,⟨⟨Z668,(R (R (R Z4789 u8 8) u36 36) u72 72),Z668,Z668⟩,⟨(R u88 Z1640 88),(R (R Z6197 u10 10) u74 74),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2644,(R Z7078 u71 71),Z2644,Z2644⟩,Z3390⟩,⟨⟨Z819,Z5028,Z819,Z819⟩,⟨(R u37 Z1970 37),Z6695,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7213 u10 10) u74 74),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3694⟩,⟨⟨(R u86 Z1138 86),(R Z5698 u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u37 Z2284 37),Z6848,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3096,Z7407,Z3096,Z3096⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4556 u36 36),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1499 u85 85),Z6058,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2470,Z7004,Z2470,Z2470⟩,Z3278⟩,⟨⟨Z701,(R (R Z4847 u8 8) u72 72),Z701,Z701⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R Z6230 u10 10) u74 74),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2673 u36 36),(R Z7126 u71 71),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3508⟩,⟨⟨Z898,(R Z5117 u36 36),Z898,Z898⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6729,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2923 57),(R (R Z7264 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3756⟩,⟨⟨(R u88 (R u86 Z1229 86) 88),(R Z5760 u36 36),(R u88 (R u86 Z1229 86) 88),(R u88 (R u86 Z1229 86) 88)⟩,⟨(R Z2350 u38 38),Z6878,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),Z7479,(R u121 Z3143 121),(R u121 Z3143 121)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4146,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1364 27),(R Z5807 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2383,(R (R Z6906 u10 10) u74 74),Z2383,Z2383⟩,⟨Z3188,Z7559,Z3188,Z3188⟩⟩,⟨⟨(R u91 Z554 91),Z4684,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u86 Z1546 86),Z6098,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u34 Z2553 34),Z7032,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3309⟩,⟨⟨Z751,(R (R Z4891 u8 8) u72 72),Z751,Z751⟩,⟨(R Z1867 u98 98),Z6390,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u101 Z2729 101),(R (R Z7173 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3593⟩,⟨⟨Z1003,(R Z5379 u36 36),Z1003,Z1003⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6759 u10 10) u74 74),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7292 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4272,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1392 91),(R Z5871 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2429 u103 103),Z6928,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3219,Z7796,Z3219,Z3219⟩⟩,⟨⟨Z621,(R (R Z4745 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1592 91),(R Z6146 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2600,(R (R (R Z7052 u10 10) u71 71) u74 74),Z2600,Z2600⟩,Z3359⟩,⟨⟨Z787,Z5005,Z787,Z787⟩,⟨(R (R u101 Z1904 101) u103 103),Z6654,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u86 Z2797 86),(R (R Z7197 u10 10) u74 74),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3647⟩,⟨⟨Z1039,Z5602,Z1039,Z1039⟩,⟨(R u44 Z2229 44),Z6790,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7373,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3873⟩⟩,⟨⟨⟨Z187,Z4468,Z187,Z187⟩,⟨(R u91 Z1429 91),(R Z6032 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2448 44),Z6953,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3263,Z7844,Z3263,Z3263⟩⟩,⟨⟨Z673,(R (R (R Z4795 u8 8) u72 72) u120 120),Z673,Z673⟩,⟨(R u88 Z1646 88),(R (R Z6203 u10 10) u74 74),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2648,(R Z7084 u71 71),Z2648,Z2648⟩,Z3446⟩,⟨⟨Z826,Z5034,Z826,Z826⟩,⟨(R u37 Z1974 37),(R Z6713 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2861,(R (R Z7242 u10 10) u74 74),Z2861,Z2861⟩,Z3729⟩,⟨⟨Z1148,(R Z5716 u36 36),Z1148,Z1148⟩,⟨Z2299,Z6857,Z2299,Z2299⟩,⟨(R Z3102 u108 108),Z7435,(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4576 u36 36) u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1504,Z6070,Z1504,Z1504⟩,⟨Z2477,Z7008,Z2477,Z2477⟩,Z3282⟩,⟨⟨Z713,(R (R Z4857 u8 8) u72 72),Z713,Z713⟩,⟨(R (R Z1787 u33 33) u36 36),Z6282,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2683,(R Z7143 u71 71),Z2683,Z2683⟩,Z3517⟩,⟨⟨(R u86 Z921 86),Z5136,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u57 Z2070 57),(R Z6734 u71 71),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2933 121),(R (R Z7269 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3776⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5779 u36 36) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2355 u38 38),(R (R (R Z6884 u10 10) u71 71) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3155,Z7485,Z3155,Z3155⟩,(R (R Z4038 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25775 ok25775)
