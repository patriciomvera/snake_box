import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s28841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473779) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 8855473066865280729112) (lf 125905692565667) (lf 125905692565667)) (node (lf 581699) (lf 90169349013516) (lf 581699) (lf 581699)) (node (lf 70926084186161) (lf 140751448047696) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 900812293645844612) (lf 94568200896536) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812916909) (lf 9150539916047970631720) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 114358739402766) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 101165808427158) (lf 123156980039726) (lf 101165808427158) (lf 101165808427158)) (node (lf 134152768102564) (lf 1008923977697722454) (lf 134152768102564) (lf 134152768102564)) (node (lf 70925010313297) (lf 140747824168986) (lf 70925010313297) (lf 70925010313297)) (lf 70926620958785)) (node (node (lf 34636831121435) (lf 6862891440528599253016) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557138605) (lf 6936696422425988169736) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040960235) (lf 120958090969136) (lf 16040960235) (lf 16040960235)) (lf 3457327))) (node (node (node (lf 1138823) (lf 10604339230) (lf 1138823) (lf 1138823)) (node (lf 3154452519) (lf 7084324429206577840156) (lf 3154452519) (lf 3154452519)) (node (lf 127007083520135) (lf 130851279847436) (lf 127007083520135) (lf 127007083520135)) (lf 1153054011731837136)) (node (node (lf 85771370446980) (lf 95667980976156) (lf 85771370446980) (lf 85771370446980)) (node (lf 97318524477583) (lf 9297969755648862617644) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120967255) (lf 8781541969884674048014) (lf 8120967255) (lf 8120967255)) (lf 141304224768237)) (node (node (lf 120409073885339) (lf 136351925076026) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639513) (lf 9150611997831264501844) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214430625952) (lf 140748226822176) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141303419248833)) (node (node (lf 1318945) (lf 9150296712871999160344) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 96766150443016) (lf 4362592315) (lf 4362592315)) (node (lf 132507057873125) (lf 140750776959046) (lf 132507057873125) (lf 132507057873125)) (lf 3522875))) (node (node (node (lf 1122437) (lf 711652313336627224) (lf 1122437) (lf 1122437)) (node (lf 31338833158153) (lf 1117002669220626460) (lf 31338833158153) (lf 31338833158153)) (node (lf 876635) (lf 8781641047976964751372) (lf 876635) (lf 876635)) (lf 8389566549)) (node (node (lf 10403111059) (lf 95668786282536) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 9297996781644673400884) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569883) (lf 7305649328194964455450) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131228)) (node (node (lf 6241361947) (lf 17047289982) (lf 6241361947) (lf 6241361947)) (node (lf 138001394393243) (lf 9150666050922397696102) (lf 138001394393243) (lf 138001394393243)) (node (lf 134706081079461) (lf 8781713116566119088160) (lf 134706081079461) (lf 134706081079461)) (lf 3178765)) (node (node (lf 123705863954585) (lf 9297933715856727310360) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325167) (lf 8117459179931387346952) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574823) (lf 103365904662576) (lf 69826572574823) (lf 69826572574823)) (lf 3260747))) (node (node (node (lf 10134610055) (lf 1116998270033264704) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802157192) (lf 9150539910550412492830) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1513271053890756686) (lf 6936696425724523053070) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 141303956283577)) (node (node (lf 14429659287) (lf 102266124582956) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607913) (lf 963880284305670208) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103053766869) (lf 7305757414586021543962) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841393)) (node (node (lf 121506840682651) (lf 139653010145376) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860061) (lf 78074452492296) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121016421) (lf 7674737337554715590692) (lf 8121016421) (lf 8121016421)) (lf 3162395)) (node (node (lf 124255955353763) (lf 8265096191712208519192) (lf 124255955353763) (lf 124255955353763)) (node (lf 106115557171377) (lf 78074720927756) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144046262788374702) (lf 8781641074365243818044) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3342685)))) (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 9298275989428408090648) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295834757) (lf 8117306059743079727116) (lf 14295834757) (lf 14295834757)) (node (lf 7583965233) (lf 130856648556636) (lf 7583965233) (lf 7583965233))) (node (node (lf 106507) (lf 105563317338136) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 9150593959243499175976) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 130851414065166) (lf 16443482325) (lf 16443482325)) (lf 68727732019293)) (node (node (lf 1269787) (lf 136351119769646) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 1080989268317175908) (lf 1564857) (lf 1564857)) (node (lf 6510223393) (lf 7305649331493499338784) (lf 6510223393) (lf 6510223393)) (lf 141304359002361)) (node (node (lf 88521357615255) (lf 8412417942723020161048) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472877) (lf 8707583853505326350344) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846282987) (lf 108864268189756) (lf 16846282987) (lf 16846282987)) (lf 3244337))) (node (node (node (lf 1335435) (lf 12080734260) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 900818891990007836) (lf 15503532199) (lf 15503532199)) (node (lf 126457260597382) (lf 7305757406889440149516) (lf 126457260597382) (lf 126457260597382)) (lf 1153054011597390000)) (node (node (lf 1171471) (lf 13423050780) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 9298023798844391161900) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510256153) (lf 8707854072781503954958) (lf 6510256153) (lf 6510256153)) (lf 139105067180221)) (node (node (lf 6862900449933387776138) (lf 123158187999296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 9150611998930776129622) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 7305757417884556427296) (lf 15369789603) (lf 15369789603)) (lf 9482770504547611443392)) (node (node (lf 53328528793625) (lf 8264898033328603856920) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 120955406614536) (lf 4228341807) (lf 4228341807)) (node (lf 130307900350637) (lf 130855843250256) (lf 130307900350637) (lf 130307900350637)) (lf 3375425))) (node (node (node (lf 1105927) (lf 810733699330375708) (lf 1105927) (lf 1105927)) (node (lf 3825541129) (lf 8486529180390187106332) (lf 3825541129) (lf 3825541129)) (node (lf 1925259) (lf 140746884644876) (lf 1925259) (lf 1925259)) (lf 16712114389)) (node (node (lf 5704687645) (lf 13423149096) (lf 5704687645) (lf 5704687645)) (node (lf 11216124826914795126824) (lf 9298122882434240004148) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725987057749) (lf 8781388854094412939290) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 2214830093) (lf 131955623329876) (lf 2214830093) (lf 2214830093)) (node (lf 137451571470490) (lf 5682227753418909384712) (lf 137451571470490) (lf 137451571470490)) (node (lf 1892455) (lf 114360215797796) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 123708011454621) (lf 8412526029114077249560) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221944865) (lf 8707800026287440527368) (lf 35738221944865) (lf 35738221944865)) (node (lf 110621361578709332567834702) (lf 8707755012281399296048) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3244369))) (node (node (node (lf 13356032135) (lf 136352864755832) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 9297969753449839362088) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430984) (lf 8707583856803861233678) (lf 131956429430984) (lf 131956429430984)) (lf 16712106168)) (node (node (lf 14429708439) (lf 117659287601196) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880044) (lf 1117002671636545600) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709890928797) (lf 8117459189826991996954) (lf 123709890928797) (lf 123709890928797)) (lf 70927023808609)) (node (node (lf 103914654638221) (lf 131956831289446) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 8117206978352254140424) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121016361) (lf 8781541981979301953572) (lf 8121016361) (lf 8121016361)) (lf 3178785)) (node (node (lf 55528357404707) (lf 9298113859841822457880) (lf 55528357404707) (lf 55528357404707)) (node (lf 141300197728433) (lf 6936669403027247153164) (lf 141300197728433) (lf 141300197728433)) (node (lf 7584211053) (lf 120959567364166) (lf 7584211053) (lf 7584211053)) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 6346436651858344083484) (lf 125906229502117) (lf 125906229502117)) (node (lf 14228717700) (lf 9445471633052583362572) (lf 14228717700) (lf 14228717700)) (node (lf 132507192107185) (lf 130857722298476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171595) (lf 123155503644696) (lf 1171595) (lf 1171595)) (node (lf 1062946280693858444) (lf 9150611973642008690728) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839052823) (lf 96766553096206) (lf 5839052823) (lf 5839052823)) (lf 70926889361469)) (node (node (lf 85231410240267290920763402) (lf 105565196386356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564823) (lf 1144040762612105318) (lf 1564823) (lf 1564823)) (node (lf 123709890896033) (lf 96767761055776) (lf 123709890896033) (lf 123709890896033)) (lf 141304358772929)) (node (node (lf 105014166282383) (lf 9297861658262689251352) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 6936714436824497684488) (lf 139100905971869) (lf 139100905971869)) (node (lf 68727060930661) (lf 129754989428796) (lf 68727060930661) (lf 68727060930661)) (lf 3424565))) (node (node (node (lf 872488965) (lf 14228217940) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 9150395794262824747036) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 8117459182130410602508) (lf 13490512009) (lf 13490512009)) (lf 2007267)) (node (node (lf 81605370723245044522893318) (lf 125354795368476) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1071961176731410598) (lf 8265096202707324796972) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248956256280) (lf 130851414065166) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224719037)) (node (node (lf 8043618172539877081226) (lf 139650862661696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 9372026976508780085344) (lf 16711688377) (lf 16711688377)) (node (lf 1053968771944571042) (lf 108862389141536) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3318163)) (node (node (lf 10625612834976808796184) (lf 9150341748868272947224) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575611) (lf 140746616209416) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091565) (lf 130856648556636) (lf 139104396091565) (lf 139104396091565)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 1116978478823964700) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222821) (lf 9298239962830412316700) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465167) (lf 6493947546356924235790) (lf 5436465167) (lf 5436465167)) (lf 16980549813)) (node (node (lf 10182981059645284696068) (lf 125355600674856) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 106114751783085) (lf 9150666023434607001652) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492374438441861204) (lf 108861986488346) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358985967)) (node (node (lf 51129505521677) (lf 126458199326806) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026797) (lf 6936606350433440595976) (lf 35738222026797) (lf 35738222026797)) (node (lf 131407143526599) (lf 130852890460196) (lf 131407143526599) (lf 131407143526599)) (lf 3244303)) (node (node (lf 8265006124671624773784) (lf 963880281621315608) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241712) (lf 129751499767816) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203907735787) (lf 8781587024572645507120) (lf 140203907735787) (lf 140203907735787)) (lf 3211609))) (node (node (node (lf 9740061028098481635332) (lf 1117024658312331376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 9150449844055423057960) (lf 33538124849165) (lf 33538124849165)) (node (lf 131956429430984) (lf 7674584203072756809742) (lf 131956429430984) (lf 131956429430984)) (lf 8523833435)) (node (node (lf 2214797321) (lf 131952938975276) (lf 2214797321) (lf 2214797321)) (node (lf 3825639461) (lf 9298167925027583557696) (lf 3825639461) (lf 3825639461)) (node (lf 1008927827197329564) (lf 114359544709146) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023611969)) (node (node (lf 846764701413228684) (lf 139654083887216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 95509714830349899516968988) (lf 6936669400828223897608) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121098281) (lf 8781641061171104284708) (lf 8121098281) (lf 8121098281)) (lf 3457315)) (node (node (lf 88255274414894044227608610) (lf 9298122867041077215256) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695649) (lf 9445426597056309575692) (lf 141300197695649) (lf 141300197695649)) (node (lf 8657969263) (lf 130855172161606) (lf 8657969263) (lf 8657969263)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3211649) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 8412471988117571960860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 114358605185036) (lf 1630279) (lf 1630279)) (lf 141303419347153)) (node (node (lf 1206988890263601156) (lf 136349643374616) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941189316623) (lf 9298275998224501112872) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430027926) (lf 8781496933888400261134) (lf 14430027926) (lf 14430027926)) (lf 114852675792889672658419772)) (node (node (lf 102815008792731) (lf 105565599039546) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543145) (lf 8265105231896812109908) (lf 4362543145) (lf 4362543145)) (node (lf 123709823778976) (lf 120957017227296) (lf 123709823778976) (lf 123709823778976)) (lf 141304224555201)) (node (node (lf 855771900802187414) (lf 7084261376612771282968) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808194401697948) (lf 90169080578056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429734148749317144620) (lf 120959567364166) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 16107266160) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 8855301932278463594524) (lf 22542605918217) (lf 22542605918217)) (node (lf 745551) (lf 9445624755439914237964) (lf 745551) (lf 745551)) (lf 1859795)) (node (node (lf 95668115988618) (lf 139648446742556) (lf 95668115988618) (lf 95668115988618)) (node (lf 1450033) (lf 8855473078959908634670) (lf 1450033) (lf 1450033)) (node (lf 12765696388745191374874) (lf 87971265249306) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139104664527069)) (node (node (lf 33537319477275) (lf 15436677222) (lf 33537319477275) (lf 33537319477275)) (node (lf 9150449853405299277976) (lf 8855473108646722584676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15906676963) (lf 8707854082677108604960) (lf 15906676963) (lf 15906676963)) (lf 3227913)) (node (node (lf 88521357631641) (lf 8264916047727113371672) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 96766150443016) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399415980) (lf 2097280) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 109963243511860) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802173604) (lf 9372080982320913285148) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1712209) (lf 8707556835206096961550) (lf 1712209) (lf 1712209)) (lf 9298276040562678857908)) (node (node (lf 5838725143) (lf 138549740404776) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607919) (lf 1135017069743407162) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441811996) (lf 6936768489915630878746) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 140754603065534)) (node (node (lf 6241624093) (lf 126458870415456) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 8707493781512778776584) (lf 33539064504349) (lf 33539064504349)) (node (lf 130857387704486) (lf 96768029491236) (lf 130857387704486) (lf 130857387704486)) (lf 3227925)) (node (node (lf 1306097770557636643) (lf 1080973871933161496) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 106115691421857) (lf 6051171644292049518604) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203907735727) (lf 129754184122416) (lf 140203907735727) (lf 140203907735727)) (lf 3195229))) (node (node (node (lf 110511187370117) (lf 1144052853146370172) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511141) (lf 1080973873006903336) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 8781388847497343172622) (lf 14698602707) (lf 14698602707)) (lf 16980598971)) (node (node (lf 2214797321) (lf 98967723868206) (lf 2214797321) (lf 2214797321)) (node (lf 103916265447589) (lf 9298239982621621616704) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843297) (lf 8781641055673546145818) (lf 1843297) (lf 1843297)) (lf 70926889525313)) (node (node (lf 990895282853224588) (lf 5829873772398985314328) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139100906021045) (lf 8781343808202534502408) (lf 139100906021045) (lf 139100906021045)) (node (lf 1621361844068057128) (lf 9445804912619148918820) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3309861)) (node (node (lf 88255274414894044227608580) (lf 8486529178191163850776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595545760) (lf 7674566187574735667212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8657969261) (lf 120960238452816) (lf 8657969261) (lf 8657969261)) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3539315) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 9150620972045170425880) (lf 125906229436579) (lf 125906229436579)) (node (lf 680003) (lf 6936714439023520940044) (lf 680003) (lf 680003)) (node (lf 62129722499121) (lf 9445795929609149972560) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7379454317793297612932) (lf 95667712540696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577741) (lf 8265105207707556298792) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 120955809267726) (lf 696403) (lf 696403)) (lf 16846119099)) (node (node (lf 101165338640520) (lf 125356003328046) (lf 101165338640520) (lf 101165338640520)) (node (lf 134153036538020) (lf 1117010368754810966) (lf 134153036538020) (lf 134153036538020)) (node (lf 53332555735073) (lf 8781713113267584204826) (lf 53332555735073) (lf 53332555735073)) (lf 70926084087873)) (node (node (lf 18144022421519) (lf 7084252369413516525592) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138589) (lf 7305631303900850290696) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906726115) (lf 1441840) (lf 15906726115) (lf 15906726115)) (lf 3506479))) (node (node (node (lf 1204359) (lf 11275427880) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 900814493943431196) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 140746884644876) (lf 127008023044231) (lf 127008023044231)) (lf 1153054011731837104)) (node (node (lf 94567463469188) (lf 98966515908636) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403519221927) (lf 7084387488397454164012) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272537) (lf 8707800029585975410702) (lf 6510272537) (lf 6510272537)) (lf 141304224768221)) (node (node (lf 102815008776339) (lf 138550948364346) (lf 102815008776339) (lf 102815008776339)) (node (lf 94300641436780481642561560) (lf 9150666041026793046100) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 7181475939) (lf 7305703374689027883040) (lf 7181475939) (lf 7181475939)) (lf 9482770506747171700928)) (node (node (lf 18144022470681) (lf 9297870665461944008728) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 103363220307976) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091627) (lf 120960238452816) (lf 139104396091627) (lf 139104396091627)) (lf 3195197))) (node (node (node (lf 11074117765) (lf 864774700667502616) (lf 11074117765) (lf 11074117765)) (node (lf 3825541157) (lf 8855446047466539712540) (lf 3825541157) (lf 3825541157)) (node (lf 12175328519692063621130) (lf 9445723834631716569100) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8389566517)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 8265006135112823734324) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846119067) (lf 7674584209669826576410) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131196)) (node (node (lf 33537051025421) (lf 117661971955796) (lf 33537051025421) (lf 33537051025421)) (node (lf 104466222637210) (lf 9298276037806919712880) (lf 104466222637210) (lf 104466222637210)) (node (lf 15906676901) (lf 96768029491236) (lf 15906676901) (lf 15906676901)) (lf 3195149)) (node (node (lf 123708011454623) (lf 9371720692151699734552) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325151) (lf 108860778528776) (lf 17114325151) (lf 17114325151)) (node (lf 62129856897071) (lf 7674737344151785357360) (lf 62129856897071) (lf 62129856897071)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 1135012668542779456) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 8412724190796216795166) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756686) (lf 7305631307199385174030) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17181909236)) (node (node (lf 10671546515) (lf 105564659515436) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544936) (lf 1008916280579457088) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510733455517) (lf 8117414153830718210074) (lf 121510733455517) (lf 121510733455517)) (lf 70927023841377)) (node (node (lf 103914386186381) (lf 126459138850916) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 6493893499862860808200) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040425) (lf 8117459195324550135844) (lf 6913040425) (lf 6913040425)) (lf 3195163)) (node (node (lf 1351717) (lf 8412670144302153367576) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 8707502790911056789516) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144046262788341934) (lf 8117504250012521594950) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 9372062965723380514840) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369576581) (lf 90169349013516) (lf 15369576581) (lf 15369576581)) (node (lf 70926083956785) (lf 140752253354076) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 122891) (lf 13423018008) (lf 122891) (lf 122891)) (node (lf 130304812884109) (lf 9298167911833444024360) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283858) (lf 7305703364793423233038) (lf 134155184283858) (lf 134155184283858)) (lf 68727732019261)) (node (node (lf 17044376608787) (lf 138550143057966) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515687) (lf 1117018065336205412) (lf 1515687) (lf 1515687)) (node (lf 8657838113) (lf 7674584212968361459744) (lf 8657838113) (lf 8657838113)) (lf 141304359002337)) (node (node (lf 88521357615247) (lf 8486204919017992585240) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472861) (lf 9445453616455050592264) (lf 139101174472861) (lf 139101174472861)) (node (lf 1126030764565946594) (lf 114361826410556) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3309873))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 8412526031313100505116) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575462789254) (lf 8117414146134136815628) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1007733)) (node (node (lf 9961593097067773902854) (lf 116558702215196) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 1080973873275338796) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120868889) (lf 8781641049076476379150) (lf 8120868889) (lf 8120868889)) (lf 139105067049149)) (node (node (lf 8043492070650799079562) (lf 131954281152576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 9150621011627589025888) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 8117414157129253093408) (lf 15772475619) (lf 15772475619)) (lf 9482761497348356702400)) (node (node (lf 53330676293663) (lf 8412471985918548705304) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 1114120) (lf 4228341791) (lf 4228341791)) (node (lf 139104127639725) (lf 140751448047696) (lf 139104127639725) (lf 139104127639725)) (lf 3408193))) (node (node (node (lf 1006706695) (lf 109961632899100) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 9150611967044938924060) (lf 97318121824421) (lf 97318121824421)) (node (lf 15705260170) (lf 8781713105571002810380) (lf 15705260170) (lf 15705260170)) (lf 16712114357)) (node (node (lf 10182836931263069306884) (lf 116559507521576) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11216124835161333678124) (lf 9150593965840568942644) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332555767837) (lf 9445471640749164757018) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 4093911069) (lf 136353669906516) (lf 4093911069) (lf 4093911069)) (node (lf 137451705688218) (lf 5903588682303826657288) (lf 137451705688218) (lf 137451705688218)) (node (lf 6913024071) (lf 120957285662756) (lf 6913024071) (lf 6913024071)) (lf 3326221)) (node (node (lf 123708011454617) (lf 8486313005409049673752) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862567473) (lf 8781587002582412951560) (lf 70922862567473) (lf 70922862567473)) (node (lf 110620845065368920025317422) (lf 8781541988576371720240) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260753))) (node (node (node (lf 1122313) (lf 1080987065200279648) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 7822257249148155150376) (lf 33538393350157) (lf 33538393350157)) (node (lf 15034097864) (lf 90169483231246) (lf 15034097864) (lf 15034097864)) (lf 17181909176)) (node (node (lf 14429642887) (lf 123156845821996) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564880040) (lf 1135017070146060352) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103322218653) (lf 108861986488346) (lf 139103322218653) (lf 139103322218653)) (lf 70927023808577)) (node (node (lf 121506840682637) (lf 136354877866086) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 78074452492296) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098341) (lf 114360215797796) (lf 8121098341) (lf 8121098341)) (lf 3211553)) (node (node (lf 55528357437477) (lf 9371900836136794882072) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728417) (lf 7305604284502109274124) (lf 141300197728417) (lf 141300197728417)) (node (lf 70926084202605) (lf 8707854103567829532742) (lf 70926084202605) (lf 70926084202605)) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 6420223628153316507676) (lf 125906229436549) (lf 125906229436549)) (node (lf 15302459524) (lf 96766418878476) (lf 15302459524) (lf 15302459524)) (node (lf 141303419363537) (lf 140753327095916) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269899) (lf 125354526933016) (lf 1269899) (lf 1269899)) (node (lf 1062952877965025420) (lf 8855473075661373751336) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430126278) (lf 8707655914397899292686) (lf 14430126278) (lf 14430126278)) (lf 68727329366109)) (node (node (lf 85232590831888008332066826) (lf 123157382692916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 1117024662405972080) (lf 1368215) (lf 1368215)) (node (lf 141302345474209) (lf 103364830920736) (lf 141302345474209) (lf 141302345474209)) (lf 141304224751857)) (node (node (lf 87421577519247) (lf 9371648634557661675544) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 7305649318299359805448) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129722662957) (lf 130854501072956) (lf 62129722662957) (lf 62129722662957)) (lf 3359031))) (node (node (node (lf 73733) (lf 14362435670) (lf 73733) (lf 73733)) (node (lf 15503515783) (lf 9297969746852769595420) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 108861046964236) (lf 114912455614601) (lf 114912455614601)) (lf 2007251)) (node (node (lf 96217938911367) (lf 131951865233436) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071953480082833550) (lf 9150539918246993887276) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794139) (lf 140747018862606) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 1286173) (lf 14362935382) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 9298276029010826690656) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 8707755003485306273824) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 10625756950164884652056) (lf 6641602569237720039448) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575599) (lf 7305703361494888349704) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 140752253354076) (lf 139104127590573) (lf 139104127590573)) (lf 3211591))) (node (node (node (lf 1543626759) (lf 864777999202385950) (lf 1543626759) (lf 1543626759)) (node (lf 97318121808009) (lf 9372026939125384740892) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 6936669404126758780942) (lf 7449731143) (lf 7449731143)) (lf 16443547861)) (node (node (lf 10182981059645553131524) (lf 126455112319016) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 132503030849709) (lf 9298276004821570879540) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839366271999406669852) (lf 1261594) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358887615)) (node (node (lf 51131384602653) (lf 131955757547606) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026781) (lf 7305541231908302716936) (lf 35738222026781) (lf 35738222026781)) (node (lf 127008828350631) (lf 7305703376888051138596) (lf 127008828350631) (lf 127008828350631)) (lf 3260687)) (node (node (lf 1008911880453079196) (lf 1008916277895102488) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241696) (lf 130851011411976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132507192090799) (lf 120958090969136) (lf 132507192090799) (lf 132507192090799)) (lf 3227993))) (node (node (node (lf 1188972293469052932) (lf 1135039056821846128) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59927477723173) (lf 9371810772940340330536) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430150867) (lf 8117306060842591354894) (lf 14430150867) (lf 14430150867)) (lf 17114833147)) (node (node (lf 3825475609) (lf 136350985551916) (lf 3825475609) (lf 3825475609)) (node (lf 4094074917) (lf 9371954901322555981888) (lf 4094074917) (lf 4094074917)) (node (lf 1135030266232520860) (lf 8707800036183045177370) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889590897)) (node (node (lf 990879889489084556) (lf 138555109113976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557187765) (lf 7305604282303086018568) (lf 106115557187765) (lf 106115557187765)) (node (lf 1621361844068073572) (lf 129753378816036) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3195173)) (node (node (lf 88255274378863047984037892) (lf 9371909843336049639448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197630113) (lf 87970325725196) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584211025) (lf 140750776959046) (lf 7584211025) (lf 7584211025)) (lf 3260781)))) (node (node (node (node (lf 1138821) (lf 3309953) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 8486258964412544385052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664488512300269574) (lf 120955675049996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 141303419347121)) (node (node (lf 1206988891270258698) (lf 138548666662936) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 34637904994319) (lf 9372080988917983051816) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510272597) (lf 8117459183229922230286) (lf 6510272597) (lf 6510272597)) (lf 114852675792889672658288700)) (node (node (lf 120407194837147) (lf 123157785346106) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543129) (lf 8412679184486756958292) (lf 4362543129) (lf 4362543129)) (node (lf 140752589652128) (lf 1310752) (lf 140752589652128) (lf 140752589652128)) (lf 141303956250849)) (node (node (lf 855771900802187406) (lf 7822131139562495524888) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9298023808194401632412) (lf 8707601867903835865096) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429788193594314407980) (lf 1622086) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3309881))) (node (node (node (lf 303109) (lf 16644137080) (lf 303109) (lf 303109)) (node (lf 2751782921) (lf 9150449837458353291292) (lf 2751782921) (lf 2751782921)) (node (lf 876623) (lf 8781587004781436207116) (lf 876623) (lf 876623)) (lf 137455329886418)) (node (node (lf 783713206178758790) (lf 125354929586206) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189365801) (lf 7084387492795500675124) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853203) (lf 8117288053041151606810) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 51129505521691) (lf 16107765872) (lf 51129505521691) (lf 51129505521691)) (node (lf 1414197357364871227) (lf 9150621013826612281444) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 130307497681061) (lf 129753110380576) (lf 130307497681061) (lf 130307497681061)) (lf 3260681)) (node (node (lf 106113677910173) (lf 8412490000317058220056) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 8707655911099364409352) (lf 12819325087) (lf 12819325087)) (node (lf 1135037413930598572) (lf 140753327095916) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 1116991672963498036) (lf 10134560903) (lf 10134560903)) (node (lf 792726454291169416) (lf 7822176178857304195102) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1513271053890756686) (lf 8781343811501069385742) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2039929)) (node (node (lf 10268893331) (lf 139649252048936) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 9150539925943575281722) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890978005) (lf 7305703371390492999706) (lf 123709890978005) (lf 123709890978005)) (lf 140204511707326)) (node (node (lf 51131384569869) (lf 131956428636256) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860085) (lf 8781280757807751200776) (lf 68723570860085) (lf 68723570860085)) (node (lf 127008761233574) (lf 8707655926492527198244) (lf 127008761233574) (lf 127008761233574)) (lf 3277077)) (node (node (lf 11208532131) (lf 1117002668952191000) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 78074720927756) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411994799) (lf 130853695766576) (lf 131407411994799) (lf 131407411994799)) (lf 3244381))) (node (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 1117002670025932840) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 96766553096206) (lf 14430134419) (lf 14430134419)) (lf 17114816747)) (node (node (lf 88520954929289) (lf 102266258800686) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702591025317) (lf 9372026958916594040896) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321745) (lf 9445723842328297963546) (lf 6510321745) (lf 6510321745)) (lf 70926889394241)) (node (node (lf 1302559) (lf 6198808653873847435288) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 6051252706886319079432) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925227) (lf 103365904662576) (lf 1925227) (lf 1925227)) (lf 3326245)) (node (node (lf 95119098552483) (lf 8855464059666025971736) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933595480224) (lf 8117288045344570212364) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584194641) (lf 8781641085360360095824) (lf 7584194641) (lf 7584194641)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 9150666008041444212760) (lf 99517413531813) (lf 99517413531813)) (node (lf 811075) (lf 7305649320498383061004) (lf 811075) (lf 811075)) (node (lf 8657969233) (lf 9445804936808404729936) (lf 8657969233) (lf 8657969233))) (node (node (lf 900812294652502150) (lf 98966247473176) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915460010125) (lf 9150548923247225389096) (lf 103915460010125) (lf 103915460010125)) (node (lf 761941) (lf 1163278) (lf 761941) (lf 761941)) (lf 9372081034554964132026)) (node (node (lf 828750302635278472) (lf 126455514972206) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516153) (lf 1117015866312949856) (lf 516153) (lf 516153)) (node (lf 70925010313249) (lf 90170691190816) (lf 70925010313249) (lf 70925010313249)) (lf 116061638510497148659695712)) (node (node (lf 34636831121423) (lf 7822122132363240767512) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472885) (lf 8117288043145546956808) (lf 139101174472885) (lf 139101174472885)) (node (lf 16846266603) (lf 129754184122416) (lf 16846266603) (lf 16846266603)) (lf 3178801))) (node (node (node (lf 1335431) (lf 11543863340) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 8855211860285916020764) (lf 11745435815) (lf 11745435815)) (node (lf 126458200129735) (lf 7305703363693911605260) (lf 126458200129735) (lf 126458200129735)) (lf 1085498367919390896)) (node (node (lf 94568470126730) (lf 102265050841116) (lf 94568470126730) (lf 94568470126730)) (node (lf 105015240155279) (lf 9297996777246626889772) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120885273) (lf 9445669792535699652622) (lf 8120885273) (lf 8120885273)) (lf 141304224768189)) (node (node (lf 120407194820755) (lf 116561118134336) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526453) (lf 9298239993616737894484) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 7674638256163890004000) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856)) (node (node (lf 35736342749213) (lf 6346436649659320827928) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 108860778528776) (lf 4362592287) (lf 4362592287)) (node (lf 132507057873069) (lf 1704016) (lf 132507057873069) (lf 132507057873069)) (lf 3326269))) (node (node (node (lf 1155205) (lf 109961364463640) (lf 1155205) (lf 1155205)) (node (lf 2751766537) (lf 9150593952646429409308) (lf 2751766537) (lf 2751766537)) (node (lf 1925339) (lf 129751768203276) (lf 1925339) (lf 1925339)) (lf 16980582645)) (node (node (lf 115459056910483) (lf 102265856147496) (lf 115459056910483) (lf 115459056910483)) (node (lf 62126769446957) (lf 9298023803242437673012) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126020867820241050) (lf 90170288537626) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 9445872513900345000124)) (node (node (lf 51129237069837) (lf 123159530176596) (lf 51129237069837) (lf 51129237069837)) (node (lf 137451705696443) (lf 9372063014101892137072) (lf 137451705696443) (lf 137451705696443)) (node (lf 16443547813) (lf 103365099356196) (lf 16443547813) (lf 16443547813)) (lf 3244301)) (node (node (lf 106113677893785) (lf 900815593186639896) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 8707754990291166740488) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 8117459201921619902512) (lf 69826572574767) (lf 69826572574767)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 1144019867797536832) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350181) (lf 8855211866882985787432) (lf 33538393350181) (lf 33538393350181)) (node (lf 184725470445649) (lf 8117288046444081840142) (lf 184725470445649) (lf 184725470445649)) (lf 140754200461496)) (node (node (lf 14429642899) (lf 13423181868) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320616) (lf 1035937878343729216) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053766813) (lf 8781496940485470027802) (lf 139103053766813) (lf 139103053766813)) (lf 70927023841345)) (node (node (lf 121506572230797) (lf 131956697071716) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 6936615357632695353352) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121098343) (lf 108862657576996) (lf 8121098343) (lf 8121098343)) (lf 3277083)) (node (node (lf 55528088969251) (lf 8486457120597125791768) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197728441) (lf 84671790792716) (lf 141300197728441) (lf 141300197728441)) (node (lf 1144045712696983726) (lf 114362497499206) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 900806797361922076) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369674885) (lf 8707601870102859120652) (lf 15369674885) (lf 15369674885)) (node (lf 141303419363565) (lf 8781713149551467921500) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 221195) (lf 116558433779736) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 8486529186987256873000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 7674638246268285353998) (lf 1761367) (lf 1761367)) (lf 70926889492573)) (node (node (lf 32437673631771) (lf 139649654702126) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 1080990367828803686) (lf 1515671) (lf 1515671)) (node (lf 70925010214945) (lf 90170691190816) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002305)) (node (node (lf 105014166282395) (lf 8855139800492854706200) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 90169080578056) (lf 103915996946589) (lf 103915996946589)) (node (lf 1941613) (lf 120958896275516) (lf 1941613) (lf 1941613)) (lf 3375413))) (node (node (node (lf 729663413244969092) (lf 12886040640) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15503515811) (lf 8486313007608072929308) (lf 15503515811) (lf 15503515811)) (node (lf 126458200121478) (lf 8781496932788888633356) (lf 126458200121478) (lf 126458200121478)) (lf 1666398940121808978)) (node (node (lf 9961593105863866925062) (lf 117658213859356) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 1135017068803883052) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967193) (lf 9445723835731228196878) (lf 8120967193) (lf 8120967193)) (lf 141304224719085)) (node (node (lf 8043618172539944263818) (lf 136352327729216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 9298194964217533874272) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 103364830920736) (lf 15504007331) (lf 15504007331)) (lf 3162371)) (node (node (lf 35736342732825) (lf 8486258962213521129496) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 129751499767816) (lf 4228243487) (lf 4228243487)) (node (lf 139104396091621) (lf 1802332) (lf 139104396091621) (lf 139104396091621)) (lf 3522881))) (node (node (node (lf 1543577607) (lf 954848892238331932) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 9150620974244193681436) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 9445804899425009385484) (lf 5436465223) (lf 5436465223)) (lf 16980549861)) (node (node (lf 10182981046451145162756) (lf 117659019165736) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11216124835161333661736) (lf 9298167918430513791028) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 68725987057693) (lf 96767358402586) (lf 68725987057693) (lf 68725987057693)) (lf 2089087)) (node (node (lf 6241394717) (lf 138552693194836) (lf 6241394717) (lf 6241394717)) (node (lf 1548349) (lf 6051162634893771505672) (lf 1548349) (lf 1548349)) (node (lf 7449927751) (lf 1343524) (lf 7449927751) (lf 7449927751)) (lf 3162383)) (node (node (lf 864779649745649816) (lf 9297969744653746339864) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567457) (lf 120955406614536) (lf 70922862567457) (lf 70922862567457)) (node (lf 110621361578709332567638062) (lf 114361021104176) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293521))) (node (node (node (lf 1188963496369373188) (lf 1117015862219309152) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477755949) (lf 8855274917277769089064) (lf 59927477755949) (lf 59927477755949)) (node (lf 16107839688) (lf 6493992582353198022670) (lf 16107839688) (lf 16107839688)) (lf 8523849851)) (node (node (lf 7895918115861830975622) (lf 125355869110316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564863656) (lf 8855446067257749012544) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103053717661) (lf 8707755000186771390490) (lf 139103053717661) (lf 139103053717661)) (lf 70927023743073)) (node (node (lf 121508719763613) (lf 136355548954736) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 84671522357256) (lf 68723570810925) (lf 68723570810925)) (node (lf 7584129065) (lf 120957285662756) (lf 7584129065) (lf 7584129065)) (lf 3277089)) (node (node (lf 55528894308389) (lf 8265105198911463276568) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288670369) (lf 84671790792716) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856946257) (lf 8781641079862801956934) (lf 62129856946257) (lf 62129856946257)) (lf 3178861)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 6641584557038233780252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125358554284164) (lf 103363488743436) (lf 125358554284164) (lf 125358554284164)) (node (lf 141303419363505) (lf 140753461313646) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 9150620980841263448104) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430126230) (lf 7305757407988951777294) (lf 14430126230) (lf 14430126230)) (lf 68727329366077)) (node (node (lf 85232590957988797898440714) (lf 131953475846196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 104465954029718) (lf 1144046260170244208) (lf 104465954029718) (lf 104465954029718)) (node (lf 141302345375905) (lf 108862389141536) (lf 141302345375905) (lf 141302345375905)) (lf 141304224751841)) (node (node (lf 105014032031887) (lf 6641539518842936737816) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084401006900703232156) (lf 7674584199774221926408) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68726792429613) (lf 140750105870396) (lf 68726792429613) (lf 68726792429613)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 15033524320) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 9297996768450533867548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399305) (lf 8707754992490189996044) (lf 14027399305) (lf 14027399305)) (lf 2056419)) (node (node (lf 86871016292486) (lf 136349911810076) (lf 86871016292486) (lf 86871016292486)) (node (lf 1071961176731410574) (lf 9150548925446248644652) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8255152219) (lf 8781713106670514438158) (lf 8255152219) (lf 8255152219)) (lf 141304224653501)) (node (node (lf 2214830107) (lf 15034024032) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 9372063005305799114848) (lf 16711622825) (lf 16711622825)) (node (lf 7852630117) (lf 8707800039481580060704) (lf 7852630117) (lf 7852630117)) (lf 3178761)) (node (node (lf 10625756967207516225560) (lf 7822194189957278826520) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 7674638242969750470664) (lf 12953575583) (lf 12953575583)) (node (lf 1135039063399416036) (lf 1933420) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227975))) (node (node (node (lf 2617368583) (lf 109961767116830) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 9298275991627431346204) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 7305604285601620901902) (lf 5302181903) (lf 5302181903)) (lf 16443547829)) (node (node (lf 10182981059645553180676) (lf 131952670539816) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 106114751783081) (lf 8265006138411358617658) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861148) (lf 130852219371546) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140754603163886)) (node (node (lf 4093878285) (lf 136353804124246) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 8117197971152999383048) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407143297191) (lf 7674638258362913259556) (lf 131407143297191) (lf 131407143297191)) (lf 3326223)) (node (node (lf 1008911880453079192) (lf 1026930676404617240) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96718788228421268288176160) (lf 140746616209416) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 140203907735783) (lf 8707854091473201627184) (lf 140203907735783) (lf 140203907735783)) (lf 3440987))) (node (node (node (lf 110511187370119) (lf 1135043454868357240) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 1026930677478359080) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698586323) (lf 90169483231246) (lf 14698586323) (lf 14698586323)) (lf 16980599019)) (node (node (lf 270361) (lf 138550008840236) (lf 270361) (lf 270361)) (node (lf 7852171301) (lf 9150620994035402981440) (lf 7852171301) (lf 7852171301)) (node (lf 1135028616763703452) (lf 8781587012478017601562) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590881)) (node (node (lf 990895282853224602) (lf 139654620758136) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472891) (lf 84671522357256) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621357445350457384) (lf 130852890460196) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3227941)) (node (node (lf 88255274414891845003001860) (lf 8486511163792654336024) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7121298999747529801888) (lf 6493974566855176880140) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584210993) (lf 8781713137456840015942) (lf 7584210993) (lf 7584210993)) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 10201686040) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8855193845887406506012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 1146892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507057660081)) (node (node (lf 9887652997285959254020) (lf 92369446043676) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 6862999537914772619308) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120885333) (lf 108861181181966) (lf 8120885333) (lf 8120885333)) (lf 114852675792889672121417788)) (node (node (lf 102814874558611) (lf 125356808634426) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 9150548947436481200212) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214430625952) (lf 129753110380576) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141303956250817)) (node (node (lf 855771900802154638) (lf 7895918115857467949080) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9298010295745849426076) (lf 8781388844198808289288) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429788191944845590572) (lf 129755660517446) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 16912572540) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 9371810766343270563868) (lf 26940786647049) (lf 26940786647049)) (node (lf 647179) (lf 120955675049996) (lf 647179) (lf 647179)) (lf 2007157)) (node (node (lf 1204243) (lf 136350046027806) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 8264979113515059462196) (lf 62125695688749) (lf 62125695688749)) (node (lf 16846135515) (lf 90170288537626) (lf 16846135515) (lf 16846135515)) (lf 139104664395965)) (node (node (lf 1946378253) (lf 16644636792) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751533025091610) (lf 9150666049822886068324) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15369789605) (lf 130852622024736) (lf 15369789605) (lf 15369789605)) (lf 3293449)) (node (node (lf 123705863954589) (lf 8855211858086892765208) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325179) (lf 7305757404690416893960) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399366828) (lf 140753461313646) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 1008911878976176192) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 8264898036627138740254) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 184724396580942) (lf 6051252710184853962766) (lf 184724396580942) (lf 184724396580942)) (lf 1056889)) (node (node (lf 10671562903) (lf 95669054717996) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 9298167921729048674362) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103322218715) (lf 7674638252865355120666) (lf 139103322218715) (lf 139103322218715)) (lf 2105473)) (node (node (lf 88521223397517) (lf 136354475212896) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064438813) (lf 5903597689503081414664) (lf 33539064438813) (lf 33539064438813)) (node (lf 130857387475110) (lf 7305757420083579682852) (lf 130857387475110) (lf 130857387475110)) (lf 3293461)) (node (node (lf 15235063971) (lf 1144024266716463128) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 6936615359831718608908) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144046262788374758) (lf 8117459208518689669180) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3277149))) (node (node (node (lf 756688309476966532) (lf 86871619387416) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304007577765) (lf 7896161319033439420456) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 103363622961166) (lf 14698569875) (lf 14698569875)) (lf 17114816731)) (node (node (lf 101715631349897) (lf 105564793733166) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366442524836) (lf 9298276011418640646208) (lf 103366442524836) (lf 103366442524836)) (node (lf 8657838173) (lf 129752707727386) (lf 8657838173) (lf 8657838173)) (lf 70926621089889)) (node (node (lf 18144022454295) (lf 6346382606463792283672) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021037) (lf 87970057289736) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449976939) (lf 108863462883376) (lf 7449976939) (lf 7449976939)) (lf 3359023)) (node (node (lf 125905424130211) (lf 9150611964845915668504) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933327044768) (lf 87970325725196) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7584194609) (lf 129756331606096) (lf 7584194609) (lf 7584194609)) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 95119098552453) (lf 9298239960631389061144) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369674953) (lf 7674584201973245181964) (lf 15369674953) (lf 15369674953)) (node (lf 8657969201) (lf 129757136912476) (lf 8657969201) (lf 8657969201))) (node (node (lf 900812294652502148) (lf 102264782405656) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304812884133) (lf 8855446054063609479208) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832804051) (lf 129751902421006) (lf 14832804051) (lf 14832804051)) (lf 2072701)) (node (node (lf 101165808427144) (lf 131953073193006) (lf 101165808427144) (lf 101165808427144)) (node (lf 1396149973103722518) (lf 1035953272043389028) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 8657838161) (lf 6936714450018637217824) (lf 8657838161) (lf 8657838161)) (lf 116061638501487749844697152)) (node (node (lf 10551816850933027127318) (lf 7895909108658213191704) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 106115557073053) (lf 87970057289736) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040943843) (lf 140749300564016) (lf 16040943843) (lf 16040943843)) (lf 3211569))) (node (node (node (lf 1204363) (lf 11678081070) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 6862999529118679597084) (lf 11342766215) (lf 11342766215)) (node (lf 117661167575174) (lf 96766418878476) (lf 117661167575174) (lf 117661167575174)) (lf 1153054011731607728)) (node (node (lf 774704907278172292) (lf 105563585773596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131404458762415) (lf 7822284272944942678060) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967253) (lf 120955809267726) (lf 8120967253) (lf 8120967253)) (lf 139105067180253)) (node (node (lf 120409073901723) (lf 117660629778496) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 9150593984532266614870) (lf 12416622761) (lf 12416622761)) (node (lf 15772459235) (lf 96767761055776) (lf 15772459235) (lf 15772459235)) (lf 9482770506746634698944)) (node (node (lf 35736342749209) (lf 900812294651707416) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 114358336749576) (lf 8523358271) (lf 8523358271)) (node (lf 139104127639781) (lf 129756331606096) (lf 139104127639781) (lf 139104127639781)) (lf 3350935))) (node (node (node (lf 1351813) (lf 1008889888743620632) (lf 1351813) (lf 1351813)) (node (lf 3288670217) (lf 9371954881531346681884) (lf 3288670217) (lf 3288670217)) (node (lf 1794187) (lf 130851279847436) (lf 1794187) (lf 1794187)) (lf 16712114405)) (node (node (lf 5704687641) (lf 105564391079976) (lf 5704687641) (lf 5704687641)) (node (lf 62126769446953) (lf 1035937877538422836) (lf 62126769446953) (lf 62126769446953)) (node (lf 1810525) (lf 8707601877799440515098) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 51131384569883) (lf 125358553464916) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004373065261210) (lf 9372081028500401651824) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1099008066820260004) (lf 108862657576996) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260685)) (node (node (lf 123705863938201) (lf 900818891721572376) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222010417) (lf 9445624753240890982408) (lf 35738222010417) (lf 35738222010417)) (node (lf 69826438291503) (lf 108863462883376) (lf 69826438291503) (lf 69826438291503)) (lf 3211601))) (node (node (node (lf 13355901063) (lf 131954818244720) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 8855247895680004816936) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 87970459942926) (lf 132506252353737) (lf 132506252353737)) (lf 140754200461496)) (node (node (lf 10671546503) (lf 116559775957036) (lf 10671546503) (lf 10671546503)) (node (lf 1080961229026328744) (lf 1080973874617516096) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103322218709) (lf 7674737332057157451802) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808625)) (node (node (lf 121508719730843) (lf 136354743648356) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221912093) (lf 7674485120582419595272) (lf 35738221912093) (lf 35738221912093)) (node (lf 7584145449) (lf 8707755005684329529380) (lf 7584145449) (lf 7584145449)) (lf 3490079)) (node (node (lf 29140078338083) (lf 9150539907251877609496) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557105825) (lf 6493947545257412608012) (lf 106115557105825) (lf 106115557105825)) (node (lf 1974385) (lf 8707800060372300988486) (lf 1974385) (lf 1974385)) (lf 3211625)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 99517413499013) (lf 8264852999531353325596) (lf 99517413499013) (lf 99517413499013)) (node (lf 15302557896) (lf 8781388846397831544844) (lf 15302557896) (lf 15302557896)) (node (lf 132507192107217) (lf 9445795936206219739228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155211) (lf 117657945423896) (lf 1155211) (lf 1155211)) (node (lf 1062952877965025444) (lf 8855464068462118993960) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839151175) (lf 8117360104038119899150) (lf 5839151175) (lf 5839151175)) (lf 70926889492541)) (node (node (lf 50031738724379) (lf 102266661453876) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564839) (lf 1117019164847833190) (lf 1564839) (lf 1564839)) (node (lf 141302345474257) (lf 8707601881097975398432) (lf 141302345474257) (lf 141302345474257)) (lf 141304358904001)) (node (node (lf 88521357582479) (lf 9150287705672744402968) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 6493992579054663139336) (lf 139100905971885) (lf 139100905971885)) (node (lf 68727060930667) (lf 1540156) (lf 68727060930667) (lf 68727060930667)) (lf 3391797))) (node (node (node (lf 1089541) (lf 1638539) (lf 1089541) (lf 1089541)) (node (lf 11745419399) (lf 8855247889082935050268) (lf 11745419399) (lf 11745419399)) (node (lf 14027399367) (lf 7674737324360576057356) (lf 14027399367) (lf 14027399367)) (lf 2056437)) (node (node (lf 9961593105864873598986) (lf 123155772080156) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 855780697969049742) (lf 7896161321232462676012) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1549291054145634328) (lf 129751902421006) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304224719069)) (node (node (lf 8043618171440365453450) (lf 138551351017536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 9150666047623862812768) (lf 12953526425) (lf 12953526425)) (node (lf 15772442787) (lf 8707709967489032486944) (lf 15772442787) (lf 15772442787)) (lf 3195139)) (node (node (lf 53330676293657) (lf 8855193843688383250456) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 130851011411976) (lf 8523341855) (lf 8523341855)) (node (lf 132507057823917) (lf 129757136912476) (lf 132507057823917) (lf 132507057823917)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 963856091493089308) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824393) (lf 9150666010240467468316) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 84671925010446) (lf 7449747535) (lf 7449747535)) (lf 16980549845)) (node (node (lf 10182981059645553180690) (lf 123156577386536) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524526761) (lf 8855473082258443518004) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725718556701) (lf 103364428267546) (lf 68725718556701) (lf 68725718556701)) (lf 1720445434923532350)) (node (node (lf 33537319477261) (lf 123159664394326) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026805) (lf 76974940848136) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 129753378816036) (lf 6912794663) (lf 6912794663)) (lf 3211535)) (node (node (lf 1008894837821505688) (lf 9150449835259330035736) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 70922862469153) (lf 8707854069482969071624) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507192090855) (lf 8707800048277673082928) (lf 132507192090855) (lf 132507192090855)) (lf 3342673))) (node (node (node (lf 1188972292462395396) (lf 1144037459983581280) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416781) (lf 8265006128515753967656) (lf 59926672416781) (lf 59926672416781)) (node (lf 16107962577) (lf 7305649321597894688782) (lf 16107962577) (lf 16107962577)) (lf 8389615675)) (node (node (lf 1253401) (lf 126455380754476) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 9150593972437638709312) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520916) (lf 8781541976481743814682) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023743041)) (node (node (lf 121508719730829) (lf 138554572243056) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 6493947543058389352456) (lf 68723570745373) (lf 68723570745373)) (node (lf 8120999977) (lf 8707854084876131860516) (lf 8120999977) (lf 8120999977)) (lf 3326241)) (node (node (lf 88253503491431971867082756) (lf 9150548914451132366872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695665) (lf 8707556834106585333772) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856946225) (lf 129755660517446) (lf 62129856946225) (lf 62129856946225)) (lf 3195245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 900812294920142876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15302557828) (lf 108861046964236) (lf 15302557828) (lf 15302557828)) (node (lf 132507191877809) (lf 9445804952201567518828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1206980094170578948) (lf 131951596797976) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1433647) (lf 9150666016837537234984) (lf 1433647) (lf 1433647)) (node (lf 118211594469526) (lf 8117414147233648443406) (lf 118211594469526) (lf 118211594469526)) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543157) (lf 1135043458961997944) (lf 4362543157) (lf 4362543157)) (node (lf 140752589652176) (lf 114359947362336) (lf 140752589652176) (lf 140752589652176)) (lf 141304224751809)) (node (node (lf 720663361889681550) (lf 6862900447727854010392) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9298023808194401697964) (lf 8117306057544056471560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13429788193594314408036) (lf 114362497499206) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473719))) (node (node (node (lf 106501) (lf 15301959780) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 8265006121918684200988) (lf 1384489) (lf 1384489)) (node (lf 114362699792520) (lf 8781541968785162420236) (lf 114362699792520) (lf 114362699792520)) (lf 2056403)) (node (node (lf 95667109314694) (lf 138548935098396) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176664227982) (lf 9150593961442522431532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869851) (lf 9445804900524521013262) (lf 6241869851) (lf 6241869851)) (lf 141304224522429)) (node (node (lf 18143888236557) (lf 15302459492) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 9372081019704308629600) (lf 16711622809) (lf 16711622809)) (node (lf 7315693605) (lf 120957017227296) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 10625756967207516209176) (lf 7895981166252251250712) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 8117360100739585015816) (lf 17114341567) (lf 17114341567)) (node (lf 1080994218402152620) (lf 1949806) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3293511))) (node (node (node (lf 4764852231) (lf 1008893187278503966) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222793) (lf 9372062967922403770396) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731087) (lf 84671925010446) (lf 7449731087) (lf 7449731087)) (lf 16443416757)) (node (node (lf 2080579607) (lf 136350717116456) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849705) (lf 9298023806540972556346) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839492372788973043740) (lf 140747824168986) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140754603163838)) (node (node (lf 6241361933) (lf 125359358771296) (lf 6241361933) (lf 6241361933)) (node (lf 33539064504365) (lf 76974940848136) (lf 33539064504365) (lf 33539064504365)) (node (lf 130857387704518) (lf 8117360116132747804708) (lf 130857387704518) (lf 130857387704518)) (lf 3195157)) (node (node (lf 1008911880453062808) (lf 1035937875659374616) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228420168508112928) (lf 9445795890026731372552) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 132507192058031) (lf 8781641067768174051376) (lf 132507192058031) (lf 132507192058031)) (lf 3178845))) (node (node (node (lf 110512261111943) (lf 1144050654123114616) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477723149) (lf 1035937876733116456) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916691) (lf 8707601871202370748430) (lf 14295916691) (lf 14295916691)) (lf 16980599003)) (node (node (lf 204809) (lf 139649520484396) (lf 204809) (lf 204809)) (node (lf 11363716799950966136868) (lf 9150666030031676768320) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1135030266232471708) (lf 120956614574106) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889590849)) (node (node (lf 990895282651873420) (lf 139654889193596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399665325) (lf 8707556831907562078216) (lf 103916399665325) (lf 103916399665325)) (node (lf 1621361844068073512) (lf 140748495257636) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3260709)) (node (node (lf 88255274414894044026257412) (lf 9150593950447406153752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595545776) (lf 6936696424625011425292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129856716849) (lf 9445804931310846591046) (lf 62129856716849) (lf 62129856716849)) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 10470121500) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 9150341751067296202780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 129751768203276) (lf 127008023060679) (lf 127008023060679)) (lf 141303419117745)) (node (node (lf 774704907278172292) (lf 94568469331996) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11142328850567662002214) (lf 7084360466799689891884) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167513) (lf 8707754993589701623822) (lf 5839167513) (lf 5839167513)) (lf 114852675792886373586534460)) (node (node (lf 120407060603027) (lf 131953878499386) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825541145) (lf 9150593983432754987092) (lf 3825541145) (lf 3825541145)) (node (lf 140752589553824) (lf 130852622024736) (lf 140752589553824) (lf 140752589553824)) (lf 141303956119745)) (node (node (lf 855771350710796430) (lf 8264852997332330070040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808193998979228) (lf 9445471630853560107016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788193594314358828) (lf 130855172161606) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 17046790270) (lf 11074084997) (lf 11074084997)) (node (lf 3288670245) (lf 1035937875927810076) (lf 3288670245) (lf 3288670245)) (node (lf 876611) (lf 8707854071681992327180) (lf 876611) (lf 876611)) (lf 8389599349)) (node (node (lf 221203) (lf 94569274638376) (lf 221203) (lf 221203)) (node (lf 35737416622121) (lf 8855274923874838855732) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853147) (lf 6493992588950267789338) (lf 14832853147) (lf 14832853147)) (lf 139104127525053)) (node (node (lf 4093878299) (lf 16913072252) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 9298240002412830916708) (lf 105016045559963) (lf 105016045559963)) (node (lf 16443613413) (lf 140748226822176) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 106113677910169) (lf 9150359763266782461976) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819226783) (lf 8781496930589865377800) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 8117414165925346115632) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 1080969473014235200) (lf 13355786375) (lf 13355786375)) (node (lf 828759099802173576) (lf 1117002669354844190) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184725470322766) (lf 87970459942926) (lf 184725470322766) (lf 184725470322766)) (lf 991289)) (node (node (lf 10268893319) (lf 98967589650476) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607917) (lf 9150620990736868098106) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709890977949) (lf 96767358402586) (lf 123709890977949) (lf 123709890977949)) (lf 70927023841401)) (node (node (lf 103914654638235) (lf 138553498501216) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860077) (lf 6051171642093026263048) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584145509) (lf 8117414159328276348964) (lf 7584145509) (lf 7584145509)) (lf 3326229)) (node (node (lf 15235080355) (lf 7896161310237346398232) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744801) (lf 7305550241306580729868) (lf 141300197744801) (lf 141300197744801)) (node (lf 1080995317913796782) (lf 8781541995173441486908) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3293533))) (node (node (node (lf 900803497552822404) (lf 92369177608216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511117) (lf 8265096200508301541416) (lf 103915728511117) (lf 103915728511117)) (node (lf 981902380739747986) (lf 108861181181966) (lf 981902380739747986) (lf 981902380739747986)) (lf 17114816699)) (node (node (lf 87971199107208) (lf 13423198254) (lf 87971199107208) (lf 87971199107208)) (node (lf 134153036562613) (lf 9372062987713613070400) (lf 134153036562613) (lf 134153036562613)) (node (lf 6510321697) (lf 130852219371546) (lf 6510321697) (lf 6510321697)) (lf 70926621089857)) (node (node (lf 18144022454287) (lf 6641530511643681980440) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 6493974564656153624584) (lf 139100906021021) (lf 139100906021021)) (node (lf 8255283307) (lf 114361021104176) (lf 8255283307) (lf 8255283307)) (lf 3440943)) (node (node (lf 99517413499043) (lf 9298185917435860516888) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602263833815416992) (lf 9445453618654073847820) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084186193) (lf 130855843250256) (lf 70926084186193) (lf 70926084186193)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p28841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d277fc74b0f4e1f3c2324efd82d6028277dc03101313be63c587cc9def025c3a087431012202c3b087370226002c0374ef582da075a779c03100dd3b1609b8ec51db91d963fd87649de3017c21884289ddf08fc72f4eed9dca0262775c27905c53ba634b827702b6166c714809a9dcf3b4c3ef43f187be0fc418a4ee59c52166a3fac7e30fea166a771c4fb0a1234da72ec031048e39723c5c7e30f153b863e787e108ba10e42694edf9dbe3b8427d8e0a9dc3380476fc50709fa37e2053c027003a029a76ec089006e052404b4edb810201fc19981009db3063c0c883149daf01042094ed5806e027471485989da71f8c3fa4879866604122e8c5d1089521de07284948f270ef43c94875866a097a439c32905fd21c6309846e90cb05b4245486390ee21c443186df10c921c637586f710f12186439886110ea1be44384ebd80da1d363a688090e693a961868309033d370604c885d8e86202c39b806c908f0264421c45d107f1d2c3d387ce903b0eec1a14667903a024c4238d87107a21740e481c31086207c41083e307b237044158ea5069620fc31786df0cce20ea6e0c093021a33326dfc74500de3366402873890bb20f44238d871cd6215e41d86f51069211e40e83eb1d2e1124047883d1056210c42e81bb104233641ad835f105220941468293042216d438e883b10ae211a66cc3eb1b81217641a883d088e13cc40f84cd06c236fa42bc3eb108620d474b882b021a207c0e28ebc908f20f4049808f19b20d6c1af8829104a0a341028211104615bc41b48439d2e20ac04981c90386207c4108361021a3362419c2af0462177240ececd1a2106be40587ee835720ec419881c835306a442e8857108d06a60d481ab108506a60d781a88e1f0edc38783fc9da303740804833894a20ca767c10d06791e3e3c783d09d9b3b3441080930122337c0bf8c909d9b06847534ecb866a1992764c31107f93b1e0e483fa9d8b1d0440487611d8702fc0894ec18f621fb275fce2b0e813af6256881c9d7711cc24b4eb98f6a20143a847ad8f5a1ebc4094eb79042069c40e4791900e1e423cec8150f3906ae0d5884090af069c0d788569d6b0efc15741a5903e06944104eb3811e2ff2758c82d10761bac41f4e9f8452156a541c3351c8116b632685ad0d8121b631b86c490d70f042ef485f90da21ac438870110bd21b64368a830dfa2172541c6ff0e0221aa0cdc64d033521be5418e9f10dd3a961de8ea49d5f19cc36a41a5834a20b2756c385064a3aae32882fe90e721cc37b86f310bd21ce43986ff10c53aa6379883c9d4f024c04881969d4b024c33f834a97cb2fcc60d813b17c93a8e04782df0526023c014801b05be16bc10d828c9d4316c4363486f90ca1c0443748538c9a1b120d4c1a910a53a7e37486eb10b93a5e0498e969d3b0c9417f419b8b5a1b0a0cbc1970622066a74dc1b30e861dae405876a9d3319443624e9787620d0a74ac64b06561992749c44702da13c2748c5250ab51e3e3d5880f0f1d1e4e33f86d68e671ccc3c983069d1f08c42eb855c9d1b1954180486d90c21c0c4364e8b9b0a09d4609487790ea21dc37288609c3f09dc6bd433b8cde0cea15ac67f1c3d0ace159830f05693a264df84a7136908d60ed82348eb71fec3ad46cb897e04aa363c6cb0c5e1b1a743c67906913a160708e8388e61252740c64713dd39fe32686c91c7b18d42a34a738c9e1b22538c3071c7a1ea21ffc22d0a5a1562083c62f0c6e122a07fc107061a03fa1fdc3ff06120fea537ca7314de1ba45384e7d8d661cac2778e7b866a39e6324866896632bcc59886ff16692d16184830f04b92bde57b8b430dca2d1273bc16b008a028273ac7111ce70edc36b4e718666097a3f5c0431cad0fbe1f783dd06291cc639887ea8147023c1448043014539be196825f1cdb0c3c1fb4e6b866219aa734c04508252a26047804501452a1619a866a950721dc43686f110c12a06196833303a91f9e2bc87ef10161f9a53fc5d1089611e433e849506221b5a53ec27b01451e063ff878084c308a42ae425b84b60c2c13049ef866a19a24f3c447005927864f089e713de126c4fb4a0b866e19aa4f9c3370cd127b64f68a851512126c54049ed93da2a0c24e8a7e93db12842538a7c93c3277c4f6849d13c1277e25084a713bd27ae50589f3093a27aa733c091016d39961188e638a4a1562730c6470cc5397e01c82671cbb026472dc2c90e86202c3c34e59812202d405b808100fe03a41df83331c41395e04780a29cab1d1c3eec7fb0fb9394e23a863a9ca3193431d4e4f806a09140374e4d8b02112a725c61d08dd1de63f187789c93183c2c085b69c8f015c722c29d0159389e01c8e270133022404c4e4380a201ba720c6450ccd02b604580ac84b30ccc12c47b190121ec271fc5ef0b311e36183878d1c7b20543c94e3b84a6020271cc0f1036538de02b80ac9c6b183c2364e338786388e3398e229c631d04717c8090e9938b607d83149c5720243b04e298fea1f8c3a44e2783e61dd63a288050ee9389629b85989c471c2c36b4e2184520c5270fc3bd06952a5e1de867f068d08360fe820d0059170e19781c50201088e2e18223053d2a5654b8b410ada2a5254bc55f0ac62a5a70ec2290ab1278e25384ad0942278c58d8e1b81c2125270cc0670859081e0fd82070059) (ReplayFast.packedGroup 6 0x1acc313503b8c721252382c65d0e0940e60158218a06f150c7b6503586560bfa819c267047a40c677d8f771de5389e0068e26a05f3fe477d502d831602ea2d3c5390a7e101c3fd84f50b4e112a815c4c10c7540a67bb8098a04f16d4812c6b90ff6112a811c3b90cf140860bd901f827a3f6a42ec03102ae03dc42e8096a03b3ddc04b4ff58b0209f47fa501b9eee3bea80cce5b0139405e3d9874301393f8e0208fe2a02b200c03e50138d5a18ea808c6b30b69403e21885431dad3f2e02f804108623f8c7e58410a01b0c9c805c65705fd40261418a88a00f05ec1e281d4a00b011c2a18416a0071cac39490018ce61b6a7ffc3bd0cfe1b6a7fec25b117d3fee05a806106293fe63a28cd90ed13fde2c08ff58c2216da7f9c03d1cad3f0e22b8fc29fe3195c4394e2d81fa38b20f3c1e70e593fbe78b8096902f14fc2dd864f082d07ae2bb81eb0ae51b3e3b388170d9d3fb632786c49fd71ec439a4fe98b7613b420b4fe7808609ec04f4fe588ee03127f1c43100be01fa7f0c0bf0282044a1a3c683068d3f7e07180e700593f7671780aa8ecb1d943a980aa9fb702fc0894fd98d1a18042cf4fd7804601fa7eac4111fa7194c2a34fd1807607e47a880d29f9f03140164fcd8d1a18042cd4fcb9d0a109a7e4c7bf0fb53f1e7c8807c9f8b01140504fc3809639123d5c6db0e451e7e3cf87aa9f83076c0164fbf87e618541754fbd8b36110426a4fbb8a7a151431d4fb981f6200a7dbc04100be10c40404fb39c5612dc7d981129f6b055c04d41159c5612dc08a8fb380261dc27d8c54d08393ebe2e58fad8ffa1eda7d4c03f1f513eae025806c9f53094c03e4fa78062025a798c2a91ccd3b5602580aa9d8b09bc77d4e5984de203a53ec2a91e6d277e02580ac9037019405d48158e86203e01b80989017026400080ac901319fc1de8344900f0a7471b4805801602aa2e6c57d053a1732401c24f04ae0c52400c05708351eee03280b483b307643dd47ff80b239623fcc08d1d891fa60448ed48fc711347c447d9889a117a3eac26d1ef51f4e0478a7c8f5f12b44ef4111811a044208ac08d02291076200841c8227023408940af811602ba058c08b016102ae04580aa8837100420d40978112025a04dc08901350276044809c8f4f1f642268f308f431ebc3d0472f900e1cba3d2c7a70f491dee3d3877a8ebf1e9c3af47558f4e1d523cbc80b0f2d005e40580168ee7202c3b941d98ffe07623cfc80f0f3d1df640a877c86471f8c19147c38fc6206a3e0c8050fd11efe40287d28f6b20143da477190121dc2396c8090e591ef640487f88c5b200c31647bb900218b225cc7d50971110e3e084428f371efc22147978f7a110a3cac7c308851dc63dd844286471e6c19143078f2e0c1a397c795060d07663b881d8802f1cbc00b472d8e5a005a7d2c15d014138de22a808b1c6d3e8e38e8e6a90ef11ec43b46cb81261b2a096c093025904a60498128825f024c0974131812604c205dc091017504ae049812a814b023c052409f811e027a05ac0910169028604780a09f43011c2448f9f8a8a105a3fdc4bd0ff53e7632e896c9f370a8411a4f9985420c523fec7e30ff93e5e21b84129f2b0aa42ef4f9180b63e427c9c3db054e0baa7c4c0891f113e4602e83149dfb023c77e4f8f8afa17327c6c54d0ae53e1e0198f869e47023c0b58f229f1300c47c44f8b81ee1f3c036873f8f4e1cfa7c4c0970e971d2c3d387cf08bd3e1e07b806c810f09d46a24085810a0064043464d8c9a1b0a7c2c50f08dd3e0e0288ef29f0303e427f81b6843f01447b34217843e007c10b40b78122018c15580b69eff11d42624f3383260c523fdc4bb0c751f6679984531bfd1e6618387af0f311d8e40587628edb1fec3b6476b8ed61f627bec293043d3dee1378c149ef3091c0394f778e6e1d0e40587429eeb082412d43cf879e36527b9c0331c853dc60198f669edf09bc6c84f6d808e104a7b5cf6b187a051c5f64f6b8286056c67b4ef78cfa1b5a54dc6970b352a660188ef695172a6454586e91535206640c87068173024405c434787760d1a7b4c74310161cdc7b3c0f900d93c2621d84390d2e3c22792c93112521ba449640b99e4a02e27b2c3c905953d8e0e981cf065e0fda7b0c4730c753c26784859a9ebf009410c47e5804a08523b3c7e50ecd3d766cd844d1b491fee3fd873a9eb712142694f5981ba3b6a7abc0f900e53d562698f539e221f1a7a8c5331e9f120420b47ef8fde202c3e34f4d87ea0c440814f4b8e6e1d5e40587568f130c441fa4739859a1ce440287889e93011c20b4f4789de12247a2c4871e753d0e07a80cc8eb320143ac4f41844a0ac279fc2470ed303dc039c03300e51d863b088090ed13cf63e7876f8f4e1dba79dc44b1e7316242c3863a9e6f024405c4f358032009414982189e673794798c44f1be13cbe05f80ca9e5b14442354e77811e39da795c03f01fa09540434f298a223c9e21a846a9e4b174c22546798cf20d12791c03d01411e8e40587a29e430cbc1fa4f1f8a2a21c278ec51508dd3c6e24284d69e3314dc0f94f178f4e1d2a761c45118fd10f621e84391d853c5602c8e669e271fec3b64f1190161f62787c23700f93c3628484649e173a7410a4f098fe61f7426a4f078c9e1b0a782c15309a93c060488f009e07141c2324f0180b2)) (q (ReplayFast.packedGroup 6 0x22ac24e88aca207012c228910300d941de00c9076a36f113c2fb845ea36b012c6e0c0311b8146ce45a84a7115d46c620e87b508bd46be22691ad8a1211728d5c02b043546a683b807ca34f0d4448851a58082105a400c4551001468e43d88a3018e22aa8d0c45108b91abe35c86af1b75467e0aa919d84e202728cdc56112714666273864f0d81465e0b7809ea32b10a424b43218642035c397519380f610da8c8c4950f5d2c7e7dd8f48953f09dc54f4a7b963e29ec2b28a76955309f48964aa5809643f40374aa384d6387c6c24aa182da0e6a54fc2711a9d2a7654e8aa915420d3c5524a9d953a2a8c1ad8a9e953b0d541b28a9ca31f03740cf40df888e036e06f80db0059463622880ac9d7b012c75e80aca31723442b88964a31305b435b84f6a30f08fc17981f8a30b1834896518380ae44ba8c0c0e5005945fe2b4893c960b086c31882fe960715442164b018cae0c02474c8eb11d2128447949d193a22c044e984a113b52c0625284a31609274658089d1095a2c0a8bec451015d02c602b8455016145ee228845e937b27044de8591137545e622291778c1a16d2593c79d10192c7e2b88567161d2c7602b804b17652c66025806e9617019c21449e1809644ba165c2cb0f0a38da3d7c9e10f5e2c2c251849f163d2c2e58e84a9164d1ebe25587af094a2c62584d17716162c242b78b12961715b42b88b0aa2ef29e453d856b14e945d630487d8a2e7184c2345171890a45aa8b7c57d089e1dc28b6c60308c13f760258fdd0e8145ae0ab914909a73954269516988a23b528b3c057083945961df82b0a2c713ec22e443d826a10f28b0c03d216d457e0b7915d84fe02928adc33304b93b96772809ca2b30f9c174515782c21b2a3ffc04108621ffa7f0c4b71fc145560c580b4a2a7062c7805151907e11828a7c45d229b1f1c8a5c743229300dc0ab8096a28f014420d51458bae450e1188558a28300b411583148cef19d433b844aa27f0064012821c855b0ab489ec1911e6d44ee7408e7b082944e639487270c8a27ba714c0390a6e38a289bc51108dd44d60328e66874f1b941d383d2a2670e941e95131a26229ec53b856114e944c6898856f0ad22c1a898cb0f0ac62c2a897c45108be43ac056512d8b0216e2895c6730dad3e5e0238f96a25300e413a8098a24f18442ef5125889e17cc22f479b88021e6a891c05122433ec42f9911e8aeb15d439887b6a23f1ed43ec511d87861b6a88dc68709dd446622285b6a22f058488ac4bf09e1444e03083eea22341843e3510f8a12440c7b3510d9e2e3b82885c0312213054404b510780661134882c509043e440e86d845c82d705ac82c5101897e04ba87fccd91f0d43f67ee8734a1f7051425b84d28887110c3ee84d0a09316f42db8675209143e67568216a1ef18e42c550f589de43ce2c28583091243c6243863a9f1700cc7c550ef81ee0332876c3f305d943a60bf845121d21172875c7550f9d43a63e28e2f1da9439e0bf80aaa1c3140c22e477b8ef61fda3cdcfb10afa1e6a86fc7c508b5436e39f87ce8fc7113487087e2a03b00c480e50798a8641e27cbc5431f2d4136226803121b6413486f47b58f6a1f2286fc0510e6e1ecc86f50e59ea61362871cf3100c6434a870c051012e1d043a287b119b2437e20e85671f0543760188e298b3238a404c50db806243663ec90d7907e026286ac4b70f2d434e53e82a91db20fb412882e2a0bf00cc82f481588be20543e347859c5e1e12868c5250851433e1948100a19b16042f050cb886e39a2864c23705cd1e567698794a18f14a411581e0a18b015c22a80aa8f371ed43cd50c3853a02ba836c12f20da04aa3ffc05f0ffd430601e90b89c8b115c72245058d1a141426c50bf86260ac2846d08d0d9542f6066800b00d942ee25f819d077604ba85cc165014142de1418e56a16b14bc0f050b388e6122a858c76d036542be083858aa15b130c26090ab8a7214fc31d50a980a200cc7d88feb1ecd10f6019804b1ece1cdc39a87631c5e10f27accf5900fd429e24d841aa14b05fc76a50a382ca3f123e9c0450fa54286116852d03c1427e32385468fff109c3ff8428a13b03a424c4e3f8afa38fa84dd0610f653e6605a8f991ccd42663af87e09f5301647d44f99877e3e6284bc03f00b238ea84ac2971ccd424e01b8096a12305ec3dd508fa112087a846c1952117112c09786810689422639b87431f4d421e0bd80baa10b00c4831821ea1071e8431650818612066283fc1db062940760a4901d1ecd41f60308063062941ee02384c309823eec20b4fb188a63ec2799c1951e6541e613e82168ec312dc0bf81130ec206ca7b4c04b1ed11d9625b817f0eca044a83bc02504353d0e2428f428ea706cc7898752a0eb01a418a507381fe21ea21ec17f087a02aa838c0bf019941be02b845502fe04dc718c0ab1c62025a836c3bb0cf141ae2a18ff4a0d30914721506786520412832c0f91f55418e39b90618e863b7282fccd91ecd417601e80a0a0b70a24021809ea0b30a0c05250578eb61d1a82ac2670131414e32582fea0a302dc76c8f00a09f144c279504d8e860262825c5852093160c31d50478caa0c0a822c2150432150417f5043883a0a5c2a485dea08301042a1827d04a6105c10b82190cae009403e80fd05fd40fe3fd863b0b0a112a81ec5b70b76) (ReplayFast.packedGroup 6 0x85c89f82d71ccd4c660288fb0a61709449855317896e33c2937d26f01a54c560b0818b0d96008c05a531384aa01f2815c4c320554c4622285baa61f19742585151a2a2025a986c099089e1d2a7d7c54d1f5d4c2e17c8216a613444489252f9872e057c1a54ffb9db23fea073c2a90b024be479885e105ce0ba479b80e707860cb4710530780924252982c0e906294c0e1cb8119073d4c0635a912aa5ff0b9c174832d04b9044609e8110a5fb145c0e9529988a64a621d3c6e5074d481613b9204a30f00ec8c3476582761d923b0c13b0ec1045604681149f6702347d9466d9d5e19b2405c45110150c7637b831c8fc700c43f14e2984ea38a22e6c5ef0b993ba60448ee8a43b182490e52839cc24a0a8f8c03123e12a8e1a68aa29c3f09bc70f408784ee021a97dc61f1f094be61549126a5c714bc9714fc1876a3f02907c03f241d459e22a9166a313144c8c452f7808a1042580c32916014bd63238eca92ef25d449886f712ed4bce1f382eca5e312fc22552ef80be10cc71d52ed897e058427952eb8f8e4ba628491a0a5cf1afc96752e588664a92971c6810b1521ae43585dca51b00fc94652e188663cb296fc5251c394b762fd845ea5b703c406552d988623b5a96bc4351dad4b562878468a5a712f485552d1889a47aa967c4bf02ce13d27dcc15f067e06340944803900601fc7dc80809007017402d8e2d1006021275cc28b1cad391e02b84551d72391a71dc03f1c75498e927883f24c54b363e392cb88a2458a964c54d12d1490e2849242a58f0a3c54452c5807a017c21991dca58713742254f579eae1d12846c165097e023c050801d21194b0614485baa57f3b8439f875f217941c609a9070a57b2244252894ea577192433152b9801a07ca95bc48709b63cea95ac44f0bda117a864c29721914ace2a68938a563185c23652af8bbe178c1e185890dad4ab607f887ea1ff43fc3a247cb8fba1f2a955d1ff2553436c3b4510d89f645240ab848522194a9e217846ca54b187423652a3808210c420852a1848a00d49104347824e0d1a94fc03120c94a7622890e0a537012c3a8c7511c894a6604580570f354a5e2398492a52b01647808041086a11ac0e0807ea52715f42f48598a37717ec3ec50238c2e10d42364fc1837e46ea1bec37d20451eb60348fc08d330384080466d8db21e4c1db839a874f19b434c83a68d3719bc34d43d3858e1bfc6c3431d863a18fc1aa866f07a61a663d68698a523024c1a18349061218bc334528f8e2e0cc4720528d84a60862945c6450cc549c60499270a51319bc19e528787720d2a942c3b90bc14a0e014801b1d2a2a1410d4fdd9fba3e9a3bac77503ed4a0635b84f2a1130c4c15b406f8062012c844806e95531844554527f864e19541058300a4ef192c93f4113a4ee044a0d4c1a11d4e06a293fc32b0cd1410e22a9042a4fb1b5c2ee527b8c2e44da93cc72f0efe0a7a93bc439015549d632b8e9ca4e7186c35a85b8a4e30ee41a1526fa0ae0272936c6bf0b7120d641a802c9e9b0cbc0e28f4ca4d717dc23252698c9227ca933c0571d733ae47d8526594162a140424387870e0fea931c1510135498601e92109ecb09947b2525f82de492a92ec165013d496e135815b0135415601c9054a43b114402582472439496604c87430f8e46da35ec6bd0c75495e09b80969e7f1d1466c8f3e956f013455b4a9981122a6292ac9f303ad494e13291f4a4a33f0c14e87848ea343fc3a847858f0a0b22925c0432495493e2818460a49b010c1428e56a4970a1404f524999b21f247865247a1b6119290fc051243e1f62922c32905f93d5e66c8f56a47b142491e524381ea06ca78ac2a91e29490602b8fb0895f12142574f539ea6135291fc2a9226948f688884648307014c0c180aaa477192c43950fda1fa01b291cc17b01de074291bc04b1ee13d7e00c8f5ea46b00941ff8428a0d300d4834523388a647aa7d7c4531f5e47aa918c433245f017c214522d88ce2572915c5250aad48a603892279e96032a912c65d1279488e7f58070a4431144025845f243f436c037521d88be436c7794f838fb2436c7c1521b8fb2417e82f87c8a433006472b4e4380a2390c7f58fb0a42f396c04d4ef587ce3bd290ac16904fe027a909c0c1031204aa908c169013d483e12681db042948362a0853b0c75482e8a89148a41306f43dd520787d60f9c313441580821052902c6970afa3b92901c3290205480622785ed08c147fe3048464a3fb142407c9102a3f7113c22f51f98b023bdc225504380ae38bc3d89043015947de14580a4a3eb0f241664f5980b23d6478051f3896e04ec08951f1829e02728f7c42f081d47b622285a309e947ae028841ca3d309bc04c51e78a7214fc3fd84eea3cb10ec13a8598a3c703a424a51e183161eea8efc42f0821477603f842701c23b6a7f7c4d51fde1f828edc0c308fd4766327848aa37f142407c91bf08c9475e35a85bca3ab0f8412882ec89a7134c04d51d38c1239728e8c031220541d60339074a39f00dc04b883f0fb14736025901c88c7141c2314d2f82aa052469751cb808a105a55bc04f0e652ac655b84ab156147262858d3aa38f117413190d6a38b3c4c3e5c7cb08b9470e4218096a383012c7c3497f85e625fa8dfd0db00e546f60328426a3770cbc1fc51b986220c2408248ad916a))) (q (q (ReplayFast.packedGroup 6 0x34fe94a80dd1f52094c01f8f1527ea510c2a684591a76401413e854320f2086493b8ff107fe508469f5447a0964ff2a21d30925294fd668d8ed5252b36947acd2951eb146be3bd8598a02b3c546db40dd9e2a03746db4ed19dba1d0c3e391ae8fdf282c59540dd80b2399c02c80dd265e0a847168041202a0c347fd40dd81ba4fd48b08d4f01ba1ffc6a38ed127e903767ac93f501ba45843f787ff1b391fbe9fa80dd15121ffc1318d150a6e17a42be94430a1216643f7931ca87f0ffc0f0903b085903769fa8ed10a9a10648b080dd0be6369aa1ec5270b1618bc2a34ed18bd2153420c80dd951200f402c8f1501223b4405d943f01ba01f416e89689da32a241318f1505421574a1e40dd9f8a00f476880dd06160c240cc90c1022e00b40f086390c6214a42458416a7eb3d6460e93f528864c243ff8d14a88b20fc89254438ffe365a9fad3f51b4934fe28f8d3f0cba141c5955441894a22529fac5f327ea346aa1fc2610aba01f41858ed0a87b25a416988ee9eb3010421a8f58a61b00dc986543b8c6e1b0aa0ec537283950e601d814b286f0bcc065543581c21262a01c2f303ed46b63a19402a22344448d6477582aa0bcc3ba809ca8671fbc9d954318a9a19742f88b408eef1d6c3bb542fa4fe0e5a671c13d19c54f7e0c593de90db18cc436542d87e6144c0eb542185025082a15c7fd0b914f96140861b27c950a606e8198822302fc0885427829250962f991ce9af317cc3028d78a84704c4095815f0689508630d93f6a83f1afc9d1541d84ea1fa62be85e90fd11af635b93a28d571aac35e541b9b3a09d46a3540b8d862a7e318858a810f021c54f4c659d4a0732586d40b18ca053c64b4a7994f62c4c586856914f12dc60aa813d16e15066283930e953f2a7c6c8541789fa4c3aa0ad3391dd5504e9dc8102a67309441258314a3e7063419f9338900b05fc40291f2a823017c219842694530bcc514422fa28208bc18a540f974609c45c6540d86160c2415b5329a6522f32a05c15102b63182a04c28123ad501e22284f4a80b113c65854038f8e46b2a00cf69012d4fee22893faa7ff1a4426c53fd8d7e16ea9fdcb19219343244ef51ed8d7e47b29fcc3b70bc10676097812b07760672975c74325d54fde1f482eca7eb05248e753f382f643129f8c27717454fbe09780c30c754fb613a8d04a7d7336483253e984f2059c81c86caa7cf1ec43a04ed5a2224ad20d1c4510f8e1f143e487431c5e33647d38ed503463eaa9f2c3e905d14f8e34783cd06e14f863668f250dd61bc44ae53df82be0732801d003227227bc31786daa7bb131422553db87e6187c17453d98bd23eba9d4d3a901394d76347935ca61709e498553d78ffa1f3495a4eeb87ce3baa215c05f08554f5631b86c0a7a7257c0e4892ea7a317ec8bd53cf8afa17ac2cb53cd8a2213ca9e5c1551b1543f602590fc89a311042684eed8bd615f477653c98bfe4eea9e3c27718f93bb63478eeca6bb17ac9ae53c5852e0b8a9e1c7c7278306bc9da53ab87ce4eaa9dfc41f0f5d4ef602f8e3aa777114486b53b983ae03740e953b78c3e4ec29dac57d0bda166a9d9c57d0bda16629d8c51508e14ebe0b081d6a75b38b47e353ab84f20bb2902c15b24094ea609981d2a74f0c2c08153a58a1e45ca9d1c4bf02ce13ca9d0c13d012d4c362f6930c83230164989803f03214e7e09b81b2a0a301649899050a673058499c4ee582ae1a34772539d83ba00b29cdc2f906294e66118855ca72f12fc0985395801610729c9c2f90671396e72d91e8a70b113c9c2539182da13da9c7c2671acd4e361928314a717099c6a7428580860a129c4c06508524e1e89a823122c94e0e9c18fa4819b03dc0a080cca70b15f42e54ee79dce167a9c1c01922a9437e2f6844f21bd48463f7845a850b0a149085381816e0ab41928ffaa6ff09b434b859ea6fb1a5c0a384d4a6f7062c8ab53798caa0bfa9bbcff105fe194427b4191812244d43dd81911db24dd68a0823126e721dc2165313807e03f49894f2f87660fda09cc13901e20bcc79753718d2e1daa9b7c33f06294db639083faa6d70f2499dc0f526754da61db86d8a6cf1a041a453658aaa10b29b1c60304da47d250ec1dd0a6106b60d68a1ca6c304e40db50878092421a9acc08d26b14d7e27d8464a6bb15f42cd535b84da1a5c7dec1531f790e361c6821aa6b312dc8b750bf862242fa9abc0c100594d562818dd2a6a705bc1474ef98be64b220f2c45f1df20b2200bc1e5002d4d46189830b02014d3e1878198a69b09541268314a697037418a412381c6048a9a4c3b905614d1e1e083b30e492a6e1368a9aa68b21dc0164fdb826a3f6a9a1c29722691dae0db876b09b11e963d287f6a6830044069533f818204c299ec163051d4cee0a581b6a67312fc09651658f76459489a41238776048c0cc5337854a3cdc1da82e8997704f40a48157197540e600e903892c7258c4b293358aca259a999c3e7073d4cc622285b8a64f018c7cc4cf980ca1eec0c78f9899cb33940a1815b19f1339667281451bc147b62de91ed0b7534ae0ab81551a5535469938d50a65f0a940c880baa65b12dc5ba532b889e3822994c50117a94c9e1388d92a64b05546c640e78c22039a991c2810d7e16f286bd0d708bd4c86140926ca63f16d422284eea63b113c2f9845aa637) (ReplayFast.packedGroup 6 0xaba7ebc01d1fad4e2e137938aa94b197458954a384de35f27d6d2411f5a52862f4854d0afa114c2e5438d871a0862a4fc01d00460202a4ec1ed0dc635daa4dc3bf231d007e012801f010152660ab941c9adf099c1378d6ea92f518c158549587660efc0ea4afd92ee2be657e8af7168e2be257ec6e70dde1b8457e4b478dfe1bac5a34af98dce1b7c57c4b478dee2d1a3c2c6df0dd22bc2056c785015945163dc873f1f0d40ee8de8065085211b43dd8e6701d240ec8a254938bb608c488d501fa5b210c402f90d128f13afe01b901f1d7e4e8274dc1491d363b7282cc16520b1413e359904ea92314cc8e54fbf85523efaa47c0411dae104432985270a8d5236000814d00163d0aa45c093089552261459196a57f121495f48058ec638bc4025487a1e6112aa42c05f08524b7c0405483803201a47318412a90315f42f78a9aa8ff0124798547d8c2e4a9a9adc5030c06493c3e38f11035e4d6aa3dc28b230b1ad48c25479a5b23f4c95154778c1e11baa3ac44f22c551ce018809ca8e3058c925452d80b202ea116c22d0a5a156aa37c17f218944ce32490b2834f069c899546d8cc619ac318830b0ab151a62a192d695ff51a457f8aef0dde2cd2a35c2711af52bfe376870315fd51a637f86fd0dce2bca5f4cc2b02822fa2a33d3e112c151962c18530a74f0c4c9d34fe581c6045c7f254639cce0efc05a54618a86011c10c545f8d664612968c145012d039623d80e501890b0e46a88c70586230288fd11f25a14ef621893bc887717ec01c82751c5210ec86b545d80ca10a24efc45113bd4e4635f9390a8b7091c910545982d247daa2bc2f31229515648d891306b6257aa29c15d20b9514611f82c8a89f15942b888d2a89b0adc17154498b5e23528acc28122b1510e28084d8a8071ad4146480b8f8e1f143a18e2f10154d76897800127754d163048eeea5d7150c146492f80661824123921e9223244448c835b125d490e166836506aa2afa919c44109ad47f601d94028f2f09fc0ba458f9e2211440458503027612dc92787970b1e13528e1c1352485449e9758edc8ed309143b450f7848a21fa85ec14901e23e9c3a28cd90b91342e2268d0aa16310dc445509181e221f282fc2a90b02449a824c0372385210e4218fa69f371134028905f21c13dc601991fc9bf303d44424ab78516027a383d0490d7216f2338c6690f5d003e0328091001d17261228072801f46f491a934480130024007916e897319743834483a16201ca0dac1531f35013e13b935c809b01346fc89c71daa305a026c0dd009a37e476a8b4e809b37e476a85092122053461e8df90a121eec90087c919b21f14048804d1ee2112c004800f096645ba026c0650b1a16fc026842d01d2125431b90f6809b142490087c919b203c403987cf0ede05ec0da83190f8a3dc4004800f22de013402784c7212204d40a5844f0bda15f43e687fd0f7e0ae42a493850b920e8c3388ab70e5e1ea425c83d109065062848d2010f9e1dbc07890909bf348cc4e38d97217a03c406e80ff0a32224427f8df8a17b42f460c542b9d0613d288dc52b0ab142f607881491dba1d1c78987450eb233643a48ed3006642f424090910afa13e42f48e29223635aaa13c58b0895424684881b2a6ef14cc8654e559caa1362603c26124560ffc10c49d3a8561eda4e3c9c7180e274c54482831a39274e60380dd16fa15d44e98d05180f271c60390a9284d301e06e89c7180e274ca219449289a114c5d48a8904c609fc9bb8ba2a89b457c5d1853704e6512e9d98ed30f9a4492a24d44301ba2e32a21c5ed2435509e54480dd05062eb29fad0091b5d4f0e13f8a88a6ef17b428186972786116a90dc0512435301e06e8ba71a2e274c01980f1202a35224ebc3ef05d9274e3e989c7938e274c60c49d586524dda4e9c9c701ba2e9c8428d17138f271c20c85bf01ba301c2a685f31f2e03fc21b850901ea274c4eb89d904c248ac310871b134e27542b789da980f301c06e91231695446e7d08047082e14cc29e85970ff6446a603d427180d4f8e281920aa79f10647cb51058d0e1362685c0312209301e89193ce96f71acc98f41e983d21cb24e3c0dd138e2dec6858b95210a301a5bdc45301ba448c5bd91111699271e84b89c6a5a712ec96951ad9f0e436c95a47a582960bcc139868f0f49271e91989c723594a5619a825ca35b03748d68b4b221a2e128d6d2950832037407f91ad16aa140c07a84370be6274c4ec861b0a4146b62298039029246b24e3d23327c603745a59295083216fc07f80f5138e0a0435f84370a9a275c91585570b0616ea4e3c0dd169603d407f929508322d441798437138d4f8e9199427279f03745be51ada35a025a94ad29501ba2d3a94ac45301ba4a548888b88a52b00e422985ed04ea435a4e3c9c7060614fc32b840ea46703745d35097806a425a911c61f08dd1e6e02884530f35425e1228e42960b00d458250798d1a4f3a2bac54d0bd2091429b8575246540a613f816301494056028824524463ec23d2d3e30f4a167a760cfb11d8216627d4c1591f371a5c26c4f158a4e162a69fc65106052c1610f82752051037606e9014832317ec91e40dd9a7e03747d480fb03220164989932f04a600fc78a8e2d1f360a840ed922b0aae3bac5824d3f81ba1f4c60e80dd212e10c469f94431a29)) (q (ReplayFast.packedGroup 6 0x43431590ce86c30ca40868361099618f6080862b87b238b2265c361021a419c1ec938c86c30ca41b084c9821a0f9c08043f1899613221b0d20307e204341c083611602076c01f821886c304341c2838106c213c62c085ba899f050409e8c4286c304341c283810b7a0ca4187838306c2285c08091ed0b7a06fc90394e708d610cca1a88ad0996329c6e98de91c8e3822266c1572292415c06a43f1821a0e141c085bd0452480c03d8a17127a466c49b436183961c841fe410d86520fc40869245049a040a19ec8351076129c418410d9d5a0ca4829810d067a5364490832909e20fc418783f503965364253891a867b043419484f107e20c3c1fa81cb11560fdc36e81bf067a133c32083610cde1a6c406879d05fe19541d584cd094e29742b78a62899b13c419483f1061e0fd40df88bc87570eac767433d865213c41f8830f07ea072c4af8be9021b3fc44a6832909e20fc418783f503963fc44a288ab065213c41f8830f07ee1b741fa81bf29b23fc4266862b14c22b6c1d5810d06c219bc19e87a110260bfc31e869a8c5722ac266832909e20fc418783f70dba0fd40df94d91fe218fc315856f05fe18cc32a89e28d370d8434d462b94b629ac1d5810d06c219bc315869a915748ec27883f106520c3c1fa81c503963fc445588ae9433286450f8a4a9433290450c8561143529062b4856f149122ae52088aa93ab35ec7bd8d9087e327542788ff107e20fec0e581c511563a548d94a41894e22d2371c6f50dc6295a4b1c96314810fc619483f1020129560e5936c93ab0ca452a8133271a0ed4a6c8ff11d5a27542658a77025200740508d8f02aa30f253bc13313aa4914a198a4c899704cc53b84ca9ed705546bd4ce382aa325a5f4c4a712e52cee1da819894b30ca452a4a5380d24d92428c873109f1bcc36f8a52909b2134428849d109d29560e5810094a3076c10c4a4d9ed629340ab8ce2949b3dac5f44a178e3a3a52439ca5114aa1b9c52c44f1a4ee0ca49bc8872833713dc0cd84bd09e1258e50b8569147d21ce1948103065221cc16f9245251a076c9c683db020121ce59d924512c60b9c5268211231621ca59dc87312c60b6459d93970ae2513e2b48968a72f513c46a4b3b876608c49c64b078ace25aa082c1cb020921ce52688730caa259a4b1d24504a6419c922820b05c2293419483db1c42258a54ac179272e05c2547c93d0ade2322526c533248a3fc47a44a1f949a158c50f4a8d951a2a5459e8a8f167529de26784cd128929d653b8a750ace2c1a53aca7514ef157c2b68a76a9d30ec41a254e780c602d2a6cc32907620bfc31783448993132c45784c91155132e45b894d0996257a24bc41f092d03360198485019950ce02180a0a2171f643da8800834700c40d15001885e477c274846a9f6300c48854e3380ae3ec42f990008c8b160405b82a920be3a4479b85e11c6616d22c7c6631cc219142da40a78b02059425f82830c22029c83685b8802711440bf87650156004c3a78e2f0f8a163aa14c67b0da94f763078468a2730bcc00250e59f762c7c31d865704391f2e0488e4c89331f2c26c41f98a06439487041f18f7602d40308498800b07e400281f09c7b38f46ab8247172d38f611f8245176d341e29b8d06967312dc046879a95e318bc71e41e18a520782566cacd069e2bc2549c6390c6a1312504c71f0a3514be0f086390c6a14bc9ee49f1941227a424e89f0952344e41754a8f8ace2a42546ca8d16722a3c2b08a92967315bc2b48b38951b15c42b2856b1519108e43b802d084603ac24c53eb8c3e19aa3b6c13b0ec205fc00181b30eda41922d1c5a3089546e62f085dd0462156a8b7d1b92851437e8b790dea4cf0ed41fb50018f6a45ea745c0bf096e00cca6c4ac1a4ce51ba51ad4332401289e0a692be8d3f1534500469d80664fac3ed42ab85563cca315cb2706790f5e34e862b0d3d0f56193831486df0f04800430587ae0c141ea436b86de0d5c1b6836b14690dbe7458a2706de2b02745c35f06ba28ca55dc36d06be2aea5a3ce8b1a852bee1a8836906c62b0257bcaff15f22bdc5a38afa982b021c60a54e586160c4c08254e380be10c40208fe301023a1496f842aa9c314e481f54df808210c402f8082a99b091c11f8b9095472a8ca664af98d9a2be23c2c6eb0f09069e18d81a6a8d7099ca3553a1806e4e82978c09325e1475613c91d493c317ec4f0431d87420c722e6c4570b99532e29d94caa813186ca04508b8126422a914c0332451537633d844aa9b703d42585015806a4052885cf69221553662428f5b213203327adc4fb1eb5535e13d901ea9ab05747e254d39f8a534609992bea3ff1d0c3e391fea20700cc27d80f72205533e05b82ad1ff54e162f69384a59b1d0c96654cd9c3e3642402c7c7100a1f12a5fc247297d532e0ee855128c9532630d86b32662413aa63c23d237d531622f90db1f55530e01890d6a98303dc44051139e6202dc88954bf8c1246fa95fc03309f603dc95f45478c72151aa5ec2890b6d52ee13481f2a97311c42d78e68a96f21ac15754b58bba21ac77b51738a2a45caa59c5f51ddf0a7477754b18c7218c424554af8cba15345875145a28a4c627bcc74d1ef152b62178f2ca187115c86154ab89d24bdaa54c0670182109c07486ca9d0710945858e82a71f09bc9c754a78612) (ReplayFast.packedGroup 6 0xcb416c85e4a9ef1aac96754f58bee435a75ec0311d7953ce0a7874aa9e30d3c6ca54ef8f92336491b536d8a064db2a76c805249d07be00881ee8e9b091c3a64ec9852e5282107c1690141044e008800d1c5638bc08941ff83fe083c0164a33861a3b22517ca31145e1bcc51954eb88ee122aa70c743233d536604984bf1c9950ee319943a9eb712dc0a08f5a97cb16045f253ff8a024ffa99fc6191e39044e0bf81128313062499f506d8c0a361a615c133149a130483644ad895a052c61554c5a7163a442ee514ba2961ecaa55cd9504d6361aa4dc3ff1cc6086a773d2f71cd212042998ee709ad396e2f7826f015a0a740008e5a9f9b06bc78885010d1a13447e6470f865a0b843874e89878a179c16382c2895b34ac615815917f512a674484a9095a2acaa48c255007e021400f8329042930aea488149029a30aaa48cd2b17ed4d5e049805b26ad1cce218855a8df30ed41d98f36874b035c1d2873287a31be416383d0a89f0c5c0f682f6a88352c47e9542b89da29ca9f6c37b02313c860e28f20a72f0cb416d83f48e971d2c04d507da0fa02ea9c5c5dd046217829c2c5430b6d467e01c919ea6f308b4016536d88a2201423044f786c213dc60f49d593aa2a8c1368c1286c313dc1b05365808210429a9c7fb0f954d2e14385bca687526c0e952d3850e511a95bc4bd0cee13d2940c513250149563249254a51b257c4ae86f71251498632e897712e61b9449650d1a546121c24492d900be10c425e90d10c7549462ea8724a48b180c13790d6a477398495d8416a473157474782331ccd274e2a689d3263147de9699310a3db1afc35b86229b8309bc6e04b3784ce435a59ad23901552bce59a8b370dee2bca8f4c611225946ce3fd8f44827b04f4669519b9e62313a8cac397153a35ea31ec6bf0c79462e20c854d24562d028c0c325065a086a867c4410b2d419e11e80350e993c1e33b8f06a0af0c3c184825ea0a74dec0c58023017540ee2c0860f0b1d027e141809ea06b00641698e669ef710bc81d4f55a6720baa524c57d149138fe1378e3f0fda1fdc7178f171c8a00048f44f47a96635ea767d0c521d646ea760c63f17e5295e08391ca948f091c4604a3d948e28ec51e86e9146d291e5238a570de22912523c6eb0e02291a6b7c6131f0934e62fa824724a132eea3181989813121ca704be980d215542144be58c1e17825a3cf5508b52c9e954845e9643091c9544b1b8c9e2b6e23a848a8e9b012c58c874d1c89040606d8100951705548244a779f16117a537c04b235929ae1f4872294d317ec9504a6389d2138c2768f4694c3160430893208f2f2a243cb8fc494bb15f42f48ec094b709d477d4a5989124ada525d2d70a4a51e2524c5e91c5129060cc83c30bc61784295855a8c8b187472582a9226a191250fc2451a1d286e742842c8f1b0e943c682f68ccb0cc43324a17876e3bda0d6c1ad135d190e1df934a85ef190c1b282f6903b0e4474c464b8c9640d208cc119103927de325832b060103ae075918093c711cc8ca411d88ee04740624227844e081a4edd05b0a86401487984ed258125462409490929b2a249a98fc4928f05bc8fb493f886611a23b0c0bf0ec1248e58d84a51641134e13a84d2924315249c240cd817e033248ec0f105e6221248dc04b10b9245e4b5944112a124362ad8a8c91ff0ac479b48e794de2a2c37286f70df62cd246dc90112121ba448648d3853a23fa056c29d08ae02b245ec7c723f522ee1798a68915b10bc73448ab8a664b5a454d3431cb920d646b88d30ac22342418d05d1e4e10d4a5548138b5e2a22406c9db0f43119c4fb46f581ee1322315c03721b10cf648b834f1245084e0b48fc4821b25744af86df12c101e690180790652433c746821324fe043419e862b080e11ee02e8080867b043403c880d14b2433c1948e8d0406084c19e927f07b211ec7c8808088f701d437a894b128a00b4250847b12851bd637a895d106a127423d894e8deb126c2538955005a11ee23d8e1a867b49fc01380210102101c19e469ba89e25b22cac1570b2919be09e81491971190636f88da8c7b501c93644cb8dc2295a16cc3b305b20ff21f8cc1b1b02099c6a543ab99762f9203cd203021a0e0403c8b01065218f41c1c03f0c8101e61948101021a0e0c1c281cb07e201e21b0cb4704d2300203cc10d07ce0d841d584cb00f2306c142866e80f3043403c838111c90d862658361021a433c0e58383070a0fc46d7466f9b0209a46a544cd806e133231fd3ed1a390eae52c83aa8a5b0ed41d9852c8b2b052468c43ab901a04341c087a1021a0e0c1c283f1101a01e42658361021a0e0c1c28935115224fc1d581bf0c7e165441889668c7f132c1b081491a710eae1b9834d075616546d743ab92ce247445d86f50c7e19bc1d58b270d352036325810d0652203203cc10d065201e4325880d90261992264c451298901e603c8a59101a132c6c08329099120c62538946901b04341c1838507e101e61948103021a433c1ec838100f601e44068a51271920360868381219e49840e584cb06c20e0c1c287a107e235bc406481387d60402406cc3f04d230223d0c8eb11e6129c4734449889200b23cec4bf09760312390c4792855132e52c84ca89ef4e2c5a344cba40604341c1838509ee2c041c0803f099619061268a508997)))) (q (q (q (ReplayFast.packedGroup 6 0x51c46c7475fa8a60342124c24923761f1c7888d1b035e556c079956128e23e6c5d1424981e61f4cab09383175617ec497911f0066487c2b1824918f503ce6d681f501e6346c068844d21c21d8c8148d1b1a9a1d7c6c747639a361f346a6878b008a1d8c6ec875f156e35ea3b1c0451a36182411f9253267a2adc6c741f581e636b48dd87c7035e3c4468d80d12ab63f140b18d8e81e75354068c0f301a251243b18b770f4607d462889c7199201448d68cd4938f271c68d4cc99dfa00648cd4c518f461d8c0688b77289207d45b680dd189d07d62c68c511cee346c4e3954916dd034606880f38fa64d82068d4490f4603442fd921b29fd034602b94490ec62ddc3d180f31cee346c8dd85fb22421f1c3e687c5221646c466487570ee61cc42a780d081e7015ca24876316ee1e8c2df90071a3646ec2fd87c70f9a1f1488591b10eae1dcc398854f198a0346717803b0a6e49e407982f1048607d42bc8011093a03423b1d33b220e1d8a4e3c5fb24351d8e3d1936122be4d84875933b28921f4c8dd87c70eae1d8c06e80bf18d6553463e4763834246ec3e38763035e11645b08fdb138e2eba7edca7d1e6205ec00c8fdb1cae2e3422082631c4943ae875933aa9ff39dc68d54499b6a40249b0cb771b054ceea7f8d1a96ef2ddc30194ff1a361e8c9b0925f26754d863d1954b16ef2ddca7f94bf1a354716a248a8896ef53fc68d87a316ee497c0518d911fa318248e24b779fa253fc68d87a30c124d845bb8cc7047e3c343e6878b24a63644ab3c16f20b94d86a7f8609008a346c3d194892677363c8e2c50926753f46a7f8d1b0f463f44051925f1b22113407a8509238a4d827e8c2b90f462534a7f87a31a3604d405f804529122eac7f982631b1e18246a68f0d047e0bcc7e854ff9cee1e8a803cf2316d93f862c68b6585724b1a3d1d5611b590dc6a7f8b64819702fc3ab87630f46032c7f0837101de401aab2c159257d5586ab08cd2aac7140c68d46558caa472aab0c44d2a4f549c8b1555f86120bf2aaed52708bd4b1e10992c6aab7140c2fd90ceaab318346c34fd99c9e35c27e6c60911a93d460d78fd91ea23f32268c69709a22a6aaabc4fb17515556284936aa19f3c144a881b49e0b1a5c8678f04aaa7143462455518b0240427a5cf4b0271553e2848a34a1d743ac974554d81ea50e2aa5c58d05722532aa4c0dd1299551e3ab9438a8df346c22c80ff01f242c2875d0eb28dd4cee1e4933b08c955161e78d87079a35eaaa1c7370eae033aaa0c52d272d54fe2868d76aa7b4d5c18a4fbd8d2e140c92787c71e2206bc7de475f829a1d7aa9dc7c70f9e3c443ab876f09b2033c1b281b68ebf0bcc3af51fd802247f2770c1631f891d7e281848501ea3b843af80cea67b0ae47e2933d15113c1634b8f04a6c30f249b04ecf85063b3a99dc7cf0ede4ceaa9cc2f3090a03d406743cf87920f3a86ac08d21a954de2288814aa6b13ec90555338082094ca9853f784f24fdaa98c27d200a150c24390f30b761a9c8b5552f8bfe54ba69fc8b71a7e228aa97c50122a154b633b84c4aa5742ac8085529878653722dbc28d0b6d38962fd8e24a35f14dc52e512f852e179c8974fd19fa21f1a21fd4b1082d005600a843f235e07caa93c7c71eb73c447ad54fb8a6e08fca7d55258d060d227e8c7570ee63f42a91cfa10122104c208853d236554863ed8759019d545613a827317ed3b3e90c8f30864309fc8cb424993c23b3c1d6911f0a9e014489087d90f9233643e687312a2a0a7c124877f00e60c842bc551f886e4bdaa89c3b70e1a44aa910c4bb090e476a908c1551f4d2fd62a185bc899344345fa424180a23e2c3ec42398d2e166c78492108157012c22880352442132422f912f047209043e28e2f0156035ca89551d8be64a82a7dc59f000a0d941665307a60e40c2a21cf1128854d062fd86f4a2d7086410b81dd0cae18ea7eac65729f508a61148e909ec313e430d86b30a7214fc3fd84ef090e42ac87985b904c613cc09985090136346c3a187c707e61c9c36891251b6d2ba63ac934095c73f5476b4ae18ca63d823b2d41124624b5c9b292df1d0a537a22ac4b70ff10f46905843922d503565748ae309422b82067c0d50006033a1d1c05708aa1d94001906e86b30d6c1ac88b686330e8c18c83d0a9bb3bdca6e86d6a36311348d8496592ca15bc4b6551b833241f2a8cc23f1739545e96b944126c949e622a8183218a38dc0c29278a4a3494439555158bf63b3c885918301b2544aa41c1af252524860329135052e24842164425885e109ca418424aa270eb493c5511848e09146ac550f87d61caaa86c12b027936fe0188dbf28e5542e11285deaa1354246ea85f51c1954262fe85e91bad1e261868788956f058c55b4ea187263a826a8cd511841541e6bf829d19015416186831304bd540e18c83a106aa0f423bac03b0ee9044e09b8112a50305b49405273850249caa80c05f084d53fe06e8ba2820b0cbc0824abb86d22aea745c1411d153bb601b8eeca6cb10d49b251e388f2478a3bac2710ee93b9601b8ee4a9af0a0ca6b54b9a9722a227a1c14d1e854b6e01992da809b06840264eed84ee3bb209cc0350271461e132918686e70ec4192837307ed53f61bd8808a9f70c9c18053f987664fe2a7cc3b3055d39b61858e6c85ef0c5c17b470f8e1e) (ReplayFast.packedGroup 6 0x3749e347d981b2088c12982790fb2015c40b82490292034240bcd1b25e644bc40ac2531dd51f6606c8223049206ac06891bb0f9a1ff413c80dd04a6052468d92f31dd60a5ca508c8902ae04f42e992f11905088e1118d82849306ac12487430eff1f1c8dd4249a1260342111c1ab049203420d5c2230efe06ac2df84590c4a37640d580d9007e16fc06880d9089a10648908ef90002301c13194f48eff036422c8419102a1dfc40a81ab0b7e034406c84590a86205c3ec8155029204f46bd8d1b20b6189c719481781a200dc06c90050a8606ac2df844d08b253d413190f32079205640a80d102ae36b240ac1ab0fb3509406841ab8356088e1118db489334434068422384460364129827d0a863d7c1c19039007e03440a48d1b208201f47168fb90279088e06c827d04a603446718d1b20822c3497941ab9b6a06ac11184991bb620543ec80d102aa364a3ecc7d901a1205654580d8893306ac11184988fb318248e7449981a244346d8422381b2150c06888150fb21e641118d7b1b0e055424c80d0844703642a1879904451f6640a80d1102e35ec3ec815b1ba51f6640a88171af636042c080d901a21f642f3938504c64b3404d47d98b020364802848101a211343ec874b0f8e098c788938527fe556240bc81501b24014083881701a2055c99248178b020364802854301a21134872864f0d8a183480348158b0203642a1803f050e2efc9c288170bce1f643e28e2f218a05ec06c900501a2122c23a8477102a04cca864815a39e03420d5c0d901a206ac5458b771ed6113406c80d10356150c40a8a8b21b200dc30490d696ef113406c80d10356150c40a8a8b1bb643647ed4a8b8f063e842a192d2902b034406c844d0b021e645df82231b0e35ec2838a8a8447034411181551b1d088e30480d1089a088c0688d95093318148e741ab81a206ac5bb80d9200a12042a180d1089a33946bd90491a364144647881502b613ec3438498a09335ec284814f209133962c080d901a20a1c9c285e70fb21f1c3a190eb20a2443464741ab81a211340d5906921b243d468d8fdb19ca454c655815b193143d67ed8151029e3782834c1ab01b2150c068828707063e0c8868caa9f070164768d4971ccd338e76880d0961b179c8e741ab81b2034422681ab161a41447c180d1221a338a7c1c0d90a8606ac22680d1102a1a1c2c0900509023e0c803d38504c63f6e304874a9f07034422685e70c1a1f643a587c720d2510ca5548158b02034422685b50b76179c1318814961b160480284810a86346c7ed8b0d21ca1a1c8038c970c123e0a7edc581200a150c01f87cb08ea3f6a872c5b50b76179c131874a9fb7052424588170c9e098c2da85e70e9506ae06c90370b020a1c2a18fdb200a4aec01f881708b21064245847508e643948c981aaa1e3145c76f854e835706ac72650e5850e51840148e4ca1c305543a550d984d6364a834c26b1b193e0e13594f29c671afc9a54d0b897e011c13c816727d21b2c096853d0056030c1a090e4954b16045524bbf850e4ff2552c6bf050e150c2dd4a1d886e24ea3ccc60d2aa118b67d08047082e287487843c78c5a0b341e3879894f71a446c84a75894a24f24d3c4b726f91e0e24390048eff54cc7cb477d803a46aa3b3c21d2a0a0f5239ec0d90e5f11649e7465f8c0a3c0a323c48529b5153e8c98a85257a2572191c5f3188d036606c80d0860b48ec7ce422384d61d2a06cc0d91a99079e2fd881482171d0c72c40d9889a03648348cd90f92458c06c82451f06113483487350f6247ac2b2854f19b21f2422e91470c0a01440448039080238bc39e87e3209a09c459b8d0b0922128c3238aa51c6e0eb4111877f0f061df439787670f52061c182810b03ce0c8a323c41901b210ec226904d048a41a439a8f830c0a33643e4845d08b201ac21b87b1228e47ac2a486470bce36d432f905f21c2320a32fd123209a09147c186051a16346c3f1813304c636c4a648e148c8f096c53d8a750c8e27cc25189a681b344346d69107233603642c086112642197c1388d8e8cbf00e422690d9108e18146dc862b8c223d84aa840d981b218aa2bcc61b223e49ca06cc0d90be636da121c6b30a2607a699890f50b7103660d0844d166e00e404484010fb2435c3e387cd0f8a09c43a187311c5e1ec404b8133177e015c7199183221643148b383ad01b2153c14f877f0f061cbc3b382430cbe061c2bc810b03d12efe13194c90fb21f3439891ad0cba07ac2a68bbf0d7e0f9c336933324ee49825dfcbbf01ba32628d6ccb301ba2f528cdc44d166e360a88fd0f30c79441e21d8db4a1d73b7468d50e184c609c47cd505b8a26507a803c15103f13f6e30691d69f371604a2f93211b292cde01c8609166d39568fb84f49baf056c6a54cc98d0e3952628c4bf250116de2c085b696ef44346eb4a9ba29a47ea4e3c6a10e451e8e34b92331dd11d8e32b848a8ebf06bc788869715360564919462b9da2346a124c60304de18aa068c0d1183907d621b952281e7091ca8c40d181e6428c06840f381e6028c0fa8daf01e61f4c124875f0ec6346c0799561014651c46c8844d0a0611743e7876f26d637623b1d4530f451d7e07987d3049203ccab0875f1a36028c7cd8bac8ebf057482d8d85125e2eb2124c2490ebe46ec3e38f111a3606bcaad956101e6)) (q (ReplayFast.packedGroup 6 0x237c470834f11c5177e13191f68b6f3f7c65d40e781ce36922aac74519b22c6220fd1e30895039e58d85df1aca177c60085df1f962e342ef80e7083e15543e585b70bce183443582631c7218aa435cefb0e861f1c43545b78f9612ec25e90ab0b0216da54cc2471f9921ae7818d768c5735641358d8e883f1604308862b04c6517c8f48ff70d721a9c29c90ab191e1fec24380270036104423f841f10d649f2315d23f00623bec3a187c718ea4eec8d086050c5635da2efcfcb0bbe2c6c54c8ba4991f160472690270a7e1fea54cc5df1532177c7e58c8f195a2ee48248b6a995b323c01c80e70bbe3f2c5308b6b281e114486b88470c0a18ac5ea4c8f81ce53642ef8fcb0f9648fc2598bb916ea4d1414b881b02f63afa5b6c60928b5177e2ef8c1c8cbf03dc8da45df8bbe039c58d865f16da327490e8dc696db2c6c3e58e17096633ac6e39055268a40cc3a08297009238ac81080ba8cbf177c01a80e7163629847ed8efb0e8a33645b68245163231fa2efc0e70bbe3f2c656858104b60914411844b097a12ec71382451df6356c647874308a214cc3e387990cbe32ca71cc6bf23ed356e122803521ae323c6ad904c8b6f16d435f85b6995b039c3e584bb097a177c2c08cad1c4f098ca3590ab27f932b607385df2a2240ba2efd23f0bbd323e71390308bbf29846c7919f0e8a336401a824516323212073c0e71a96039c8868c0a8aab356490e8c7481cf3f2c71c8ba91c72307401c80e70b020914647804b25422c6481885e70e6a098c71789df052e177c2aa83f11f964bfa647cc1d1c72039c7e59069048a096c8718c8f0c12414c46a860d0a0e32b2871cc1d1c72039c89a8297268a3602834d23f190538e68868c1c96a71d1c7898e3895333f2c5a740e781ce2c6c6cc40e79eee3f2c5a980e721c62c6c12290690a06346c6e38267268a2cdc81882970872012481680bb19d605ec0a28a98a0d3414c83440e7a1c60914073826328fe40c2871cb1b17492d4e58d8d991f962c6c8868b52a1b3012c7274b5396a62f7c8818c30997732ec05a50d3805214ba7e5cfcb20bd14362868df2a18b5514453506d88a23714a768cdaa0d32c6c6e34ab780822ada830cd471b1209946be505f9636366a7edcd471fb6305a23ec47d098a11e45295053a3fe4152826c60920d907be179815503dd412601c82670c124eea803c0371fc709ac9dd4fdb84e236227e3c30d09293e4696c92a30862017c213853915c3041c5704f779636305a12cc4311fc63edc5f48258952305dc526881e87bb0a9c36983dd15213dae31b80c49df34be49994ef39d4a0752574c3030cae14fc8d2477585e6467c3ba8ae90e893b2601d82f3230e1ddc0694e338cee3a6270bc4bf0f9507be0f780d29c1b05c440f4b6d8c220aa486687cb012216045b687990b6a537427083c3082e006405d4a3b8dfa28ea6adc5330f3133963cc8ce38a7615049a94c93a50621a2644d50510f12dde01c906e96db184415490cd0b021f2c82f86ab018208a47488ef706260c2c7df951a963701b46d24b0d9eee51ca583c2671a9124be189830b00ba03148a0447d898a14bc23e802c91a30c1c7f69004902f08fc5a647e38ce61c2c36247d9904620e4163882c8f0352dc2ef477f89821cbe35591cb23b216d2355c093215a112a34dc2451ab5126607f841981ee21fa1d6c69b0ae22c1a14fd4cd1af5092610d822d151907d6a6280c103ea42b40ba41ab8356472a120c8d511a215ac46b42218a5e00b423e80c481a303445d341f5a67e3bda0d5cb1b0b69035e1328d4881a3091c1228d5481830c3c748886a80db01b42fd824080db088414f80d1018211340fa80d700da117427c8fa701b2011c0d58459083210dc20984110a7a121c0aa813d1b221aac9d1422189320a7c6d741f583ea0304068829f210a346c12082490442055409e8d91097e4a0406091230c0a385a124c49901820924a8441f5875a126406081ab01a2036422c84190e5e421468d87e3027a07d43bf8caf0552414a0fac0471baa07d46494241848203023bfc499018209261248ca8875b24bc06043078b020a1c9c242238a2e0742110c22301830c1c3bf81ab0fb20c1c3c0822101a20eb406080d88eff1dfc8dd80d90f021dfc1d6822101a203060d587c70f8a1d0c71790c502f63b7440793a11a364fc45b6915723e6342c06093388eff03641d6906b03562eb2110c1ab16c21dfc18381ab04421f6695a8bd2844306ac3c083070efe1f1c3a182210f9a1ff40688037012e04f48298ec9175d1dfe0d58b61060e1dfc1d680d9060e06ac06887430fb24fc440747d9a0c2346c05b827921a51e0618391bb03562ea43e38743229203421d6c3ad0e861f1c8dd83ad0e861f1c0d5829f22ea2eea39ec5431c650eb618380d1101e06ac068826f17410c7e3ec8ba0860f06ac5d6829f83561cf2110d0eb01a1035e0688051089a1d043a287430f6233643e391eb1de6159c22f406d81a23bec01880510f8a1f247178cd91c6e4314779806d0576088406b83ad063e0c1c8918781053d1f661358ba28493034406c9123209a383413190e284471f8c06841ab8fb2015c124822301b206ac06885fb2376460c8d887c7052e15243a181491a36203c129803f04c60b8c1f683db1f8e3e4411a8e2c8fb3034411187d9035646ec3e38743101e) (ReplayFast.packedGroup 6 0xcf46ca41cf9b2a0e7445388b706d2227a092c0690b0216ec82b8e6f040a393419e812529ba3654113887524c106fe6c58d7b1b2a182c4b7896d0dee24aa033c0e711620f7c03486d10da6019c5058abd039e3d340df8a551ec60c441d880790e321df409441cf87be019c50581cf02ee024c3688e4d0242039c034806707be1b4c0e383731fe240121b9d0770dc619642ea8a1a839f019c03480e707be1b4436981cf2622085c81c864b151e2934095812f038220244bb839d1b1d073e033806901ce0f7c36886d3034216340e78a4d1416207c4e395251c99073e368806901ce0f7c36992fd0da2024c72680e700d2019c1ef86d3031a0d1c09281cf065241d40ff41cf80d2039c1ef86d10da6019c0e0889c80cf1b44034870d00ce16c487c40678e1a01a407383df0da21b4c0e7817703760dcc03386650c9240121b9d311042e40e41b9813080cf039c03483df0e1a073c0bb80931d8e393409084c1076a2b0c93a806723210ed61ef889c839f1c3403480e707be1b4436983b50a2e073a1dac06901ce0f7c36886d3076a070c1fb8325042e3a8c7268347113b363c76f94548e332934547470d80d2039c1ef86d10da6227438681770126160438c48b181262a4244ec06901ce0f7c36886d303ae0f7c28b46d387f612b40bc88a7113a22c440f95450da62af445b83651146192c53f4abd8b6238cc10b46d39af6091c5c046d18da20f7c50582408da31b441ef8e6b04811b4607383df0da21b4c0bb8adb0e161c3628b81d48e17160446f818b22564e2c75a85e08da70f7c368851703ad1b46256817915b90f7e1ef86a1a01e01a21efc70b0c1a039c2c083df0666415c46343df81ce18343858acd0b021a840df83df0f762b5c38689108d4301a4073860d0e162b342c094cb0d4205dc0e381b901261b443568abc8da318348bc872b0e4e192c36986d10efa508a350c06901ce18343858acd2996160456b8aed03a6237c3508ad5231d1a8630686a100d2532c3e58ad515df131423a900495db1c541204adb8b0216d2566c4ad02f222c46448adb11651c2e034900f0e151c6608d844a8c57243c315470b95ae1c2c0bb80930d5a160403494cb15791c2e5768ad70c1a039c2c0870b03ae073c386938b159a1782385caed15ae18342c0870b0e324e2c2f081cd01ce2b365668eb495db18340738581095a05e445888b315da415c46383350ad622d2576c60d15bb22cc4588adb8ada227256bc58122ed088e0738e6f0316088a56ac5810d5a1a8481581ab27dd2b3604886770b02112c03494cb11a21ab47299004958b40dc0344ac3812616040ff811f0895196604994cb0b02196455ed02b08952aee072802c953b20249428342915f39bc4128eb1115d23660e7926703ad190646c864111ad2a3e44e88b114ff15bc45a49c7914a22d445b831d114d259676f8964915f52ac6114785951e24da371c33d138d0d6645b86e3115d051e6ca814706b11b96579878516661b9457749c79b2a25de9f08976906f20dc41c856b1075259e4e390130e45243e4878357234d243e4878363123125964b28acd15b925964b2836506b62b524b2cabd06aa2b0a4a3c92b125a1b9c4984241848225942b8856d12cd24469c582af0bc10cf6488833d06aa0d9448748c7aa0a231c12f435991460d6445248df87860efc2f048c79c42542a0a3c8c7028e310a463c15b028633ea462c54300d1204e815812a8a1b00a410a43b795fe2cc459786eb15d9051e0a38bf082d701a413e816a873b05540ac8c4283db07b454e8abb158a0d5c56b41ed878a2bec54e416b8c220a9c86683b705d1039e835806881bf037c18483b11d1a0e7a06fc39d07360c9474640699b4a2c6c06f80691a8d029e21e8cc080d3039c034894701be3f2c58d8ba51f962c6c073806901be029c12d82451b8e18248e290ca814f05ac76780a70506346ca2f850d03da2e9206fc0e700d2251c7e588c5171a039c0348fcb1026231412d8d43048e037a462cfcb1756039c03489471f96039c034881304b6091406fc0e7011e39342c0806925e2204ca9284bb097a011485584170f3212245318a5909c21fec06f85b50aa251940128b031c36478c24a8a7f03a20c3479785e49027023c72685810c220a0c8f4945f204a1544a5a46fb8d7616ea338c683068901a60348d4c8a5f091c955447d80662db2210d2a908c908860788d3680d301a482f41ed993a43a467540699f96237c12d8069177208fc30488d50c1a4ca428b88ce83572024942834481bf0fec46288d9118e233c37d83551b2901a67e588df01ce01a4306824503da023c726825b01be019c28b8221098a1254317810703550886319847908ea06ae33189ec81bf039c0f6804500d2023c726822108f901a67e580e711be07b406f80450b02023c72681ab0a7e096c29780690f02108456d92f68a5f11f433e86770bba4e2c2f090a1055e108c18483b3084e19a420387230a2e2bdc6c3823d13d9037e073804500ca07b40478e4d08fa037c110c81314ad037e073808f1c9a07b4032804508fa19dc33e862f0b024e2c2da852f04420c3406f80eb299e46f420385190ce107b67e588df191e096c30680e7011e39342608a890b5e472c76f85170916195c0f64c8f81ce1604047877f1c9907b648988cf03da255a46fd00901cd21ae1e1912a8c57))) (q (q (ReplayFast.packedGroup 6 0x40dc2a183850a9e085a1b4c543008e3ab410b821d065a541482b907e860f41ac46883070c6a19cc736855b06d118462d88217070a2af22e8c6310c6a1b121fccb1b00ce0af41fc8a83118a01a42c090050ba21a9c27084e71b42199c31685d510be112a2e8c06907f2019c81b9005252e43c21fcc8c500ce0af4034858107f216c4a30822d0ba21a9c31645d180d20af41fc85b128c200a480288c5042e19442c0848b0a3b11d42254337807e3a547209077066e01f21fcc8c51636019c15e80690b020c1c6d094bd200a4aec327851d09da139c31583f91b1d147636285171dbe19cc1db450d8ec61df215ec2bd118a2b5a278c34306790f4e49b88c90ada24ea15ec06901460af403482d900ce16041e980590f9612f467185b51cce3a3c31643d380d20f4c1438067163616042a18d8f186605546f28ec321c90fe60aa8c1687eb370c645906d1a450af603488c500ce2c6c2c090050b6a4aec28b8edf1be6147408682bd25190c763be831c87a723142784141827a30c40a08bea86630cc46c443bd91e623d436f88f686630cc46be4369a9f2178a198c26b182d0c760948a4c85b3019c21b8ac4857b285c2e842bb89261eba157c82d107a0d9441441cfa62600fc822416baaa62ff2033c6a100d2019c15e816b055e532c2c082bb0c1a33943cc93f9039e0ef42a087fb07ea39341988839107615c441142bb80d2019c15e816b055e16041fd828724da0c742c082af07f62efc2a0828724da1afca6587fb0a1a393416c82ba863b28cc82b832d1c421c3a157c5810c2209f45308ff527f2517c2a083f904a214320b5c16b00ce536403494cb0b020c74306879928be1acc2a0828704120844157431d82d60af403380692996160418e8369204a20b4aa28d1a86d301a4033831d02d60af4a65858106d24b0433c94d91c9a20b4aa28cb91d6634b40a18e0c86d301a4a6585410ff6393441e882d2a8a34b41b2836910520844412431d80ce2a94034416b80ce536403494cb0b02184413e8a611fea2aa454e945f02d6150435390250dae198c75882ed104a3e6c105890e857b0c7403488c5057a019c2c08ff50f32532c1e986a7204a16c473980910ccb4fe448843d380ce01a47d088c50b02019c2da80691fea2efc3cc831d1cde0af4a6587fb1d3a3a8c726431d80d2231415e806729b216045df8ff50f32068418e90570cca1ae474383d28ccb0c741848067118a1e6433580691fea415c15e8581177e06847d0806900ce5364a6587fb07a6393454b927110c6209c411882d057e361a18ec069118a0af40338581177e1e640d094cb0cca0814542831d0cf33e843fd431da9b20d0c2c68e4d107620ac4168829063a0d3c41e8d950b6244ac111466580d2231415e806729b216045df83431fea1e640d08fa107a701a403394cb0b1a1fec3318e4d107620ac411882d07a60c7441c85b110790af603480670b022efc7fa8799299616ec15e9025003600a4047821920ae44ac457450da9960c943fd8e4d00361432157ca9d0ff6393415787d91af5019e034900f00cd196655889b8877b0a1c2c086590b710e4602f8be91c5a020a07ec25505f20f8c07e833881f703ec03c920f1c590af674a8a85042d039e47582bd1201019e073839100d2019c14391850b0223142dd86a9070a39cc10b832d0779147642b883c872301a40338287230a145c332806900ce0a1c2c0851d118a16ec3548aef0b0201a414385bb230a112c00d8029011e08741ef8391103d19960348067050e532c2c080931c9a1304261902b241a1bea28ec0e700d2019c14391850b0223142dd86bb0d5214743328aef1c99199e79293e128ce1c044ba4665803600a4437821920ae44aa32cd301122118ae3158659149e1c0451c46598e0628ea315ca4514861bfc51b451d9d2a3b2c10b44cfaa0a12521efc4cf027a2fc21ded0572a0a097c71082250bc90ed645b88b50de622ca1ced2770e450dce9aa8d2686a70f9c1cb83bd0cfe0d4a1b3c6fd0dda25d21aec95b12ba15c4467435387ce3be2033c0690146019a1a3c9651b1d0aee412866710460aec41342c79256247c1aa896e855f20ac414835b1079019e034854300cd089e11382af06ce0d7448c42af91c20d4c4714227914a227c1a888a6839f415c19688c68313284451282c7144104960988189031a4d32033c6a107be049407388b1039e19dc74c8e4d0b62019c737822702ee0484157422787be039c0338e6f024a073c2d888b10cee3a6411390571c9a3bdc3628633150a0d1c1b981cd1ce2386c5294373895a147451e4347868e0abe3158d8e844f36541ce88a711460d8c44f41cf80ce16040739057118e0c2c09283df039e05e40bb870b0f76089a111c94704461bfc3778974844f01a415790cd0ce623420e7c06701ce415c0928679039d088e4b686eb12e1073e033858101ce415c463832707be2a1473781cf149a22cc45388b51146229437f94f0839f019c2c080e720ae231c1938333061604941ef88b10cee3fb4a6e91a30bc212b411182ae824b22c42c0812502ee073c090844a839f039c1ef8067150a415c73788b100d2160411385ba824b039c1ef8067150a39bc45880690b1a073c9308809024a293486289c6839f36541ce81cf114e22dc10283651145049654290571cde01a4092812d2622089ea6e820524c2) (ReplayFast.packedGroup 6 0x4740858a8900da081c6cd8fb704124b62103d4531e4601b480f8de919d63d74a93410b9b4a36d4105835f040e114496e87c702163072103c603008201b45f08c9d04de017c2188aab10ce0db443b802d040e0804a6f8b0924d210521b6c06d084e32721afc06d0ffe366a105d01f035b01b4619843b1ac904762db8da5035a34ec33f8d3b0c1201b46f7901f023a381c92f8fd11b1d04760368def0ffe32bc22892a309024b6402f803d011e140c9b6924f19fa1f1c3e687cf28e23c443c5876f1b1e0f240a984d9036e03bca6f82370412082c0fe820d23ea02949ab835f06da047455f41ad9b4a06b42db454184b61ae446a41ad8cf206b4301864a835b19e428481ad0c0611943e7876f0a82497c9b58d8e835b096c35c8509008a180c23287cd0f164d8c5438d8f0a32465c0b78263059a03fc0d646b9aa2208fc5cc46a980be3a14072820d29bd19e62a784310cf119fea5f8bd08b6f36942db8609188a48f469d45b79b4a19fc2db86a90d7209bc35d930d17a516de6d2867f0b6d1aee1378603048e4c1c72e45b78d5216dc35cc6b918ce48745c346b98d7248745d546b9a97e2daa354cbfd297e2d5a2dbc603143a44d414b87bb00ca14ec41c826f11e20a4414985b712b6142472e8b868b6f011c28f8a590d6e105c96782010b6d19fe33f8da48d43010402f843123b919fe301867f086224ea33fc60300da346c91e8c32800b1dec00246798c0624ea33ad0bf20f919660368dc68c972e1c07f860781ee225a2e5d1fd2871153e0368d9a8a83180c29dc5191dc6256a254c5ef0afa0a7422b8e3f1cb6158c2e54423934e429c26b43b781a60ec684c84d686370c6c3d44379a4ee39ec10d435d9e7e3b121acc677068f1b245398f9e866f479c98f42c3a5b2538c9514255986e2cdc6b442418a7e16d20dfd4290daa19f4225414788723fba07dc2b3120d01e6051807881cf12a432c407984aa01e46c380e700ce403c07d407980f206fc073814704aa019c75782411d5a019c1b384e709d60b0c03d8915019225220dfc07901ce051c03381be8483019c03c8eaf01ce088c0a3c14715060cda0a3c03f0b664bd47208e95048101ee826807a81cf01e407386bf0d4e095403382b31d5e011c2a190050cb6121c27684e706ce361c38385ab028e3ab47368e6f293618b20a3c14703ae4e9c73840e780f2039c143886d23b24012073c25500ce0acc03c8eaf0cb6145c1b38d871dbe039c4ad412d82be04b212ac255057f09f42a19005090e1c1a157cae716261bac58a425584fa019c03c8eaf200a196c9c286751fda0f9c12a8dab00ce01e475790050cb6145c2a1827d270a19d42c18fed07ce09549859119057e092c70e8e150be63fb4036864f068e20741578edf07be290a1a3d13f1be642cc21642bf84fa019c15f42c3916a22cc37388b8837f3abc0df42bf85ca450c54642afa4260abc1bc812d031a0c52157d36f0729095676f8517076d067e0368d88828f0b0c0a38e89033d051e49582bf120d01e603c8543200a121c7d0904b0b69049627781c909e901e6033814726d201e40e7865b0a2e0d9c09242418fca4c4a101c54d1571073e13e8bf4837f145c1b3414780f2019c5fa827d0cb6150c2da942915fa04966c380fb9be601b47028e47194901ee2f886071ba101e6051864b00f6090402f80fb04fa4c4c76f851707ee363c18883b100f20814a2a4079807e01f403c945481f7090401f805f00ce192c03d8e6b0b7a4cc4a4293130a2e03ec12992df0a9e0fdc21683b110ee04940bb40fb8b7a150429d803f00ce4da432581cf00fa00ac10181c51f8203ec40983b1037e051a120c64b00f639ac5fa827d1cde150c120424d93ce00b474b8684837f29341ac407b8c962fd40df805f007e0abc0fd820504aa093428b83470cf20eec0e981d500f605dc91784270126108a157c067055e3b7c28b835c8cf354f41a146738ce2522c1a142af9cc22a1474a803f00be086c1ff86630cd610b43198fc6837f2fd413e864b0ce6081482b8a85037e0abc19e8671068a1a0422546518ca225ba339c5430482196e95d90048ca324ac1b289148c970a1c5fa43678c960d9c4b686e912e1192e4b0895d0dce256a323c2711bad18ae27f86468c2303747c1445388a6274a306d03b00cd17760a48d2a889b113476140d983c603622ecc08f0c261764a948f3687f316344ea43d38b7e462a1b0c58d06c10e9618b878c870b0244531436980ce40f218dc31b07490c1e525923085b30c4c99342c18cb6214215ec1c7010909263ec8d86833f0b0447e40778e061bb449840699fbe067a033c069057a0c1c30688c500ce0b6412485810d5a1acc8029037270a01dc41b94eb040d092603382bd060e1ab44f74067870a01a4183860d118a019c15e86b50d660da48029037007e2a3412494b11d560c2c3994385918a019c15e83070d6a183403485810e120da401f85dd045a192c10d436980ce0c1c30688c5086e0f4a183c06901460fe403382bd00d216048359005008e150c18380910f9619dc27088d11fda18442d8838506d20874828822d0e1d0c1e03490370a86011c802906b00ce0af41fc928f060e3e5c35f84ed09ce3ab42a782170b6209222a7c3fb065a01ec46c43079636019c034906b200a0fe415e83070b62145c76f92970a9e0cc4475454f8b62)) (q (ReplayFast.packedGroup 6 0x264013809901ae3e44312807a82b710c402f842b13c64a8a06bc09900ce096480f860b052610c47db809b149a05dc511409b8862017c21388770126083496c402788623b5c95194e32546121c24490d100be010403d84a91de2144c2e785510baa3cec31d802700521a8c342824d25221c9204cc07b0bce12a404c86250136035c79186b30a264bb40ec826b00f6179c04c86250136035c79184a90a261acc97681d902b632845ef80370c51076603681d9185233849d0883f22f50766803854081af026c03d80990c4a035c0ec826b80da32520ecc07b0132189404d80d70bce056c64d8ca128ea113c3e3955d0e86315492d945317bd056e036809a81af179c228806d01ae3774aae83d119c2514c61440d780da179c06b945301462a2457485af0b620acc2ff91cb11f2242c083835b069223ea06bc54100da09ac3ba83d11bd9026e03d80990c4a12a46c5809b1e461acc28992ed190230646cb826b006e04f404e87411c5e201c6d4409b9902362c03d80990c4a179c04d815b28a6028c5448ae90b5e16c48e581070692365c06b8da9067a0a741e282ca82b730bc7238c3a81371c2c6c5826b02b6026c3a08e2f0e3236a204cc0991b4a0764791854083b3369404c807b0bce019c7ae81d9078e514c20d829b192e5574629441b9952557462c429b9512098c7e28133053636b21e3c07b0bce019c7ae80991b4a1bdc0ecc06d03b23f14a298a890266106c1e38ddd2aba338220dcdeb2aba33b21e3c26300da366414dc69709f608e20ecc06d186230a461a92cb09f61f1c78881af0c95026603d85e700ce3d743d4809900da076464a80370ef507662f390e0813301ec25487a300ce37f46c580670f523d7404c81551902026c3a081e30a260a6c34386950d164bb46f280370f6238bc044840100ae38dc20d841d053233c4247854b017e0764396429b8e923b4c2f3859f0b36148c2bf8d970e821ec471787490f1638dc8b3880105360a642b1848f092214d41e340999b16019c3d4803701321d243bc878b1da6019c36847a39b46019c6c587a900f6179c0ad809b0e8e1f7440484850f4520260338dfc86c30d8472c46d19ad61b446fe47e58d1e1a446ea47d58d660a1c94084bd0976483498847a984d63dba3bdc451248a1dea3c6c26f06c20262314c26b24b1182e3ea8aa3183d12a631480670c4d0d862548748860b2f7c6508c6f0487113c59b407b86c2019c12186dd00f6010418245ff853a367a1b0c24306c217fc6e787a908621b743c6904d294917fe02082430dba1ea421885ff2476182ca52478d88621e323d4c3611bde01b42ffcda706c3090c36e804106c2118c3d485ff1f391ea63d48d7e8f5b01b46cc478d94161e34a6f47a984861b7402083610f52118e5058e95150a39848d44361a58e0d8211cc2391e1211047a9845a86c31eb460982430fca1eb440487ff08c631b401b83612791118e96c85330bfe44a43a487431da61f1c8f2846290131f943d686588fcb1eb46bf47d988a22f823d6c04104861b7491d87a98c023e723ccc65d0a6e2cf23c6c04122751df60368c7e8ef73f8c6c843d1890a13ec1e843d987c60f6418a4775853a4d723b8c427246a2aea385c70b1bf51c664038d9688471a5c20084b721aa1dc43d987d708450db60af81d28487090c12c8d830216019c3d3836d048641740b48f2301462ba43ba87190bee01b46ee94571ac51dd682e813328a61ccc2fb848509f62d1c25b8cd28e6701b46cf471980da37b21b6c2431afe09640858067048641740b48d8b007a3c8c0518ae90e1e36a46cb85f50a9a2b3c1798d488487042c03382c30486150460c824382161c643ba877b1b0e144c359836d0e66090a3bdc067058601b40338df11be6090c01b826324b11dd638c810b0eea3e4432c477580ce01b47c887a71bd21824a9a4763912e254c252849f12da39ec4a4471982161c643b18d87006e144c359836d04860cdc9768d8b04c612048798cdd027a404405f85431aaa0bcc937476382161c6470085130d660db419b92ed1b161204879813d19e2404405f85330a863b246b54733866e43cc97590108e333734085804100ce3e443878dff1bca17d4964470fa45610fc2ab470d88a25012385ce471bc51c0e1cc839b050e0c02380c7b90eaa02c237fc201239518ae2b5862a8dfb440c63d46fb8876354a002c0050b3d12a63fe84a88def01b45ef42b585220ad41cd46d18bfa1b42034c06903a91bce61a8b371acd1bbe0368dea8ddb01b46ce46eb96421192374c0f701ea2e22373c06522ca4e1c9b987ac87170e2c09446d3a6d63252368c26d29f51aeea638d468d734dac6c4467f8a6e31ca268d37f12a2134233cc23f0a6e52ea325c48509a116de29b92b91c9d151e11e92a88a8301b460b41f1a13a07c21b6c51302da0fac1b69255231114b61238ff928e511ee02092f729622b8a1b6c5130d6e543a19fc6330a8d06363ce844a825b063419f812c84b34a8c96c8a891f6e0964a71435f8a5a3c8212cc20904b10d76748822908f50d662748fc48417052c4bf411d82aa1dd2041cb011faa020a085cd831b6a042c6d2806d023a180c105835d06b22eac23e8c8486b30a146c78045011e39dc7e28a891b361eec9f681bb06b20b1a1aecda50c06042c2a0420b983a042c1ae8baa840f3fe4762410b9b4a) (q (ReplayFast.packedGroup 6 0x884545822e844313e4254414798361c3422c845f0f8e1f143a18e2f1f4e04cc0a385191dc603fc1108890828f0a0422c83e70afe051c76f848e8aff3ffc33686b50735123e1f38147091d152e2a58c1c883713e430d8f61202243cc5bd41d9883607646c7454b8e1a363c22f87c70e86484229ac489090e148e82585ba8a2f142469d450188be13ce3e38743083913268fb84ee895347dc279448f8e1a116428b8ca700962cd48e8441d827a3e9a09fc0bf027e0bcc914441baa7e343211cc64704710f4637a8cae8473325c6f0951d1abd08be23287c919b23e1c0258238828b05145d08145045e106c1e8806d083a3a2c66d441da7060b2a1e8c06d221a3092001c0030016443a117c145083608bc22c84c70a3210741e8422f845e116403380650122123c96394cf226a2a241868491892210b42eb810a8923011443b8495005a11cc37f448f845e1164033848f0f8e1d0c8a48c12891f10149af422f845e11360228065226a518c1b9d0bf00ca0244158830b26e908be1178459098e0dcc28c80ff112203e4264422f889a063e0228065012244d43dd9463031e45949c3830b085a21dc117443f80ca40b40c5815f217e123c8a18e6504624d24094801d087d123e032842d025721dc24a84c1025511368868c26883b140c693441b828a1bf2202c4590bce042a1cec2751f6909ae02280a10f76019479887d3012209aa1c8c44f169217ccaae4145828a2eaa163c49523c618dc31c942684ab164426c422784ee1d2a0a3c2810d6a186c1ce839e828b131c0a2814704aa02441138a89008a1f4c804827f226a1eec05082d3059e0b4408c81ad058d09ae08b826b00590b1e1c885ed058e23541228d44872336442f982c6844f051412a81470722089a03dc68100f50d7e048835e872311640a382550722131c28c8ee307a303fc07b8890878b0e5419481d6872333e418684c70b7e478489a83c5092a18e431b87bb23c602441c8858d284d0f160328091085a0d7e8a1949306bd0e462df8cf90f760c342278877092a478c31c8473078a0f440ab839122c50f462638cf900ca44d4185830d01221164802844b228650fca2e84490816502476f914e878b16fc0328cf9061a125423986390c661eec8f18877098e478489a830b012211641e290050896450ca1f945d0892102ca048edf0a2e198c4ac895d0ac2255a1c8c7c70e863e9c622435f9526112a1a2c53f06bd089e11384c7095a4afa17dc3450d0219ca150c30d061650fa135c065226a1eec1508193287d089e8f08065265e0d0c67c83ed0122131c526817707a2229c452830d044e0d3c1aa88a31a7e22dc17d81ff04fa3dac3644255872209ac13f825484d70e44881826b144e5594630425984b231d2135d4d504d50e468868390880735341f5d0371b69096607c8258878f17b454d4391a2062f6a11cc76917b1051e22c8239028e2a2413183c7028e1f4c11c83910aea35321c8c14729aa2a2413187d3047217b46a3803507221fb46688537048a00549ac4147828e30721e8ce8b199d0f1eab1937714690e462f6857d08b24ddc2cc423984720e421e2ce8b17dd0e460a38390847313ec11c43919b3a0e0e8048c1686bf412c3554147a88a45220a2c147028a0b2e5138d1a828b051488682ca867744d415091e10f76019404880450fa63f14869802d01ca3f942168e6323950b2e61094d51d1633520a2c14505960c163e98c1c859711640a282b514fa019c04884c7183a2a241098fc504c604cc0de81bb035a0b2c6c7869701ae14046dc42cb816e18547df92950e550ad622c80671b6906b633b942b1cfe472a0a2ca7d03163cc403082ad247e0ad40d6814526723efa0a2c06d006237cc0a28cea835b02540d642b580da48fc22c80671bdd051e88194d3221a2f820a2c1450a021a340a3952e853709dc5ed426b9d16313a002c2f3000906d60a6952103690956a6880a4822b15f425b844f2402437c3e387c5080a100c788811509aa0cec349825484b3449486d85c884ab1a24841424d84e63ef211cd3190f6a4c720ecc2712985035e2fd8238813715f42f68ee880fb4784943913480f71a0c225405980b255041af807c804f009c109807b0952369406b809b04d6150204dc0d71b4a009c109807b0bce07643ff8f91203e189404d8c1b0fb255745f641d9804e084c7bb80d79b4a009c03d84a901ae0964135865881af01ec254802703b218946d282130082179c03680d723121f5482d928104d61e9c243844704aa093418280591cce518c4978610849b3bbc6a340d780f607643128f911b4a01b403d81d90c4a12a401385e70f4e093406b845f0f8e1d0c9d08cd0849b01b459b8d6483b301ec254802703b209641f5816d0d6e46249408445097a4144243851325da093212ccda500f6179c1e88dac813710c402f842710ee010404d825883b3009c109807b0952019c0ec901f0536369403686fb1b9107661f581d8853736940368067271e01ec01382130082179c14d805922a60a447338f010282227c14b81b91e1e485a14dcda500ce009c0368213089a06b4379426ba1a24a0212ccfb9072107660b686b70a264bb40ec424d9f7618b40e992511d4a39e20ecc2b505221c944fb839e81af057c1f586b50a860a1c1c19311073e04b4909939a804f009c3ff905e813301b461840279b06) (ReplayFast.packedGroup 6 0x1340a2804502fa06340ec90b91cee1164033923f04723f9c0998c8708b2019c07b8d1d19fa11442848078847331dc687843d198d076602283211cee48fc22c80672172321c01a81e301ee114402590fd0442051e0a38cb8831b11640338dae82fb05f40c6923f03b21f4c63541e9aa4a4d9c225418d808a0c8473b923f14d2317c07c90b90b9231f47a58c4e82fb2a2491f827b006605f49a08c7282fb29a46414003809a051400187ad1cee51ba055c30309121952001c04d00061eec89a8a890fa640247e2826304fe0b449f682d3059e02ac73b80ff02fa03dc6c8888910fe221c50f8355069e0f3444d88850d5e0c0a0bec17d01f217ec44b417d9a3e17b48fd944b123e24ac3e38d0706aa4f02055c26b06761e5a04fce771ee2346a001c04d028a000a03cc17f0ea64292001c00327ea02ac3e980451dfa0c840be809f20b204cc0c680f903d2142403c41e9993231e462d8f4b0b9101e603c8c6a831b318462e8cb9006603dc17980bf244e17220bec57f18d203dc0f48c76815702ac2288045031a416407c817d006643f40d1c17f19a9063622880f7006643f40bf817d2172340a0bec0330a12012c7b38cd90f924c72055c0451dfa05f4055413f848a04fa0bec0451dfa059409983210fa6343465c804b006a03dc7c380bf0e6e34b43ab9436828f364407b8a1f027e343a055c09f1a39000e38680ab031a000c7b88cb08007011419081a304f63f9c92e8133028e17b42be92b50f9e1dbc3e48cd90f8e1d5c0d781e30a1203e40018073036606dc62b8d8f047605f496d8363074a166a0d1ca6f04b106360228efd1a7a011477e92b50f9233648e08c66828f53bc95a40ab8bf62a24131827b028e32ac0558d70828f4ad43e381af276629bc33f404d809a051c154818d028a068c68d850901f240748438e9a845f48f468d41a388b248fc21b8f31003202dc91f87ad0822104c24484871d223ce40d1422182fe33f20a3c04d031a0ad464285fb028d07660258f8b27a10636026818d247e15020d1c2ad055202447ca85e50c2a53720c6c45900ce31143ec85fb08be1f2466c91c117b505ae1228271206101f6a068668809b01342a740798be6088203bc06d1869013603c81451b5a01340b5807d00ee0c8c0c68d75217a34f20c6c45901220c8c0c6844f034613e420d822f0be60762117c2810d7e13220d1c45901220c8c0c68031045e471c11c851f0346445211cc61b04710a8640d8313269d0636244848721e640fc2258539097e136c27184e1091e167c29185b5060654940df92bb05be1b8a03bc323006201940488cf923c21eec18683ed054205ec1a983d1031a3544163822f21ae106c0df80771b790b1e21c8ebf19fd063622785f30a01021ea2e8e65081d01f6018807d066e0194048851708ba211c3e387c904c61d0c66c8fa7026603dc0438d2f00e6011c11b800f0cde12fc685844b03260b1c21683ff0a5608642c58407256d021e19b851708ba1f1c3a18031108e3b7431f407d866e01940488cf9031a44d43dd830d07da0b1c21682e52926450c225863500fa021a19bc44f1c210b962c190d6810f098c043816d154213741e2416b983e0b940b583239f421e0c15f827d0a860c8c98d92d305fd05ae048816b09e630820b5c4f902d61acc30d854b066d13ce2f984f28b3f1acc30d854b09ea4adca0384bb2a55152e244848721e640fc29c901089e72ff460580f904410b966108cf906460b921e8c2810d7e05b472a435380ca024424380c5092a00b420491bc8647011c128953085cb33e41f68065265e0b942f984f90a0e302c62482450c36400c46a42e58be611943e48cd901ee1724600422f89e611720f4d2490b9106464ee89c50b8a2762026cdad0b1a30740f4818d009a064468f404d8b1a063422c804d1a3507a617281e9045d0b962c6809119f21eec18682c7045e4f5c490422f887635d20c6c04700ca024467c91350f760c34163842d07fe524c0c6802c8443491c2e441e98062163422c844f009a17b476090d680f3051403c8c8514de36da0a3c0310de901e60a38079045e11642f3858305021cf499093230d7e07a42c290f325ce18f40b6851f05020fa49f28221250e0e5a117ce070502179c38682e5045e1172172c28108b213e47718edf07ce1ad4395872724ee0d4a117c54b045e179c1e84079828e01e419182e50b05107687f841c8b0717cc708457f8be632d21e8c7c919b21f14717803127f50b962f382bf0e1a0b941e88d8f1af2467c2bcc74519b243621e8c5f30c0a32da172c0310836471c11cc6b3083616e499890f309ea068e099884280f336bc60d870d0a9601e4771845d0346346203cc54b1836179c22c80791dbe0fcc1728fa71df6098c11c9005039e0f449c242e5809600c42f387410e8a38bc66c89df16320a5c11b82e504fa17cc7ec454b8be632aa03cc0310e1a116422e88470f8e098c3a18fa7047240140e7938500f20f4635685830b0a18ec23b8c2a845f17cc62041478a96051c622803107a1088693f8e8d281a0b8a0a3c1470e1a1164110848f02663e241408579045e011c3c18fa10a86412c7f4457989f205ac93983e90c3650842228e7c891f1afc14085790a3e12a2110c6bf05021c341f3816d1542088401884a909f2454409e8341a5ce0d0424484872156511a110c16d0d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ca378285224a1f1c3e281af1c5e08f2009c239040a0a7c0368013059637b214fc00300da003c399857d224a1f1c3e281af1c5e3f0c18f8c6e840b08e422c800f0b1a000c15c862500da180c11d829f28de4e0c1098a8904c6091c89288d50f8e1f3482b8205035e1e2c1a18d8924864ed218fc2691c4908ee3998239847239dc07f8459001e163400182b90c4a180c30342398472000c007860329a608ec22f87c51c5e36c47e18c828597000c142800f0c0613ec9af87c71e2206bc2688d928473000c15c8239053d0a86a5f8002853f003c2c6800308b20ae43128603066d090e083848b0b161472009c00300da346c0078ca11bda012c228801326b633bc7708dde847b3f0c64d9481192908c603695551bbd0796805907683a3003c001860322da1f1c78881af09a103ce0368d9901e6000c0368d1b001e180c35d40f3800611640368d1b001e49347ae935b1b11003e03680f3001e2e92079c06d001e3674036800f08b2019c6cf800301e60794036800f0146351c2fb823d237e53fa079c00f03a2000c00784591f2e03ca0f2c06d001e116403382311bda079422c8067059601b410995651bbd08c611880a303c908c6007800300da351c2a3912483cb003c0368c1700da44346cc41d188b2019c39940f380da305c1218d46810f0acc3128906801f03cc043800f03ca11640338baf01462e340018b61053a1164033800305720acc11f81d083cb079422c8067010e003c11887831f42150c1508baf16c22d3c001829d057245ec40592d3063d08c6007845900ce2f4c007808703ca116400182b9098e019c2fb8b6b053a0acc191890711ba16bc14685b112060d34485825b0c4e230436e83d710221e442b7890924ee1c7447c944f11f9079611880a303c9099605f8ec883cb021c007823108b2019c0228eb905422ebc227800316c20a740018b8d174608fc13281e48463003c5d4845900ce2ebc5a783a50005021e04380f3801e2eb2043c08708b2019c00182b90899021e0078bad06d20a7c22c806700ca000c15c80870d7e03cc05a913528c64e2485f83730332102496740f38d7e01940b68e6700ce019485f8231085a1c8424a408788b2019c048829f00060ae412d832300ca0a340799135097e112c8799493010e10b443b83b3081623b4172c8bf0ac623ba079c0030646019422c8067212a0a8407982e4853f0a7c001833b06470c8c5a7433baaae116403382a100060ae419d843f06ae3bfc407435796b60e445aa433b88b2019c032809100060ae428c80b5270e14ec475842d0b4a107a191c26717190a7e001832308b2019c89a8297053d0c8e15c831f169a09945a8429f81e60a8414f8ba885cb2d5c5b8874a81e70a84001844f16b62e740798e5e853f000c15c845f03ca1f1c14f874324b6205a150c6090005003e0078db483a3000c15c80a304b62302007c003001e11640338609048e1c34593418fa97e317a05dc90312121584482400f8006003c05d818f1cee0b9428b86ea8177003c00180650176063c0e882a10512399a150c2b908b2042a144c0471f42019404885d70ba610b42258877273a1fea0e8c065001e000c1918c44831f003c001833b0a5d038e15c84f70522091c7fe40bb800644d4007806505721164a318f410c4a2a62007c06500060ae422c806703a2011400789db0a8640141448a5729620d5c2168473099e45aa007c00305721164033818f008a003c0328091078a038c2168877054243cc243844b092a478c85f80ba854301140328091005a472c1d985a705420782071c18f008a019404890a1005a0fc48e590f301c6112a1f8c045001e02442d38e651cc60a860b282a0878b000c15c825b048e1164033818f0a323b8c07f80f7135107460e8836988b2000c15c80670122011c373435787fe38742ac821b04320c2c32b828705fd074621080030572096c123845900ce01940e88405016a44d4a31938922ca42fc1b981990616539420492e705fa0d4e43f88cb018e230a0e8c45900ce0194048800305720d4c1ab860903a10d5e15c932b07e2310430494c286a7116403380650122000c15c85f7078a07461ab90f30912121c22587fb09b613842718539095216d4146920706a610b470d91e303a10d4e04890f3089612fc24487fb214208c42a9835310360c3476c435780060ae412d824700ca02441b4945d085a21dc9bd8e6710ee116403390bf092a18cc31b84bb250e112c1d9840b06ae144c313866315190d5e27793910b4616ac1818d8f14da29941ab8a668767105c863802c86d3116400182b9226a08c6033949322863994118863106d20ac49a4828d06120ecc35f816d0e050f162fb82b907e20f12210c003048e182427d8420880b116428c8ee3119d0f368df8d18878b113ca618c1a874b45348db433b89f6381a072d25d01c90cde15c824704b62352191c2e51ae608f484a8e5e85cb0ae420242c7844a41f215ac0670502513213dc75521cd09ae15b83110206525212cc2a52279092e1258a50847711442278caa8473011404886e681c71e74186831101c619d20ecc5df290e13d20c6c58d0319000e0018d82831b1164312810a82fb0bcc6fc414582fe470a001c0031755027e13b8b90809b05545c84003828a0134001817d013e1eb422c806d18fe3f141c2951e813f027c3d6417d8006) (ReplayFast.packedGroup 6 0x11640138d1b0be60104284811520ba3fcc02c815b0b5e16cc3288d8882b703cc0018007234a13b4274891312be24a41b28d88822b116400180271a3614242f984590006009c68d84650f9a1f3c3c5876f02b604546a3415b8da6322a085c0030082522402940df8006003c0039533001e001c07980df0be6056a06fc10b0006037422c86bf0502069c68d816d07ce4ccc06f8e8d24fe0c2c15a41a7889e17cc284800322c2037423287c90f9e1efc3b7911117be069c0a292e717d5069e240800322c243cc07a9273283230e2085c5f30216056e0019161117a3f6c3a1880f182d042e00191a50d7e0a0429a40e18862540434c80e1061615640ad400f800e042c0d3925f00061164007802701e6346c2f991fb0f9e1dbc6be85090d71069e00780f300a71164001802700a6346a0c3c4590006009c68d8edd1849042e0078007129a003c079844f02161bcc6e4410b88b2000c0138d1b2612042c29b8c048217116400180271a363b546028c2504d2553a01dc08f21461dc2007c003000e03cc01d8d1b1e46003c61a85f323f61f1c3a1810b1ace05646c881552125042e791810a801f03cc01d8d1b000e003c0ac81870006037463f85ed031f36240c6c2772a6d061e079803b1a36001c0c0c0031e46305a0acc00304a60374003845902da0f9c40a93ab0c42144ca168c512685026e1f3816d26662c046328300801f000c791800f256900ee0798d9d01e6001c01d87d300a74c2460b403b80060374984803b21822a2413185ed23f61f1c3e781af0ede069c6378145198100ee5ef92e9001f05643e3400780da03cc6cc806d01e6367c036800f089e03cc22c8003000e03740138d1b0be600ec0298c168077000c079800701ba003c22c802700822a247e2805908b2000c01385192ac6346c4948d8f0792371a007c06d000e000c00780dd0be6113c22c80272ac6482a007c0f3001e305c9268d46801f000c020800f1d7203cc60b400f81e6001c2f9844f08b2000c06e80272ac6305c544826308b61f1c0d781a71b39001e07987ad030201b42f9800f089e001c079953508b2000c1c18026801f001c079800f00761df2029c33124c500ee68d844f0be6493c01d9563029a1f1471780f5090a026ca9d800100a504566be8d89053a3d9204dc14d0f8a38bc3e3875701ea12147a1953b0016014e7228d7a8077558c68d844f007601b42f993e30006322c5ef926b156e1f1c7ad8c548077346c22785f3022a346c227806d0be6493c3e28e2f0f8e1d5c0018459156e06341fa400f81e6001c68d800322c2113c2a085f327c5001e079806d1b3e01b40798d9d00da03cc0078d1b0006116401380071f8a514c10987d31a8e04cc004cd8919a21a5c17984b7007602fc24283b6800f01b40798007078e2f7a003c4fb01e6003c68d800308b2009c02092010f8e1f343e287fd031e098c0038159001201b46c4809b182d002600182531c5e17b42278459102a4bcc14b86211f1e46348be86dd00a600241d78187096a1b3a003d2010f8a1f1c3a1806d26b2001c9688c32831f48043e381af00da000c51a93b50d2e05646c4825304f2301c17241598e8601b40858d46801f03cc0368d9f00da056428180f3001e372464f926b0f8e1f143ab8e2f031b5234722400f80da056428180f3240215f42f687c70f8a3c440d7818d219e063c6458c95063e31bc92594710266003c62a418f8bda140c90087c7035e3c44867844f00da20140c78d8928e233420c7c50324021f1c0d7844f100a01b46a381a704c6063c05241a78afa38920c7d06102c633420c6c1590bda113c03680f30a82528c931415982b20606079873282b305642f680f30dd90566079815900da2a2413f82630fa63674227850308c21f1c0d78f1100da433c51a85371ab90566079844f022b140c9058540821736748948c1681e70b0c00140cb886239a4a7192f6818f13ec2848bfa80270d845b5400380062eaa007c44f0afa023408a81811f65000e001806d018e003c009921d18fd003e001800f048e004c137930723a5004e06380130a81031e0018247001e081c001800f0c06031c00987d91642117a063c0cb0006003c15c858d08b203cc06391350512042a079c003001e0ae40c640cb8006003c30180cb04de22a2065c0130842306a063c0130006003c2c680e2802708e4001847d0026000c036800f0c06116412380f3031e0a147ae845f0f8e1f2466c80731b32116400780030c06004c7ae806d18fe36249c1826d0d2e07443af803302b2334427c80c70195063e0018fe1001d03ce0798013802611440258003001e180c53b4013834e39dc009818f0005069e001847d0026320c00981a70006003c301935f09f61f1c78881af09a231f20d3c003048e0114009800f0c060d34926823b02d20294131820508a22784950845f0532352c3e387cd0f8a1f247a8878b1c5e3364166916900e60c6c0d342058006003c3018c8318d608149af423b80060ae4926825b048e1262009c013047339dc1508d1a8027000c15c800f0b1a08e400992c68473000c123800f0c0610841e642058f9233643e38773048e09a401a85b68027004c03294cf061a2a2489a808f0006003c15c858d08b21242009c239040a0a7c001806d001e116400990cb24be14cc11d8d8904da512a009c239040a0a7c001806d001e)) (q (ReplayFast.packedGroup 6 0x380a198c0031a690c8e0018bca863f000c6fd431b80063492180c00319e50b960018cf4859b000c66142cb800633c2164c00319cd0ad60018d7e854f000c6d242a3800636aa150c00319010a7e0018da88537000c6f2429980063582144c003185d0a160018de284ef000c5da424d8006355211ec003172908ee0018d488473000c638420d80062d9a0f7c0031945051e0018c8c823b051c68c814703de083460d85bf034e047409f8bc119364a6c6e2413f827e391c1028b68827f08145db411d8fa6084c80494d5023a2f046b18ddd19d203dc09f804b1935047608e8205179d08360f7820d028e16fc0f3822f0a9a37a2117d2d7086a48ac49c420d83de16fc3b2814703de16fc618854d008210d43878938828f07bc1068146831f1b543714147828e061c5f940eb811e0114212842f23be48d424380eb0929051e1178bf30472051c0c7423998c608145ae418f831e2e0c94d8d22831f391c1028b7e828f01143e98321216e42e40a38c63021631a20a3ccb9028e2e0c694818f1a1108c607b813e828f042c02b8147171108be5f9905d258a089e9b284e9040d038691892d925be149407094de841b39dc60e4207a6ca10d494b89351266128c250888b24d224f2102c051228907e6915826128da1e120f7c18d03de0602072c05f007a023c96c8431022a14f4104820d1c3a039421541ef9cee03f2063c003174d003605682c9001a031c3c341e7811e00f402f843328a61dc20e8c61f1e39069e4568425008a477c0cfd4b115c1063e07b804b027d06360018da2830f01148008fc48303000c68b415ba0ba4d9421a84e92971056621a847a828b2d14801411d975215d46a5410b96fa15d468240fd80063062079c61b21d9037e0bf8cd081af054ca9c40d39af61f946c3400584e60012063c7730cf1026607a85ca80ef12147d4406d84f2094c06e830b06120f84a26400786224222001c54f0006116400380270d41002624280d2800f000c003845900ce042c00486ec801f05fc9cf400980ee17ec00780090006001c03680c7045d01b604c800900060374036843b18dd026604c8d1b08a244440044099801e000c0038099018f0104129881501e60a9c151846301fa4eb204cc00908b2001c033806d283611440f3407780ee001a007c0030132003c003409980da000c06e8c7f0bf60024036818e8013001c00480778006003e778855100be10c422c80671c7651e2004c00927861502004c00301321f4c12980070012003c22c80dd00ce031c06b8c3f17c601dc218805f084e537c24680ef01be4b2a06bc009000602643e9800f018e094c06e8c1b0a8210c402f842729be123407780d717ba2fdc97480df8f921efc25740d780060374007800901321f4c60d80c717e61a5c0a980df0536035a06fc003001202643e9800f18362fcc2a08431018e11440a9869700064a740fc87c709023c440d784150a6617ec78240998012003c04c800320ba04cc5448459000e019ca6b8d1b01be3644377814500da359c965811d0f8d051600180dd08b2001c0338c86823b1d5ca9c40df80062a24a6b87ad2ac6067c34b80031512098c82e813301ad026622c800700ce307c001800f00121164003806701be026206cc48505e603d40da40998006037468d809901b201b45ef8c0508a217ec12640d998060364614400988b2001c03380030012042e9de80df9de21544a3c400980da116400380671b3a01b40018541001e514c3e9905d026636640048d46801f000c06f93bd001d03ce30a93f681bf116400380670006407c007c00301ba11640038067001e346c0368c17218236742fd8c7f0a12114423087cf0ede0514668400f80da0602003c4590006037c013800f000e01b40798d1b1b96182491e400781e6042c001800f000e01b4ab38c36821703cc036800308b2037c013800f1a36372c30482311e7a3c3206fc00f0006001c06e80df01e64584085811d1a3601b40ac411d800654cc02c410b8006037c8b080f301ba003c003810b1a3601b46ef8ca1186e54cc9748d6929c21f1a085c00301be03cc06e800f000e4104085806d1bbe32846b4803708a209c44238507083637da069d19f0e8a1d643a087b10e921de40aa82f304e200e408e81ef01a6158c9ca410b8006001c06f904115d245840078041185a303c179810b0a7214fc3fd815b030e313491d86050cba2b4442d85a10895061e359851309dd056e06f810b0a7e001c29c87fb21e6101c42c844a8217000c06f9161001e001c02091a521e6042c626923b0a0e1974565885b029f136c225410b8c36404206fc0030082001c0858321001e053c03680dd01be094c08a8d1b02b332848938c36829f01b40018041000e042c190815901bd042e001800f00da042c0658d9e8217042c007806d0006037406f8253022a346c6508df5186e377c0a784510bf6089a08ad2d929be14f407040df801e000c80f80de8217000c08593bd000e3c8c06e800f00da32846fa8c371bbe17ec0c6410b800e000c791800f203e01b406fcdf5186e10ec6b4400f80da003a04dc5352349016614086bf07ce2a841a080dd07a2122404d4053a08e0c0c24491a4801f003c07980df0be6001c08580530146116400180271a36113c28484650f8e1f3c3a1876f030e44449b58c2880a7000c003800f01e6037c029810b15d2) (ReplayFast.packedGroup 6 0x2ecc3c68bc4809b391c5e24017802e013412d84c7023a01cc040809f009603dc94d8f870e6e1d0c6a18245233e35ec95686bf0a2205b4a0f93cd027a111c0ec9472813f131c08e8017009a01cc0408b9916fa096c2df8511013e05b4a0f813d17720a7411f82b31425027e7a3946b233e1d243c58ba1053a17d4a28408181024a6c6a18a491b09020601b8081010f29245d64081971e1e345cd407388ae031c07b8059875e3af2026c059002e0134263811d08ae16fc039861d010e012c84b8e4f01ee1cdc75e8743052e467c04080ff1a264c8468a842f001a50a40c8408796fa020630e913680e7016400b804d098e04740c080c70096393c07b87370e861d5c8cf839102da0a041f386bf073e0bbc1cd8341027a033c24083d080b3005c0268059098e04740398a491a3901cea568073212e29246ce4073975a09d429b92930fda1ec49208ba480b3131c08e8a4906750136263811d1a0a0134a56823a809b351c02c92410f661ee43a1875500e6020401b8205009a0272040c51102da0f9c9f981d280e749043dc875500b2144413180811c9601ca040c51102da0f9c77a81d32772040c0bd8333278a02c2039c205013e2e6a02cc23d040a0a6200bc0171a363ca4013401780e6021c00b8059098e047468d901f008212fc2df812d2502020491d862107ce16fc25f812d0db2029c13a8537252602ae3f687b124820a6a053c223066d005e0438073098e047400b84c7023a029c2df8181008212fc049843525ae4d94070861d245611c428792bb09d229e412b824f03c24d5c0808fd70339029e0298041097e05848278f2924760e440b084bf209e05541798a310cba0a8a00bc017203e0104053843525ae2b8c299852926ae3b6c0248d3b2a2a50740aa8a5d1a51029e1d2941d0661005e80f80530082024c0b08f29072200e404585bf02aa0bcca0e884906ae015c920854d0f6628b491582610aba08cc9bc8a2b142a02f400b408780e6131c08e8087014e016602c84210301029e05380aa8197015c13a91ae815704f4a0e8d3a814f04f4a0e8f290675021e03984c7023a029c0b88087086a4d9402980ab0c3a0f5c238850f257604f468982f3145e3482055ccb9027a50746c881431451029e7948087872216fc161813d053609c401c9017248101ce0398d0c8103010421a880280e73ca411d405fa7ce490202dc11d0002307201dc17f19a50006000805b00be16fc3e98003007603ac5b0824701f201cc39a87b1263231fa02fc5bf0fa6000c01d80eb191642a45b1405b8b7e1f4c001803b01d6497c021905d1fe610d49b292d701a24a5c1048081010a016c93485c301aa32441e48c7c807716fc0a385f5075e017a001c0030b7e00ec15c829d0bea017c0758e4706b22e9202fc0a3010d00ee00185bf007603ac3e98ba1215235f201dc003034216fc01d827701f20acc1d780ff110500ee0018fe702ca0da2001c5bf03420394001820d01ca061a001d25f0fa635ec0d08043011e0ad482e8ff3218210d49b292d7042213b410482010102021402d81010b860c242784001819600042df803b000603ac02f8b61212e31fa02fc03b0b7e08e45af8c6d01d603e41238c6f00e63fac98c403b8b7e31d402281a119220a8482e90c101c210d49b292d7026605bc05584810a660d7401d8c9504ca315201dc54d158e0bcc6c74001819616fc01d8001000603ac053805f1c8e419c5d2405f814e0114a4481a11af609345d980f901fe056c05581650415000e12d85bf00060acc1d788c0800300ec2df805f01d6029c13d80011c8e419c5e2427b814e011485c815a849b425c5d0415b963a056c5d9843d19b5056e22b909724822dbc13d87b8814f0114053925d04c6056c113cd53040a2e3a0adce471a722e4a053c15b1c8e029c5c9415b997e10f45c7405f84b601142df80030c4a235485c85e9060100ee4a6815b008a16fc113805f086200ea113c2b5041b391c14d41ef82fe0b220c3c22720b905f61268e470531032e80480cb008a0c84635842d034207bc0c380ff015605f407c901518fd05f60be837083df31ac216820d01f207bc0228321072209cc122853700e6520c39b442d854216fc0c740cb819610ac8af81a101fe061c0558a89085a10dc6c8891d175910de2f4843b086e2e8a21dc0f9048a225c16e887e886f14dc2df8ba501ea0bcc2a689c92456272a216cb8d2152351a215c04521720da6063843d05950c061b4843d0601032e01e90b9064216fc065818f807a395c85c832120ba10d49b292d700a603442768af108e20d2430f82df1cc2063a065c5bf0722032c11d829b0596490407a80bf2a8e1eca213c7012481108621a92a4883f10a4741801923bd106e30c8f84882b142c987440b885e3db4023842523be14f423984950626156458543cd879a30ca202c64d07eb2bf40f68d9487e3143c35e43d38be219741e9426981fe0a4427b8880815b05fc5f6400d8c3e4b52000c23f0bea09a400680010159003611f829d0bea09a400643d7886a4d942738470879b3eb462243c784e602621e2c1a107220f240a588a111fa1e242e143599f8603e47bc40d186b24bda001c00301a10ede00193168767000c58343af8006541a1d2c00327950e460018d8a8707000c61d437380062fe21b4c00317910d5e0018de68677000c6fe43378006))) (q (q (ReplayFast.packedGroup 6 0x3546d0408b8afa535405481a1012a047422b808b1a8a351c2118cbc802b1a5c2be85e90b361fc43ac81eb076e00520f5c0cd059907660d080a9000d02ae0d080a9000e02a40d08095023a009c8b0803d242a0e442df82c31512098c19d857d0bd21a5c055859a835b023c0d641d3808e0d1a0e5c03321dd00fe01f8462833b10bc20f419b8572182a0c8c4452969061e18582d882cb13048ed415b97ca019a0abc64500cd051e724806682874f74033413fa8ee019a09ace3500cd04b63078066824b024c09e8eb3011e04d45f640ed8e4a1b8a075c4892365027e023952280e711dc28640078012307415380070b7e102c039946901d6391c04f8bc280e716fc20582b300e601bc075cba1040a35f2039c43511a6360a037c5bf0816391c04f803700e5017609f8dc4800f0a9c60e8007001100d633b86c0800f00d4263804708ae022c2df840b01d6074402e854304fa401430e81cf270a092c24081070d0e47647f6857b1c9611dc1f393ab23aa456427c8237000e0adc08183bf1f720734099806f265a110c2008bc280bb16fc01a81d1021a03ac02384c708161c3c0768411020e4a5c36a805d0249043695d8e611e9103b601a85bf081603ac0e8814701da101c0868467123604b2086c4fd128a257424e84ab129e50d444840ed806a16fc20580eb03a2051c02384c70e1e3d2408392970daa043412581572332119c57e83e707b60fb40e181cb24ea050c18a913f005603b20abc4fd0b7e05844ac89610b8e236a086c5bf098e041c36a814704f20434363846715fa070c0e4927505b653a418e83b4828f246c5ea410d898e098c13c86c7028e13f408641478cbe2f52075c4c70b7e10d496b936528d203aa02ec45700b904b65ea83d3178504969598bc281df13f4372405d927224f44998941094a171c75e403580ba056c2df840b025a150c2a285bf0816011c288812502ca445c01a923b030e055c89b80ef07ce0b8478540ef8a22051c0b68ef51d26074c75280ee828f14440a38667040a36820c3ceaf0daa19f4277403587e6187c01a93db04120baa0b2c4071e59049628885430b7e102c0fe820103b6058477582e302ca0b9c9ed8e6b033607143d7849308f250ec0924165880e11aa0b0d40d04d5056e2df840b00ba05840968f49008e14447d0848702ca050c89b82dd05be086c7f893af02b505867a4805d08ae00a40e881610c3a073c3278677226e1b145e6915901ee0a5c75e41619e924aec0ed85bf081604b42888fa1090e05940b081870322094413582e926d20d9c6dc4191842e49d417641878b7e0ffc0fd8a8c82c33d242888fa1090e0594014815702c105961f3930b10ca504c77a41618b7e06fc28892bb1e0e4bb40ad821705c2199c6dc415b9fe20bfc93a8ef282af098c13c865f028f2ec45d68eed1745050e10c900d043904b65d482051b3103be06d810280bb094c21a808501de011c71d805d00924d9424085bf0eca4b5c2a285331e56007ca4f81e3025a09e41f3881525e6085414b82b70bce0bbc1dc8fb9027a033c3ae8ed3080615f42cb868715423eb46cc412d808e078c17f821504c6100c9db80f381e63bb46c740f394ba3682075ce3b0a8a14f401082428013002468d40e580122fca065c4212a2d005e9208dc680130a9c60e8009002e52cc04f8b8c802f16fc3b294b31c8e3592004c017054e002460e8d810196246c5dc40cb8b7e1d9421a92d726ca0104a8b835d0ca6029c3318d87295e371a053c6192761027e018874c80fb1a343cc853725162cfa004cc1d054e005c004403580fa1ca41b7872a8013032c00480351236187495380a701ca2e940ab8039248215343d987b717aa1d0c398809e81cb187405380390b7e14541f9814505d603cc14b8263028e2e92053c0eb24821ecc3dc87430eaa3ed41318b9908ae00c48648e42806b16fc05392a7085e179c30f841f0a9251b401a891b17a209d429b92930fe21fdc3e08f170ae619740964035a44a00d2053c0a70286056c01a80e50bd61974346896d251625ba0a1c5bf0a2a0fcc0a282eb05da0a5c13181430072051c6f7857d0a6e17a486e8bc2828f490421387b302f61d0c9d4414381ca3eb407540e592362e6a053c5e70c3e039405381471236050c5e240e581ca03ac2df854d03f224e2072c46701c9056e053891b29322f120a3c91b178d050e2be82751dc9029e920854d0f661edc3dc87430e621cfc86c80a7025b0e745eb40e58b7e03942a680eb92362e4a072c0350cba13f4072946d12b1039659585570aba18e4a588313274e125c3d7403592362e7a004c0cb0b7e545c3b2843525ae4d94020861d276e4994238835d0902041c27c880307b60c2474685bf0daa03942df86d50b1a00d46f98457248215343d98b11158e2b940ab80091e220bd417883a709b1039601a8d7681970394065861d254e03ac09690971b3104b60728ba8819716fc06592a7085e187c20f946d1ada24f4524865d1c1d032e07580cb1492425c6f540cb9782032c5e740eb972e08146b140e58b7e545c21a9365008218749db9265020e200c36a83db006a382a06ac5e90cba1f9c83c40d196ae30cc2ba8c44817b550c03840358be20aba00ac57d006a115c04585370bd209142ce80150f2902c601380c6813f027c04e40a79f6a027e2f8865d03d50206a0e833a80e7) (ReplayFast.packedGroup 6 0x4a6c003800d0006344200fc5ef02b1000e94d8003010e028c02c8087003e01e4035800d04b603e400385bf01fe069c87b822680070164043808b253602a4001806b001a16fc06a840b00b9035607c806b001a001c2df84ff01fe102c0ac85e9040a3722045c08700b2007c03c835901f201ac00680070b7e360427f80ff034e05642f481f9044d021e1ac801f001a304a03cc0a900b7131c02d4059a536012e00682b4803f007c025803101f2419439a84571d7a0a74035800d00b2021c217903700f1021e3d8800d002d01e6035825b2a22232202cc7b100b200342df840b002d016604a800d000e09a2025c04b001a001c02c8751063501660068457015203e402c40398566220a00fc031001a001c3a68d10801b040401c808b001a09f42a187830c3a1c1a006c08701aa2eb4045810101aa021c03c801f000e17a407f80f51dba05643a0850b0f622ec49208ba5085e0032080c1010116035401c808700f2007c2df840b022a49048a58ba8822b05245e28bc10c3a13fc8a484851992073a080c08b01aa021c00f80070bd22ea427f80ff01ea0562045c08b01ab035403c403980f200e406ad1cd003d02ae7b491f08137012c6c8816b1ae5021e03580870071022e01c80c7010f021c2df8085a5de094c96b84350a8a02144f9814e810f094c00385bf022a0a6c03c801f21364902007c7471e26003a040c03720dd00e6043808100724b945d5405f885e103c20990f309b6006c2254039810e020403c801f084205245c68039012e017c5d240878102021c2df82c3018d021e00f8007010e03fc07a90b0810f01e401b8087053601e400f92410f661d0c884818c810f010404584111dae121c1a28086811708ec03c8037010e0a6c03c92410f661d0c04582810d7e4b9c203809a81170e441d2919c810f0a6c00f8ac10595020603c801f000e16fc0408087060e10bc21280ff01ea022c0798019085202ac06a91ef067e398c189849481ab1034a5891331c3a2c22045c00d0116197406a8898810f020403c80070b7e01fc0438b8c80ff010496b9365086a545ca1e8fd3252e14a403f9269029e095c4178100829f10d4464917f045d01fe21a9365008201fc04280212276053c4e8408180f2007c0a48081047502ae2df861f0116142c32e80aa81e710bc8ef819f0825035673092bb081d02aea36880c81172f5c5248b9e803f01e4072801f000e025405480090b7e102c1028d1480db51a45be401f8b7e01e404a80a90012039404584c7000e2df420580470e1e02541299365086a007c71d8085004249a4080806d0bba05e44b1408b81ca01e404a80a90012001c04594690c3a0afc5c2408b81ca001c5be8079012a02a40048047000e16fc12992ef25ae10d4042801f1c7614cc010804902020cbc036949104c65034175861f000e03cc68e4079983a402460e808b00f202ac0da84c70fa616fc0d380d4836b02a402d8dae8157022c0da81d9151209fc0558d8e83b3022c3e980a900b616fc0d38d4b0aea36620dac08b015204743e984c7000e16fc0d381b50aea34520dac0071a0901e619d808b01ca307403c81b4838b0e44055c4ff0d3a01da03cc0791dc20e4407c80aa80f3115c07c84ff00f20b2a0dac0a900b606320b4d0470606195c8e5413b8bd2056203cc13b00f1056644b810b9116119c44840e5800e060206bc00716f9032e2a68a3e81170c1404540ab829a121427f857d0d2e01dc0da85e90ed61f7c1b187f48117022c05580cb169e4024544827f098e001c2df81a701ca2e3427f80d70f6649045e280d91779035e3ab80d7174503965c4810b1705032e26380ca8157022c06380ab22c203f2055c00701fa4f0c1c88181047613fc06c833a814f3c448828396811702a460e805b031a2ea400ad16102b1001e0d080a9011606840548015014e028c00340a78b7e05a405482b3014e01ac12d8d83053a291a053c015014e028c0ec40a7975602a400a81a101ca071405584c70b7e3fcc82e92d726ca10d42d785a90b66041ca5c80a70b1e072436a8afd1b7107160e2816925360ad20e2c0b102d3068405481690fa6001a0b4c015034202a480480e482c315a446440ab8152068408e808b812a001a00ac0150156022c5e8929b1bb1022e0ec87d3002a084c6c880451f4a02ac5e8804b1ae608c467e406982d2457200ac01503b22a241318fc5026601147d282130152068404a811d098e02ac2df81a700d2022c69c8d7b0bd207aa045d32d03f64a645d940698b7e00540ec80a90342025408e84c7034e3f1409980451f4a084c04780ab0fa60714034808a828b1fcc3ee807680d314541f9861f028a0bac0b0830f04564e9c03441c5a65a4a645d240ab8156076400a8f23086a0faca8b40ab83b200547f9905d007a083c79185bf03ce02ac2be8263002a16fc96b9365086a545c29985450412041c79582bd0cd21b240428471038a179c31185990e4a1fb436687b10f7a173400b40ab8fa6056200ac0ab002a4a6c0634015856a02ac06381d90152068404a811d0fa62a24a6a821304c60e4400a833a83fb1214066909909b107ee14e81fb1f5a2ef20fdd4810d2e1fb43f987b10fba3c6c25b924116e507e684b8dc883d715f434b859b0fda1fc43d887592482033466d40d59b3a425c6a7408b809602a40d08095023a022c29b8575048a)) (q (ReplayFast.packedGroup 6 0x360068dd3001a0ad4009807d00b6021621a846d009a3c9a03ec00d0026376407f80f51d9a01f49268d7b0d2e226c03fc67703a501f612d887f2a222ee200ac045115a51048ef4013801a001c613400d800e0034009818d000200548118c4080270034003800100260cec00a90231895004e0068007002601f49e183910fa613fc06c823a80fb001c006801300f901be242814d01ea01ba03ec00701f9004e00980158fa60052009c00120464b5c21a846d0c3e3984626868d0cba2c5c43486770b5900360068daf001a004c37480ff0fa62a2413f8bad1b223f1409980331f561cec0d68f1311363e041aa8365110e2214aaf82fa802700340038c44801b004c00640798bf201f2009c0070026185c03c807f0fa6011407f80a11cae11bc099827f035a2ea427c80f90066225c44d8fab0b221cec4498f13208e06dc44283651b1d01fe0038c1b00f3001c009861709fe01543e992b1008a03fc0508e57026609fc0d680f5090a01b450389e909b2101c3ed89ff0f7e18aa037d4171f921412036c6971b1d01560038c1c802f50f48e5401380023824000800f0fa6011472b827f09fe35d406c8d8e801f0004623400d800e0034063818d09fe03e407f88911116053424292370a42223439b8615080e3c4444b825511250036000832307060c7c27f80f9000200343b682e4801b40a40e24007800e361400382a70026001c006801717a100360068055054e001c007861717a200c483287350f6237bc67e90431002024c2c48587091a03ac9108b1f29ee026a02ac2a7000e51f4007400d800e0a9c0068013a046003e0008e10801b001c6d780071f622eb2003c2a7001a001c00792d726ca408c766801300aa14f4075817f08aa374a02ac2a7000e0034007801302fe04dc8118ecd086a4d940548055274a361c285948f0896065c26d84e3141d01569b2848120460c1c03684ff00a901b66ab8b771b89015609b83a3096e134c6a94013a046337a007c0070026003c00b8bb8801f0a9c003800d002605fc09b80a90c2e005c036800f00aa10bc01b906f1749015602384690822065c2748a0c801f185c00b817f026e003c234842f01ea00dc76e87f920de1d243a087450e8e10e42208b930a6e3b4c3bc8e2f1c56044c3ac8f131c6202bc0c18e2904ea0f1c2ce811103ee07cc0d8805507520c641788a7080db185c00b806f085e01b2037c17f006e11548378bc080db11a4007c4f901ea003c76e401396ea19bc009405f88d60136309851a803f3ec45ba400d800e0a9c00693650902000407a80371dba1d143ac907119fd0036000800d026e05fc00f8fdd175d0036831800c803f10e43fc4017826e004e0189400801b000494f8b78800f0a9c006801701264b5c9b29023000e004c29e80eb1ba5004e96b93650ca6024ca8b84bf1e89001e0038012802f00341538001002e02146ed4017854e0004183807f1bb5004e2639516801b47345d54009a96242ba003c1e302a213fc07a8edd090a13343a38f130fba06dc0d980770a0a136418b82f7030a1e3a001c57914b5000600180010152005c08e80950012007ca34806c8007001c0068003000202a400b811d012a017c02685bf25ae14cc07080131c7e391c6994017802e007c036800700de3fcc96285bf001a02a4159800125ae16bc9158d27053a34542fa820280df131c2df8017003e016c036c00101c9007e000800301ad005e00080070152002400b801f0301005e0008003000e0604009801717e5017e5bf8b4b06c22e22026c37306360d84198401f8002000c003806c802f2df468e88ab1c7d004e0038001001a3442000c013002e007c00080399fe64b5c21a85af08d900060098003001a16fc054804d000200e40d380fa809b001c07f84ff011603d42fa8158803f005c00985bf0152017c00b806f002616fc054801f0002069c080401f8026005c03780030b7e131c0d3804d09fe03d400380ff003e005a037c0130b7e02a4045805f8002016e9b292d70ca6023c025d4b1048500e60008bb6802f004c04a80870096005c10680a900b63e4200bc003018d004e60e85bf0072004c02f94690eca005c723829d006e05246b285f5047e099c80c405f8b7e001c0068039002603fc02f80d50115017e21792a708d618640ce851b00be14fc29c85a11cc61fec225830b061e3a9c75b83fd1059004e00980390b7e1d9496b853300f20a741e68e3f1c8e37ba009c00d0152001c03c80390006307403780130dd209a203cc079183a00e400685bf01164b5c21a87650a66374c9158037029235f48378cdf1bb21fa406581671c3d022e0068003174101e60068ecd007216fc263807925ae4d94a8b85450a7a090a03cc4ff0072000c0068007177603fc07a813a802f00e4001800d0b7e2ee43b28c272136005a01cc00d000e16fc054804b053a021c01c82c30116307405d803701ea0524159888311420f140b380790e9e1d0c04e8a8b076502ee72382848117021c00680a9000e16fc025829d00720b0c02084c709fe022c38785430566240429081150d6a0a1c2de871b01750456263814d02f2228201cc0a90b7e03fc07a8038810f003402585bf01520a740434101800603ee7238bc081ab000c7238bc281170034723817d29660a22043c6250bea03ea03cc80703de430a02ec17f059501662f489688007) (ReplayFast.packedGroup 6 0x3e9478f808f0a660cfc5788e61098a112c963857b0c2e01b423794dd09f2072457e8d950d2e05142ce4053807e001c0018b65000600fc00382a7042605a473b80151f8a06b4a8b8f1f00a6472c7348a5729624aec6b6805708de185c12d80d31af638f445d4057800e07242338e0b15fa1b5c1878b451219014e0018007054e39dc01f95171f8a084c0d68f1f011e3984963861700da11bca6e81c915fa382a021c103039900fe1538003000e3c7c3e980430fd650cc9268fa51dfa098c099810d007e014c02b805b096e1a5c24284d70fbe1f0c6dc83cb0c0213f425c405b8d2e335c24283cb0c0213f432e875f1031015e6ca868d0c0213f466784b709aa3b9c3ed84350eb203345d140539b0e034c27e8ccd096e17e40fe8ee7086a2e8201fc6c71b1a36cc32e803e808312dc24283b1019900fe3478972804f18cc9ea40039b6a000c60e805b004e014c02d800701622eac60e805b0006009c13780071e3e00fc02e4027800e01045dc8dc700ae009c42e8dd2804f371c02b82b5000e009c20e4041856a10d47948f1f00ba374c6c3865d0d1a017a01fc03f0081017679495168083011c96b843506ba239449e893904120582013c51100b9000e02d8c1d000e000c137865f004e2eaa001c007004e2ee415a8003085e35648b9810d244a361a013c02725c2010202fc10d1eda324c58b85450069016e003805f00fa0a9c30b90231e3e11bc48d805b17a901f602f800701fa185c78f846f1892016e32e868d0bf2131c242805b020e4aec8cc8b4280db2d147c9405f800e0a9c93d8dac80bb024c88b92f10b0e03aa02ac68d00a9016e592928b164501564af928b12b9014e0188ec5048e1552020c04101e6504201dc0f71715001e0038d1a806f04b42c08147072616d200fc30b1d221e02003c0070001004e30e9322800f004c003858100ce04b400f808f089601147e2803702ea00bc145947b2396477c03a912c805f11d401740378b02023c22584df027d007e0548013032e00ec1d58173000e00dc07f801f01ea25e201bc067025a16047c880372046010496b843528d24d9431b94c50182050c23a8e751c46112c896828d069600840418398809b54b4225401f82fe02b400f8cf68077001c054801300a6017407f8067025a16040cb803b02e201541fd813f254e069422592c3097a01342da4055825a1604306805f0d4e015400d806d00ea051c20b805b09ce06a203ad4c5018244aa036c067085e477c273814280ab160422592c300aa12ec27082ba80bf160409685b50a7214fc3fd84f5080e04d201dc0a90026065c0038067025a160435f85b5254e5314060803b104247e202ec067025a3e1202dc12d1ce60b448664055825a160422592c3032213849df814280a7001c2c08067086a4d940a184e909b6014a026c04d2989014e22581251095013636b8191061e3a42009c0010126001c2c0812d0896130425f872f002500f61a28416805f4764120848a8027001c2c08093089612cc02684ff22e2001c2c080930896130425f804d007a054c00984ff025a2d5c35585b50d0e014c61990430e6a1f5c10f84d9005e3d3a029c12d00ce16042da91d923dd013601e80070b02024c22584bf002630f45e686ab0062051c13180aa807b001c2c08093089612fc260813f0a36363c35a834522f100de96b93650a7e122a009c58100ce1aac96b4007800e00060008db6801f01b453d400d88d6013423640079b6a003407a8007001e03fc01b8dad09fe053424287610026363c7708cd2806f03d401b805300aa13fc01e40559bd230f45e680571b81014e953842f00bd00f6448851b0c2617f444b40378a32224427f818c801f003404282a6801b36d400680ff001e001c85180a9032e03d47e2816f10fa05fc5ba8d8f0bfa091c1e4826d0e7248da007c00d000e02a407f80f5001e065c43e817f015a2dd40a4826f0a59003e07a82b9183a0524137887b1102059c149400d807a20c401e800f01ea001c0549365086a4e940068037032e37bc95d8055010233f201bc43526ca4b5c04984bf089600dca47400da6ca120496b80a92822407c0068e850d52065c1108840807b003c19d40378a7a03aa007c2a710620a9c07a800701524b5c9b284350ca6120424393a50cc6014c0cb803d00aa00dc72c906f0e8a003c6804055989202b432e8a5e807b02a415380f5007a4b5c21a9365090e014c0cb805501be215202ad36514b2081a029c093097e112c2c48fbb291d00f69189411086615449b280eb1d0a2112009c3c926e1003e3df8414801b024c25f844b057210cc918800d274a173c0b3893f03360a4c1e783fb09d22a9a006c433282252a443b90bb0255001e6c180070026003400080a9001e03fc8518197000200f40d19090807b00045e9400f8fa6063c14f40078026001c0074013801a015402d807d22be00f472b90c120ba1f4c04780a929ae014c0cb805d01ea004c9a88a6323964bdc19f81e100ea026a009d15f0722021c4ca809d23962bc419f83490926265c0458013069e1c5c4cc409d8c2a13a427683dd0686022a04dc0db1f9d022e4ca89a306b6265a03ec05b00fa0152043c51f133e142c151407d8856003202dd023001a015407f861708de4bec3e980a9008a3f14a3e923b217213a40cb91cb067e124c01d80f5002726844cd849d1339)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec1a540ad85523cdc91f861701223c7ca9480ad0bc1036e2f8869e81b3073c273900481af061c35a828124e60fa4a1093370b0a097419a87aa81ab19dc72840d38122112a065c2fb032a0ee479b40c7a55e296474884168037006c96140c1858e0c5205fcc3516b2303480a8c4a817b091c34d40bb865a0f540f640b18ece0862057c14b02aa2ffa01dc06b01f200ea056c187055a185c15485890b0e1b5c2ad85e2814711148aa818b00463cdc09883b9284501760519403028d00863e5858102ae04b4048800700ba051c01085b48157111498a802e80fb0244244848700fa40fc056946481530c4c0308ed080b3153402c40a3a2f21f2a04fc61705d5027601980f70179023e07788e7048e374a043c40700c20094023806b010e480c08183330435021e20380471e3e0ab405b806b010e119c30b808f08ea026c0eb81d509c6046c08384c4813700948c083f704be3d7c1c09076810f101c0128f1f021a011c156809129ba10bc05b806b08de44dca5881070ab646e42f18581055246640438afd23024e0412f821a810f3c7c0438d86811f101c2408049004a0244225804708de185c05c818b011e026c09981d72302533a04dc0bf01ee00cc0e5875b0e7601c41238c26811f2f9c043c061009200940118f1f021a011c21781f10b0e02dc2ad8589088a0ab407b80330572091c03887370eae021c7a48481011e11bc05c8315031646040eb8133039602fc5f6408f890200940118f1f055a0244a6e85890b02111405b806b08ce178c05994232332023c546918104bd023e0e6813303962bf405f8bf0810f101c23f8fba8103027c079403997a235cc6f790151c21001e15380450002402404e834d011e028c05080391512096c7bd80a92396021c9c1908d02d20204003846f0b6a146c2c0809b0e1e3cdc08c833d14122a32003c34d0b4a186422583fb000d021e05491cb15120114050809d069a023c05585a50896138c23a8107010e05d2055c08f008a028454480a923960204051809d069a05a40f4846f09d202aa040c5ab0b6213b404040ad804a077c76840a98002023c54485a90896011405085af08de137c7bd809d069a07d4051809d069a05a40478a890b52112c2d7846f008a028426f85b3015207a4055c17503920cf2054c001011e2a242d4844b008a02842d7846f09be02741a693830236146c04d8f36813b011475c8d8e8137000430c841b1e3a01140509009011e026ca7380b52692008c0ba8131088a1dfa04dd0bf016632ec7688117045600b2049d11d0db60f0479b408b9da201840cc88fe810f00049c184c4810b40a43cb40838cee4662040c02f089501f63298c0880f318541548f311e6e444c03081951ea901d643c887a80030004642406d80da26dc55a84ab155d01b603689b5094a2aca036c49f093a26fa033c925125a1274493405f80b6250c4aa84ab111d016e02d894b094a223202dc49f093a226202bca070dbe2812021c18722aa3ccc0c9851b04a2275a01fc5eb0f4900163478004805309cc89c401f8afa17a4229401b8cee502a00ad0f32641001e090833c800729d449940018002001c05480030b02019c0968015011e3c7402d807c802b000c00d80670152001c0148e4b002a16040338143085e04b42da853f003e19a2014c067025a160428a858e8037000c00d813e80431afc27090050519006e00181350006019c05480070042015c00d85150a2204b42c0842f00ea105c3278029006e00fa014c7e3005100fe00380030b0204b403380210a2214540548057003610bc21a803f00be01d420b8043296246e202bc05702690176096858100f1015e0338515025a160422581910a2210bc03a8057006e17448dc855b061e44aa02bc581025a019c2888515089610bc03a814700ba00bc02b405d942e0e240144057807e019c28a812d085e160403a814700ba10d42888417008600740ad938b23722a4c75a8128807f019c28a812d085e160403a8147086a1444835806d050244ac014c5d123710086001813f000604d401080810006019c00385150a22160409685b5225a10bc21a8407298a03047ba86d70c6e124c01481c900ad00a6426809307be20e4754883a804302040018067000e1454288812d0b0216d42a1912d084251f4958806d0502531420386d70c6e124c04980290036008401f8a4d10990206001858100ce04b4003851500fb16d49538079a98a0304a6e405b80ce516409691371e3a023c2c0867710da214c0d5804d028e3e940ae94530506007402f81290086237c02d4015802a183202fd5130cc901761be879302b5016e419815a808744ac435804280af2184124404386220c24021403f82ee024c225811f00590056356812d0b021c24334815b2716529a001c007000600fc78f80531cee084c36380151b223f1470380571bb2001c709869109fa0f2c9e940579cee3c7c10986c71f8a023c3e98617204636ec237806d0392537457e4053a57639848e5403f867600560298003007e001c153821302d239dc00a8fc5035a545c0228fa500ae472c73492c70c2e11bc0038f1f25764a5c09984f9038e0724233805b00ba1a5c1798ad3139a1294564405d800e3c7c03c8d9480b74aec2408d450d2e13643ef87c300b62be42fc870480b72e7c0fe8cca80af2a241318fc51cee084c0d69517008a) (ReplayFast.packedGroup 6 0x1be00080dd01fe2eac07b806f00f728044d7856313f501be02a89cb0192279202ac55f0ace26aa01ac001001e0fa48148e67016a3dec0c3855d0c3e11bc28a81f125f6006c00980dd10f20b3c01a839501ea034c0a191d526062eac35287150d62162c31c8527091601b476080f9007a165405f81130b26225a01ec987130a12744c7403580360c9c0a1402b80020374092400f8002003c1548f3703160056000861701ca00aa007c0010036061c0a383150002061c061855d1b7200f400980dd1756003c28d807b01f2142c01a80010a1603745d580f9030e157432e801500aa15340378e1080ab197428580551bdd00d66f48e090cba153400ac7ef13e9003e01e8dad000200540c58f3705a6455401183ed1b7200f40a386d900260354233803501ae07349ef81210d8e363c0078aeb155a0d4456c40d78002051c0c591550046005401a84c308ce3cdc1698019007a0ca40e381290ce24ccc2d6841281ab00040c580fb03aa1b1c50580ee80f7146c69b8d311a7634f434684fd0cba1534070403d9b72000400a818725e2446c85193150026037403d80011ef64c5406a803c815f30cc068854d015e302a06ac65d1756142c69e8d3101fe15d42a680f71a1a0434501403d80022eac98a80f7007902be0868b0f08ce2caa03dc00101ba2eac62280311c22000432e91c9030e446c06e8bab1a7603e4080810b1bde282c916945c807b03fc085401b800201840c980b4802b000400a80b500460064237801b007a1b2c2748416807b0244000801b002a3cdc05a846f004a006401181870f7615740a386d90026146c20b92bb006a11142618531233200f4094815f0392071c12186571ff60ce416783f4807b000400a80b508de006c00c8147030e1eec2ae851b082e004c0118f37006a130c8cc92bb00c20374090867107ce4f7c901839f059e2a3201ac091026201eca11401b8002004c00a80b50046006c730846f028e1b6423680d325e2130c203851b270600d4094815f039241ec8238295080900d60008091002a02d423780130046006c978851b01a639840a3867107ce02bc3188035007902be0008091002a02d423780130046006c978851b01a6051c33883e70982398406a803d822236e200dc091088a149c098807b0b15005600081470326062c00a801b007a4bc423780af09d63d2400080dd01fe39840c3911b0db22eac99c80d7007700ec06dc0db140a26bc2b48a0081b7036c4d685651361036e2b38571140502be04892f100264adc78a8f48807b00040c5802a8037000400a818b0326004c06e80ff003600ac97880af0079035e1d68640807b4bc4009803d01e6198a057c019287a105a01ec0012146004c7338143059e0b4414a8339071e4b3a00dc00101ba062c0c9818725fe02cc00d802b8a3611ba00dc001030e051c36c801325e211bc88d814301e6198c00d83e1044636e200dc00101224bc40798663287a032c00d830307ea0cb454640158002062c237851b09d2005401191010196000406e81870316064c237851b09d20054059804908da102405084e71ef64aec0a386d917560c541f091d505d22bf41758263007608dc08f8031203601c200ac001031611bc28d92f108da1024009801502464b8c22440158002064c0a38013030e062c237851b0286399c25f84e908da102420384e71ef6157495d86d9025e00ac00a80010142061c01e8111271a460416883bd06d6305201ec00101ba2eac6ca80af007604b200ad2bb07c247541cc8fd51519004e00081470c3a392c95280150326062c01e80d70a36004c20392e681873dec000403d800200540c58d1b0002392c00a818b007a146c851817b09f218740ab80dd1ef6036406d81490185036e00080151ef6392c0c5803d0a36187406c80dd01fe061c0ab92f12236428c5d580f9023e30cc06d8c4681872eac06194731aa242a47ed40c396a62eaa055c55f0ad6280a01ec00125f600540c58147254a18740ab81871ef6157401e84070156001c0bc908b088a00ba055c00125f600540c9861d02ae051c0c3802b01865194245810707de0c54330809312cd00f600080151ef642740b280ab003a00f2055c001002a051c7bd909d02ae061c2ae800725f6062c725861d0156105c0bc80192116399c22291190b6a0b3c38a8a8c815705941a240158002392c30e80b50046006485b8015019604a409880ab267e2a52055c001097e146c05590ad082d005600080b500c2051c30e8187002a052c8ea8314802b187400a92e6829700040a3861d016a018406b82811c96052c2dc85850146146a0a5c001028e187405a806101ae392c06e82810046061c0a682ed22b6052a0a6c3750715035e000815701ba035c99c942082974f7c28d414780020a940ca8f36814b02940004145800211bc16b82dd2432399a052c0a1206a029204fc0010552027a0a1cf99000104ee06f8396826b3d64000412d80020374839412b95460fe460f412581ee2eaa08fcc391822405462640918122000208ed2c30b69046628880ff14b24d92089c11313f604564fc856513f9044e49184ab093e2ca2088cafd10c25372081c03102034c647f5821e81fb518c8a08e6681f7062c1b640f58776049c0cc40f38c5e2a7a072c617018d0386596928b1655031e2378f7b030e4bec04882a91e623cdc00c80c681bf)) (q (ReplayFast.packedGroup 6 0x2d40bd81b309f2142c9118df2801f003c061833a801f0cec0118001030e03745d580291bde38440e8855d001e36e43db854d0be219743988577048a35cc086896a805300a43a087b1007100a6000802901ba2eac00280310056495c0194039800203740078baa8067000406e8bab1a824c64699402b8f721cfc68e800101ba2eac0028031043e37ba011c011004500a60048cfc8047185c0154005983a001c0028db4803f0b0443984cb149d006e00080650f7644d465d801b01d2386200dc0911cc6446c08e8028800b000400282a701ba00440c38f7b0aba006c0e8801300463fec1f6801f0a2200245d58bed1866311c59c8c3c803f00042378f7b0b1a2eac32e8c33188e0154057854d003e302c378810d15e9008e15380051892006e0008013030e1f4c03481d11f8a2a24029816900460b4c16782d108de071c00d40238002004c0c38f37037606f40dc814500370ce47fd401384b20002008c0ad00010016000801300220014153800901ba2eac61e8bed011a12dc9538c3300561e6c623401580020024011401380020014153801117fa03745d580f925f636e42c681870012197400a8c470bd2004c02a8c330aba302c2a6810d1681004e00087bb226a006c3218012805700040c3800905523cc479b80611481005e0008f7b054d004600082a70c3e00140c3800901ba2eac5fe8db9002201943dd913528c6006c32193eb0cba4c1407c850b0f4246f2008c001000a0a9c30b8c470afa187c6dc8bfd0bce163400480dd175648e402a8c33181615347d78297021a3cdc8b7865d01f2280a002c2a7000a02443e980170022029430b861f0b1a0024544827f05be35140f4817500560cf400d82fc80570244000867709ca1b0c07980d2802f1f4c00b8d4522be021200bc58d002d00a61af8000803b2a4c06940179f8a00041a6846f001205d427484df002e034a002c2a7000a007200bc0010fa6031c00b40239cce0bac79b806116750076000846f0fa6163400e92fb002a3f1426f84e9002e034a002c2a700121e5c00080dd1756091429b915f0c3e179c0118d21000a344a011c0010012187c30b915f004603745d58d8f048a14dc09c87770051008e65c8cd719aa333c29b803e803b00243cb401b861a4202009c66b1409002600482a68023000405a8f3700320b4c72b400f9c224c646f74009801e187c23785151a36000400e80090036003c30f846f00f2061c1f7809f046e3cc402484f925f603745d58f730e6e3c44009901d002235b4605807720523512008c001001e187c00480dd17564bec154801b030e0fbc04f823705d200740098f730e6e1dcc3ab82631b5a000406e8bab00663d0c0088f188027004c6da401d8002004c7bd8d9d000203745d5800f1ef6187c237851500123cc402482a900f2006c0c383ef05d2027c68a80f9046e00cc03887370ee61d5c1318d65000203745d5901d182e14dc81480991b110026000800f0c3e11bc28a8f7b002603745d580090056007401180391a66350480a8d0e8073345468685751a3d008e0008009003a003c97d81331f8a00ac7bd801301ba2eac01c8023008605445828d6c80870004009800f25f63dec00481331f8a061c015801d01ba00e4011855d1842187c02c4023982e05446f68a491ac50076000801b030e051c18a800f25f6187c237851502663f148ea84ac8013000406e8bab01ee00040c3801b001e187c2378f7b0aba00740218009028e01bc1f482e90166008c19a80c0804700040048023001e187c00e806f07d20ba4059807b08de145406e801b030e3dec2ae804310f2017c03a407b8002024c7ff867d0261017e000800f0012008c7bd861f03e24bec535837f026213048ec805e80eb0004007861f003a11bc28a80dd0036061c7bd855d00ea010a037c001001e187c00d8187003a2a2400480cb00de0fbc174406f8002003c30f846f0a2a008c97d80b302f204a2021c00101ba0bb438f810501b500760008263001201247bd8187001e187c237851525f6006c009814701ba007479b804300de0bac11b831526720cd403d90291f8a06b408d872301a619ec049407b975601ec02a8c0a80f700c4586807080df15741f4871f272e036a021c00101ba041443c82ea803b00047bd81870aba003c30f846f0a2a037416780ff10fe225c2b3889480130004048800f0c3e11bc28a92fb0026042406e8e670012032c00e87d300fe010c16882cf01fe04942568179130226344c8897b13060e84a8183550f3e4a22021c001016a003c30f846f25f6010a00ec00100123dec0c3855d001e187c237851525f6004c06e806f01fe049400e406f8122000405a8fc5008a046c08b802d216a034a00ec295095a05e44be898b1aa215347ed40098002399c05a817b1ef6061c2ae800f0c3e11bc28a84f903e24bec00d801301ba2eac814801d0266046c07f812501a603cc0a1800923aa50f401a8237059e27bc03684831d8101560688c46806b01ec02a89ad0ada27e200ec001001e3dec0c3855d0c3e11bc28a80dd006a007438a80ff024a036a00ec001001e0fa405a861f08de145400d8147030e0c5400e80010036130c07a809307320cac391401d800203740098f7b001e187c2378515024a03fc01a93f707d20bb40c3855d25f6034ca1e8009082e0074097837700de25ec4c6856d1311) (ReplayFast.packedGroup 6 0x4644c88910942223a007c00123963f141c2800500023f140058871151200441c391cb08de4aec2ec8ea1001d00460488001000a3f148e5800b10e211bc95d85d9000e4b1c0ae8e77042601fc52b8f7f017206ec007c9771b71002e000800525ae2eac00580071cd222b48e58fc5016e119c274800f258e057478f81c7021a004c2ad8014801f000496b800b1cd222b48e58fc5016e13a42338bab01fe52c42ad800f046e00aa007d2d701fe472c5d584191cf64b5c5d58e6908ce03fc00a400b81220004002801102664b5c5d580170a22072490482ad1e3e06f405b94dd016a006401280490826105c23392bb0016041ca5891b9001e028c57e81771b0e006c1c680b1046e00761318dbf010e000200dc0e31755005e000800500224b5c00b84e909be13ac7a4840f0f960a44233825b0039005e002851b0c264b5c07f8bab002e096c7b68f49085e39eca588e9f0029005e0088179006e146c30992d7002e49dc38a801b06f6085c00ec00509ee03fc5d58125137a02f44d2401b800a05e450492770a361c5496b80ff17560e5c14880471eda0e34217822d0055005e00092d701fe004428d861302f200dc00b94b10036104c21780b71219006e2048b08802f00040028f4923de07c414884f700d90046000800525ae2eac00885150c26143c00b8f49082e03fc00c825b1cce02d400d829109ee00ac44f85db075612b406982ab07ca049c576839a802f0004008851525ae03fc00b85810b0e184c5d5801d085e02dc2ad801f1cf6005200fc51501fe184c0158baa803b001428a92d70a1e3db414884f704b6288c2568b09141227dc38a839e802f000406980110c26143c28a92d7254e005a00dc001000a017200bc001016e11d45d580ff2962122c2ad8649002b03dc00a8a01140a15844fd401581560452008c0010022119c209840f0032399c2e980d309b6041c28d91551efd00460008005012200447a491ef082e07c400c946329ba005408c8021052213dc00b86310cc601b200bd1b9280e4a2c036401580020244002946329ba02d40f8851b22aa070c0e080df002646e42c0829109ee227c526806d13ee0e52009c0010b0e0072008c091002218d407581068023004428d809114b1004604880010016003c96b851108da0ab495394b108124aeca6e91b9014600440488001000a0ab406f80b7299e0c34009829305f20f641cc401381220004002830d01be02c401280b5038604441cd8d8707be365409580bb03110046002829109ee227c1de83de801f0244041400b80021f2c2c084db005d00264dc89bb138626cca4e89c0800b024400082a70012003c00a801301be00442638005027a392c27c861d01ba2eac018809501ee12140058177037a072414080b525e6012411b8071013a1cdc17780a680170004008848501ba2eac07b82a7002a004c0028009027a003c0c3861d0062006c0e5800b003e33640388237002e1f8478b8fb504c60bb41f68ffa802f0244000800f054e004424280dd175603dc72584f9003e1efc258801502ae07440df8005001204f430e801709b1007e00080dd175603dc0088485000a002409e801b019e0bbc153800f002a074472584f90e8a1f6c7da84d904c636e434386912666363a00dc0910002004424280dd175603dc00a800f054e055c0e881bf000a002409e8e4b09f218743ac87570fb61f4426c84b1002f213c6dc40158002004426382a7001e392c27c8005012a002406e8bab02e6005c65c80cd090a1d643ed90fa8023000404882a7001e392c008861d01ba144400d80d903e2061c0ab855d01fe4bec0df8005012a00245d580f7003e13a42758171002a0a0499180df25fe39844f589f1004600ec16a942e803f024400080dd175603dc153800f0022392c288801b030e055c2ae80ff25f606fc0028009027a187400b898b131a264c2e08d3c8023001404a8009002205cc69b801780020014004813d01ba2eac078812c80230004153800f00220a0430e92f3030e005c0e88a8502ae15746dc8de928623822008c0010122003c153815703a206fc004801703e2061c2ae80dd000a04f430e8095175605dc0088029003e282c5428e61005703dc01a4029854e07446d94011812200040048005012a05dc153800f03a204f472580dd175619dc7f6928b10a6105c00c80b50382004200dc001054e061c007861d1c96055c004801a80471b8402b400f801e0a9a008c0f70079003e014802303a2003c0088db90002061c0098ffb061a030c00280dd175600c404480090afa17ac01592050d1a363c019879b0aea4f6425b8297282a3312019c001000a025400480dd175605040208cea805700042be800501ba2eac6f4857527b23bb46b68297282a363a008c023002236da014c023002236dc01480c31b3500a604880010012008c00980df226e179c0618187002215740e88005001e022406e8bab26321e6c2a687b30f6e12cc0d7873101a603cc3318db90cba013c0158f8d0aee2b7c6c78533046e043c0b68a188047008c68d40158002518c00c82a501ba104420b8467002a4cdc1048b448047008c06180291b3e000400280dd175600c40158137211d008e06180228057002466940298052000406e8bab02060012014c0c30012334400080dd175603e400280c3006204dc04b87450e8e33647898f670092))) (q (q (ReplayFast.packedGroup 5 0x4002801108d60024237842f24723d2403e86190cb6011c96b8019004201cc00d81ff0b62018c4bb86f90135006e0008005003d0066002800908de004400e86190cb6011c96b90570016003c1ea809b227e16c44bb4015a5ae005400bc0052a222eaa00ac00108d610bc0f88001000a11ac96b825b08de004430c8009085e48e400a92bb10690056000800504b6105c00c8ed1061619ac4f640118002001423592d7002200242378623002a0064022840928c602d476884f705224e9c0738fa30e26005c93b8022802f0bec00d4015800a002400e846b25ae00442378623085e105c75d8015051e2a24095801706120bec474801b800a04ac1478bab24ee3e8c38980e32329005e73c88e8802b0244000800500120074235842f082e3aec0088017016a399c768822b061600b473c8fe50142005200bc001000a0024008846f0c464b5c5d5806300360c241f282b11e6e005c01284f70522008c58094c0804b00040028fc5258e058c045402381224c0c09d401b800a007423786231cf20c5400b80010df2009a00bc005012247b4327804a80230014000800908de188c0238f49002e004400e801b1cf20084011802500c63d7c18a8381071e009e9a3872507863cda012c001012203f2011c07308ee0fc406240218002001410d907703b63b4200dc001000a0c2c17c90771da100460008005002e3d24023846b001211bc21792390022007400d80a10526007e5288f5f1da1006e000801b03ca518a00ec001000a02a200dc00101220c5403194e7046a3f948a040118002001400b8f49008e0024235842f25ae2eac186830b1d763b44012907706f20ca40084017800a3d24235842f25ae541473d8ebb001639c496b8bab002303dc008400f800a000400580091da1002e0008063044a399a004c0910002001496b8bab0016003c004846b055a11bc05b8017046e096ca828e7107aa097c7a48a81065a062c0eb8133070a041c7bf844b0ba6399c024801d227d005e00280010122002c004813f001e005c0238f49299e006c7be8ff105263cd4192903922aa4e740eb80eb02ed006e0008091002e011c0048f1f001604347a4846f027e0ab4a6782f907c6086c83b80fb2726077405a8e6701be06e407585d30732009c0264017800a002c09f800f09ee0004004800b1ef63c7c00792d7000207c409f801700020244002813f055a2eac93b8a0b1cd64a2c0ea818b01be038c1489194802f001414888e880130244002800b027e21c400792d7175603fc07b8017150a49dc086866b25160c24a6e829109ee00244d2401780024b5c5d5800b1ef603dc07f81f10021005614884f711d1) (ReplayFast.packedGroup 4 0x9e0028d7a804b00146c34023800a3dd2010c005070d007e05b8000803b0014147401b800a371a00ac17502ca3ce2005c1f10001000e09a8bab002a346c0358247000200147bd81f10012006c00e88c900163a0473880031115007600080051ef607c40048407003e002c7408e7104be0cb43d7805b00ce119c1628952803700047bd81f10012006c203801d003f2334465849b093e1274467887f11ae1454505401d800a002c7ba8e811ce201b200dc00511923dd447240198002011c2178081237900560028d82802300146ec400f800a376a004c001000a003c00a8f6d08ce00247bd8011008e3d2400c92d7151a002c7388a8d1e924a5c48b87630abe4cd200cd2771cf6008200ac001000a003c00d851500324b5c12d80091ef6004400a8baa80370004002801925ae096c0048f7b00222eac5468a0b00550066000800525ae096c0048f7b0022003c233840f00324aec8984019800a119c12d80110e3644c200ac0ff0055004600093990aba018c733400f80020014004846f00224b5c235842f0c32006c00a8019003a196c02392391756091c41a90570016003c1ea809b227e16c414382fb01d9006600080050c3248e45d5825b048e20d493b92bb14160d4a00ac005001211bc00886190036361c00c8014803702440df40198122)) (q (ReplayFast.packedGroup 3 0x5c004800f001a101c926853d0a8a030c0058fc5002a46e2000c01700060684007800d001204d454480231f8a00645d584670c260004029802500420012007c0c30032006c09a8bab00a2002400b8a8904c6001c00c8533002229740074017802e00b400cc003026a068407f81351756000c07c800900323a04061888b113208a42038895111a15942538158803304d45d5800301f2091c43f4017800604d45d59085026a2eac00b80190062091c00d4017806204d400b4031800604d45d58f570061006600c840a80633b740014005800a023a017c09100fd00b60028c2680031764000402b800a5512014c0051299) (q (ReplayFast.packedGroup 2 0x7c74881351512008c7e28007000606845d580f9000a00a400e80ff02c60e4c0098001213e036a002c0030012005c5448fc5000e00640d0924d0422009c005802f000211bc002851b0e2253f419e400b800604d45d580f9001e005c7e28a89003206846b780ff00a60094010802b0cba273a002c0030342) (ReplayFast.packedGroup 0 0x54e030c0048017001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28841 : (runProg 6 (evenMask 217) (s28841,get4 s28841 0) p28841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h47 h52 h72 h74 h85 h98 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6429 u21 21) u47 47) u85 85) u111 111)
  have u89 := (R (R (R (R Z6430 u21 21) u47 47) u85 85) u111 111)
  have u59 := (R (R (R (R Z6431 u21 21) u47 47) u85 85) u111 111)
  have u123 := (R (R (R (R Z6432 u21 21) u47 47) u85 85) u111 111)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3839,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z916,Z5047,Z916,Z916⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6946 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2874,(R (R Z7811 u47 47) u111 111),Z2874,Z2874⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4736 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1136,Z5387,Z1136,Z1136⟩,⟨Z2117,(R (R Z7099 u21 21) u85 85),Z2117,Z2117⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4819 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5761 u36 36),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2449,(R (R Z7391 u47 47) u111 111),Z2449,Z2449⟩,Z3283⟩,⟨⟨Z727,Z4909,Z727,Z727⟩,⟨Z1537,Z6782,Z1537,Z1537⟩,⟨(R u101 Z2729 101),(R (R Z7572 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3982 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z5091,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1801,(R (R Z6969 u21 21) u85 85),Z1801,Z1801⟩,(R Z2906 u116 116)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4754 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1180,Z5441,Z1180,Z1180⟩,⟨(R u44 Z2229 44),Z7143,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3186⟩,⟨⟨Z654,(R (R Z4846 u8 8) u72 72),Z654,Z654⟩,⟨(R u27 Z1404 27),Z5804,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2487 u108 108),(R (R Z7422 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3310⟩,⟨⟨Z777,Z4934,Z777,Z777⟩,⟨(R u27 Z1554 27),(R (R Z6806 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2780,(R (R Z7604 u21 21) u85 85),Z2780,Z2780⟩,Z3596⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4054,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1003,(R Z5154 u36 36),Z1003,Z1003⟩,⟨(R u37 Z1885 37),Z7025,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4785 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1208,Z5596,Z1208,Z1208⟩,⟨(R u101 Z2320 101),Z7311,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3205⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1483,Z5863,Z1483,Z1483⟩,⟨Z2585,Z7486,Z2585,Z2585⟩,Z3372⟩,⟨⟨Z810,Z4964,Z810,Z810⟩,⟨(R u91 Z1597 91),Z6850,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2811,(R (R Z7638 u47 47) u111 111),Z2811,Z2811⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u116 116),Z5282,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7071,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3091⟩,⟨⟨(R u91 Z548 91),(R (R Z4801 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1245,(R Z5709 u36 36),Z1245,Z1245⟩,⟨Z2361,Z7344,Z2361,Z2361⟩,Z3266⟩,⟨⟨Z701,(R (R Z4888 u8 8) u72 72),Z701,Z701⟩,⟨Z1510,(R (R Z6735 u21 21) u85 85),Z1510,Z1510⟩,⟨(R u52 Z2649 52),Z7531,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3441⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5022,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1643,(R (R Z6896 u47 47) u111 111),Z1643,Z1643⟩,⟨(R Z2856 u103 103),Z7721,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,Z5054,Z922,Z922⟩,⟨(R u98 Z1753 98),Z6953,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2878 52),(R (R Z7835 u47 47) u111 111),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4740 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1140,Z5400,Z1140,Z1140⟩,⟨(R u98 Z2160 98),(R (R Z7105 u21 21) u85 85),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z3166⟩,⟨⟨Z618,(R (R Z4823 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1379 91),(R Z5775 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2453 44),Z7402,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3291⟩,⟨⟨Z751,Z4915,Z751,Z751⟩,⟨Z1541,Z6790,Z1541,Z1541⟩,⟨(R u101 Z2740 101),(R (R Z7579 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3998 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),(R Z5117 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6983,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2911 u116 116)⟩,⟨⟨Z300,(R (R (R Z4758 u8 8) u36 36) u72 72),Z300,Z300⟩,⟨Z1184,Z5462,Z1184,Z1184⟩,⟨(R u44 Z2236 44),Z7160,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3193⟩,⟨⟨Z665,(R (R Z4852 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1423 91),Z5825,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2523 121),Z7435,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3315⟩,⟨⟨Z784,Z4945,Z784,Z784⟩,⟨(R u27 Z1564 27),(R (R Z6812 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2786,(R (R Z7610 u21 21) u85 85),Z2786,Z2786⟩,Z3614⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,⟨(R u52 Z1009 52),Z5178,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1903 101),(R (R Z7030 u47 47) u111 111),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z478 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1224 u8 8),Z5630,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2341,Z7318,Z2341,Z2341⟩,Z3209⟩,⟨⟨(R u10 Z682 10),(R (R Z4872 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R (R Z1498 u85 85) u89 89),Z6715,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2594,(R (R Z7493 u21 21) u85 85),Z2594,Z2594⟩,Z3378⟩,⟨⟨Z819,Z4985,Z819,Z819⟩,⟨Z1620,Z6860,Z1620,Z1620⟩,⟨Z2827,Z7657,Z2827,Z2827⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4578 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z5350,Z1108,Z1108⟩,⟨(R (R Z2058 u102 102) u103 103),Z7079,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨(R u91 Z557 91),(R (R Z4805 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u72 72),(R Z5714 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2368,Z7364,Z2368,Z2368⟩,Z3270⟩,⟨⟨Z711,(R (R Z4894 u8 8) u72 72),Z711,Z711⟩,⟨Z1515,Z6742,Z1515,Z1515⟩,⟨(R u52 Z2656 52),Z7537,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3469⟩,⟨⟨Z890,Z5027,Z890,Z890⟩,⟨Z1647,Z6921,Z1647,Z1647⟩,⟨(R u52 Z2860 52),(R (R Z7782 u47 47) u111 111),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z927,Z5073,Z927,Z927⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6958,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2889,(R (R Z7846 u47 47) u111 111),Z2889,Z2889⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4744 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1144 u85 85),Z5405,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2179 44),(R (R Z7113 u47 47) u111 111),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3174⟩,⟨⟨Z639,(R (R Z4827 u8 8) u72 72),Z639,Z639⟩,⟨(R u91 Z1388 91),(R Z5782 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2476,(R (R Z7411 u21 21) u85 85),Z2476,Z2476⟩,Z3300⟩,⟨⟨Z758,Z4919,Z758,Z758⟩,⟨Z1545,Z6795,Z1545,Z1545⟩,⟨Z2764,(R (R Z7585 u21 21) u85 85),Z2764,Z2764⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4014 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z5124,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1848 98),Z7003,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2932 121)⟩,⟨⟨Z326,(R (R Z4762 u8 8) u72 72),Z326,Z326⟩,⟨(R Z1196 u85 85),Z5474,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7165 u47 47) u111 111),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3197⟩,⟨⟨Z670,(R (R Z4858 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1427 91),Z5849,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2537 u97 97),(R (R Z7456 u47 47) u111 111),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3326⟩,⟨⟨(R Z798 u8 8),Z4949,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z6817 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2794,(R (R Z7621 u21 21) u85 85),Z2794,Z2794⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4178,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,Z5188,Z1026,Z1026⟩,⟨(R u37 Z1962 37),Z7056,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z483 10),(R (R Z4793 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1229,Z5647,Z1229,Z1229⟩,⟨(R Z2350 u38 38),(R (R Z7323 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3239⟩,⟨⟨Z686,(R (R Z4878 u8 8) u72 72),Z686,Z686⟩,⟨Z1502,Z6720,Z1502,Z1502⟩,⟨Z2632,(R (R Z7499 u21 21) u85 85),Z2632,Z2632⟩,Z3385⟩,⟨⟨Z826,(R Z5013 u36 36),Z826,Z826⟩,⟨Z1628,(R (R Z6875 u47 47) u111 111),Z1628,Z1628⟩,⟨Z2834,Z7665,Z2834,Z2834⟩,Z3726⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4710,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1112,Z5370,Z1112,Z1112⟩,⟨(R (R Z2063 u72 72) u102 102),Z7087,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z576 10),(R (R Z4809 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u10 Z1321 10),Z5736,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2377 u102 102),(R (R Z7372 u47 47) u111 111),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3274⟩,⟨⟨(R Z718 u74 74),(R (R Z4900 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1526,Z6768,Z1526,Z1526⟩,⟨(R u52 Z2665 52),Z7555,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3483⟩,⟨⟨Z905,Z5034,Z905,Z905⟩,⟨Z1651,Z6931,Z1651,Z1651⟩,⟨(R u52 Z2864 52),(R (R Z7789 u47 47) u111 111),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3888,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z5082,Z932,Z932⟩,⟨Z1765,(R (R Z6963 u21 21) u85 85),Z1765,Z1765⟩,Z2899⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4748 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1154,Z5415,Z1154,Z1154⟩,⟨(R (R (R Z2221 u108 108) u111 111) u123 123),Z7126,(R (R (R Z2221 u108 108) u111 111) u123 123),(R (R (R Z2221 u108 108) u111 111) u123 123)⟩,Z3180⟩,⟨⟨Z647,(R (R Z4838 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1399 27),Z5789,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2483 u108 108) u111 111),(R (R Z7417 u21 21) u85 85),(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3306⟩,⟨⟨(R Z773 u111 111),Z4926,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1549,(R (R Z6801 u47 47) u111 111),Z1549,Z1549⟩,⟨(R Z2776 u38 38),(R (R Z7599 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4034 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z5144,Z992,Z992⟩,⟨(R u37 Z1879 37),Z7008,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4767 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1201,Z5577,Z1201,Z1201⟩,⟨(R Z2299 u47 47),(R (R Z7294 u21 21) u85 85),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3201⟩,⟨⟨Z674,(R (R (R Z4863 u8 8) u36 36) u72 72),Z674,Z674⟩,⟨Z1446,Z5853,Z1446,Z1446⟩,⟨(R u98 Z2573 98),Z7476,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3353⟩,⟨⟨Z804,Z4959,Z804,Z804⟩,⟨(R u91 Z1590 91),(R (R Z6824 u47 47) u111 111),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2803 u102 102),(R (R (R (R Z7626 u21 21) u47 47) u85 85) u111 111),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4430 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u116 116),Z5192,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2011,Z7065,Z2011,Z2011⟩,Z2998⟩,⟨⟨(R u27 Z531 27),(R (R Z4797 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1236,(R Z5670 u36 36),Z1236,Z1236⟩,⟨(R Z2355 u38 38),Z7332,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R u10 Z690 10),(R (R Z4884 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1506,Z6728,Z1506,Z1506⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7507 u47 47) u111 111),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3415⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R Z5017 u36 36),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1635,Z6887,Z1635,Z1635⟩,⟨Z2841,(R (R Z7679 u47 47) u111 111),Z2841,Z2841⟩,Z3743⟩⟩,⟨⟨⟨Z182,Z4730,Z182,Z182⟩,⟨Z1132,(R Z5378 u36 36),Z1132,Z1132⟩,⟨(R u121 Z2102 121),Z7093,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4813 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1344,Z5748,Z1344,Z1344⟩,⟨Z2435,Z7386,Z2435,Z2435⟩,Z3279⟩,⟨⟨(R Z723 u74 74),Z4904,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1533,Z6777,Z1533,Z1533⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7566,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3495⟩,⟨⟨Z909,Z5042,Z909,Z909⟩,⟨Z1655,Z6938,Z1655,Z1655⟩,⟨(R u52 Z2870 52),(R (R Z7803 u47 47) u111 111),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z918,Z5048,Z918,Z918⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6948,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2875,Z7816,Z2875,Z2875⟩⟩,⟨⟨Z191,(R (R Z4737 u8 8) u72 72),Z191,Z191⟩,⟨Z1137,Z5390,Z1137,Z1137⟩,⟨(R u44 (R u10 Z2121 10) 44),(R (R Z7101 u21 21) u85 85),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4820 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z5765 u36 36),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2450,Z7395,Z2450,Z2450⟩,Z3284⟩,⟨⟨Z729,Z4910,Z729,Z729⟩,⟨Z1538,Z6784,Z1538,Z1538⟩,⟨(R u101 Z2732 101),(R (R (R (R Z7573 u21 21) u47 47) u85 85) u111 111),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),(R Z5092 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,(R (R Z6970 u21 21) u85 85),Z1811,Z1811⟩,(R Z2907 u116 116)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4755 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1181,Z5443,Z1181,Z1181⟩,⟨(R u44 Z2230 44),Z7149,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3187⟩,⟨⟨Z656,(R (R Z4847 u8 8) u72 72),Z656,Z656⟩,⟨Z1420,Z5811,Z1420,Z1420⟩,⟨(R u57 Z2493 57),Z7425,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3312⟩,⟨⟨Z778,Z4935,Z778,Z778⟩,⟨(R u27 Z1558 27),(R (R Z6807 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2781,(R (R Z7606 u21 21) u85 85),Z2781,Z2781⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z1004 52),Z5174,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7026,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4786 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1210,Z5601,Z1210,Z1210⟩,⟨(R u101 Z2322 101),Z7312,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3206⟩,⟨⟨Z679,(R (R Z4868 u8 8) u72 72),Z679,Z679⟩,⟨(R (R Z1494 u85 85) u89 89),Z5869,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u98 Z2586 98),(R (R Z7489 u21 21) u85 85),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3373⟩,⟨⟨Z813,Z4965,Z813,Z813⟩,⟨(R u91 Z1598 91),(R (R Z6851 u47 47) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2813,Z7652,Z2813,Z2813⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5292,Z1095,Z1095⟩,⟨(R (R Z2036 u8 8) u36 36),Z7073,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R (R (R Z3099 u108 108) u116 116) u123 123)⟩,⟨⟨(R u91 Z550 91),(R (R Z4802 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1248 u72 72),(R Z5710 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2362,Z7347,Z2362,Z2362⟩,Z3267⟩,⟨⟨Z705,(R (R Z4889 u8 8) u72 72),Z705,Z705⟩,⟨Z1511,Z6736,Z1511,Z1511⟩,⟨(R u52 Z2651 52),Z7533,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3443⟩,⟨⟨Z883,Z5023,Z883,Z883⟩,⟨Z1644,Z6898,Z1644,Z1644⟩,⟨(R Z2857 u103 103),Z7770,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z5055,Z924,Z924⟩,⟨(R u98 Z1754 98),(R (R Z6954 u47 47) u111 111),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2879,(R (R Z7836 u47 47) u111 111),Z2879,Z2879⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1141,Z5401,Z1141,Z1141⟩,⟨(R (R Z2166 u74 74) u108 108),Z7109,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3167⟩,⟨⟨Z619,(R (R Z4824 u8 8) u72 72),Z619,Z619⟩,⟨(R u91 Z1380 91),(R Z5776 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2454 44),Z7403,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3293⟩,⟨⟨Z752,Z4916,Z752,Z752⟩,⟨Z1542,Z6792,Z1542,Z1542⟩,⟨(R Z2748 u85 85),(R (R Z7580 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4002 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z5121,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1815 u97 97),Z6986,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z322 u8 8),(R (R Z4759 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1193,(R Z5469 u36 36),Z1193,Z1193⟩,⟨(R u44 Z2239 44),Z7161,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3194⟩,⟨⟨Z666,(R (R Z4855 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1424 91),Z5844,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2525 121),Z7438,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3316⟩,⟨⟨Z787,Z4946,Z787,Z787⟩,⟨(R u27 Z1565 27),(R (R (R (R Z6813 u21 21) u47 47) u85 85) u111 111),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2788,(R (R Z7611 u21 21) u85 85),Z2788,Z2788⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4150 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,Z5180,Z1016,Z1016⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z7034,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z480 10),(R (R Z4790 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1225 u8 8),Z5635,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2342,Z7319,Z2342,Z2342⟩,Z3210⟩,⟨⟨(R u10 Z683 10),(R (R Z4873 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6716,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u52 Z2597 52),(R (R Z7495 u21 21) u85 85),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3380⟩,⟨⟨Z822,Z4986,Z822,Z822⟩,⟨Z1621,Z6861,Z1621,Z1621⟩,⟨Z2829,Z7658,Z2829,Z2829⟩,Z3692⟩⟩,⟨⟨⟨Z141,Z4658,Z141,Z141⟩,⟨Z1109,Z5354,Z1109,Z1109⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7082 u21 21) u85 85),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨(R u91 Z558 91),(R (R Z4806 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1252 u72 72),(R Z5715 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2371,(R (R Z7365 u47 47) u111 111),Z2371,Z2371⟩,Z3271⟩,⟨⟨Z712,(R (R Z4895 u8 8) u72 72),Z712,Z712⟩,⟨Z1517,(R (R Z6743 u47 47) u111 111),Z1517,Z1517⟩,⟨(R u52 Z2658 52),(R (R Z7541 u47 47) u111 111),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3470⟩,⟨⟨Z896,Z5028,Z896,Z896⟩,⟨Z1648,Z6923,Z1648,Z1648⟩,⟨Z2861,Z7784,Z2861,Z2861⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z5074,Z929,Z929⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6959 u21 21) u85 85),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2893,(R (R Z7847 u47 47) u111 111),Z2893,Z2893⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4745 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1145 u85 85),Z5408,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2217 u108 108) u111 111) u123 123),Z7115,(R (R (R Z2217 u108 108) u111 111) u123 123),(R (R (R Z2217 u108 108) u111 111) u123 123)⟩,Z3175⟩,⟨⟨Z640,(R (R Z4831 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1390 91),(R Z5783 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2477,(R (R Z7412 u21 21) u85 85),Z2477,Z2477⟩,Z3301⟩,⟨⟨Z761,Z4920,Z761,Z761⟩,⟨Z1546,Z6797,Z1546,Z1546⟩,⟨Z2766,(R (R Z7586 u21 21) u85 85),Z2766,Z2766⟩,Z3572⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4018 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z982 91),Z5125,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1851,(R (R Z7004 u47 47) u111 111),Z1851,Z1851⟩,(R u121 Z2933 121)⟩,⟨⟨Z343,(R (R Z4764 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1197 u85 85),Z5478,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2276,(R (R Z7166 u47 47) u111 111),Z2276,Z2276⟩,Z3198⟩,⟨⟨Z671,(R (R (R Z4860 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨(R u91 Z1428 91),Z5850,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,Z7458,Z2541,Z2541⟩,Z3341⟩,⟨⟨(R Z799 u8 8),Z4953,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1584 91),Z6820,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,(R (R Z7622 u21 21) u85 85),Z2797,Z2797⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4210,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1027,Z5189,Z1027,Z1027⟩,⟨(R u37 Z1970 37),Z7057,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z484 10),(R (R Z4794 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1231,Z5650,Z1231,Z1231⟩,⟨(R Z2351 u38 38),(R (R (R (R Z7327 u21 21) u47 47) u85 85) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3246⟩,⟨⟨Z687,(R (R Z4879 u8 8) u72 72),Z687,Z687⟩,⟨Z1503,Z6722,Z1503,Z1503⟩,⟨Z2636,Z7503,Z2636,Z2636⟩,Z3386⟩,⟨⟨(R Z827 u72 72),(R Z5014 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1629,(R (R Z6876 u47 47) u111 111),Z1629,Z1629⟩,⟨Z2836,(R (R Z7673 u47 47) u111 111),Z2836,Z2836⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4714,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1113,Z5372,Z1113,Z1113⟩,⟨(R u121 Z2093 121),Z7089,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z577 10),(R (R Z4810 u8 8) u72 72),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u10 Z1324 10),Z5737,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2379 u102 102),Z7374,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3275⟩,⟨⟨(R Z719 u74 74),(R (R Z4901 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1527,Z6770,Z1527,Z1527⟩,⟨(R u52 (R Z2668 u36 36) 52),(R (R Z7558 u47 47) u111 111),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3489⟩,⟨⟨Z906,Z5035,Z906,Z906⟩,⟨Z1652,(R (R Z6933 u21 21) u85 85),Z1652,Z1652⟩,⟨(R u52 Z2865 52),(R (R Z7790 u47 47) u111 111),(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3891,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,Z5083,Z933,Z933⟩,⟨(R Z1787 u36 36),(R (R Z6965 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2900⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4749 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1156,Z5417,Z1156,Z1156⟩,⟨(R u44 Z2224 44),Z7139,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3181⟩,⟨⟨Z648,(R (R Z4842 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1400 27),Z5790,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2484 u108 108) u111 111),(R (R (R (R Z7418 u21 21) u47 47) u85 85) u111 111),(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3307⟩,⟨⟨(R Z774 u111 111),Z4928,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1550,Z6803,Z1550,Z1550⟩,⟨(R Z2777 u38 38),(R (R (R (R Z7600 u21 21) u47 47) u85 85) u111 111),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3586⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4038 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u52 Z999 52),Z5145,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1880 37),Z7014,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z352 u103 103),(R (R Z4778 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1202,Z5587,Z1202,Z1202⟩,⟨(R u101 Z2307 101),Z7301,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3202⟩,⟨⟨Z675,(R (R (R Z4864 u8 8) u36 36) u72 72),Z675,Z675⟩,⟨(R (R Z1469 u21 21) u25 25),Z5854,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2574,(R (R Z7480 u47 47) u111 111),Z2574,Z2574⟩,Z3355⟩,⟨⟨Z806,Z4960,Z806,Z806⟩,⟨(R u91 Z1591 91),Z6826,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2804 u102 102),(R (R Z7631 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4458,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1038 u116 116),Z5199,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z2032 u36 36) u38 38),Z7066,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z3052⟩,⟨⟨(R u91 Z541 91),(R (R Z4798 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,Z5677,Z1238,Z1238⟩,⟨Z2356,Z7334,Z2356,Z2356⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z691,(R (R Z4885 u8 8) u72 72),Z691,Z691⟩,⟨Z1507,Z6729,Z1507,Z1507⟩,⟨(R (R Z2644 u116 116) u123 123),Z7509,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3417⟩,⟨⟨(R u65 Z859 65),(R Z5018 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1640,(R (R Z6888 u21 21) u85 85),Z1640,Z1640⟩,⟨Z2845,(R (R Z7680 u47 47) u111 111),Z2845,Z2845⟩,Z3745⟩⟩,⟨⟨⟨Z187,(R (R Z4733 u8 8) u72 72),Z187,Z187⟩,⟨Z1133,(R Z5379 u36 36),Z1133,Z1133⟩,⟨(R u121 Z2106 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z596,(R (R Z4814 u8 8) u72 72),Z596,Z596⟩,⟨Z1348,Z5749,Z1348,Z1348⟩,⟨(R u44 Z2446 44),Z7387,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3280⟩,⟨⟨Z724,Z4905,Z724,Z724⟩,⟨Z1534,Z6779,Z1534,Z1534⟩,⟨Z2700,(R (R Z7567 u21 21) u85 85),Z2700,Z2700⟩,Z3496⟩,⟨⟨Z910,Z5043,Z910,Z910⟩,⟨Z1656,Z6940,Z1656,Z1656⟩,⟨(R u52 Z2871 52),Z7806,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z920,Z5051,Z920,Z920⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6950,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2876 52),Z7817,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4738 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1138,Z5394,Z1138,Z1138⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R (R (R Z7102 u21 21) u47 47) u85 85) u111 111),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z3155⟩,⟨⟨(R Z616 u108 108),(R (R Z4821 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1363 27),(R Z5771 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2451,(R (R Z7398 u21 21) u85 85),Z2451,Z2451⟩,Z3285⟩,⟨⟨Z732,Z4912,Z732,Z732⟩,⟨Z1539,Z6787,Z1539,Z1539⟩,⟨(R u101 Z2734 101),(R (R Z7575 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3990 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z5098,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6973,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2908 u116 116)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4756 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1182,Z5452,Z1182,Z1182⟩,⟨(R u44 Z2233 44),Z7151,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3188⟩,⟨⟨Z657,(R (R Z4850 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1421 91),Z5812,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),Z7426,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩,⟨⟨Z780,Z4937,Z780,Z780⟩,⟨(R u27 Z1559 27),(R (R Z6809 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2783,(R (R (R (R Z7607 u21 21) u47 47) u85 85) u111 111),Z2783,Z2783⟩,Z3604⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4082 u36 36),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u52 Z1005 52),Z5175,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1901 101),(R (R Z7028 u47 47) u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4787 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1216,Z5606,Z1216,Z1216⟩,⟨(R Z2325 u111 111),(R (R Z7315 u47 47) u111 111),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3207⟩,⟨⟨Z680,(R (R Z4869 u8 8) u72 72),Z680,Z680⟩,⟨(R (R Z1495 u85 85) u89 89),Z5870,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u98 Z2587 98),(R (R Z7490 u21 21) u85 85),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3375⟩,⟨⟨Z815,(R Z4969 u36 36),Z815,Z815⟩,⟨Z1606,Z6853,Z1606,Z1606⟩,⟨Z2815,Z7654,Z2815,Z2815⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1106,Z5323,Z1106,Z1106⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7076,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1249,(R Z5712 u36 36),Z1249,Z1249⟩,⟨Z2365,Z7351,Z2365,Z2365⟩,Z3268⟩,⟨⟨Z706,(R (R Z4890 u8 8) u72 72),Z706,Z706⟩,⟨Z1513,Z6737,Z1513,Z1513⟩,⟨(R u52 Z2652 52),(R (R Z7534 u47 47) u111 111),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3446⟩,⟨⟨Z887,Z5024,Z887,Z887⟩,⟨Z1645,(R (R Z6919 u21 21) u85 85),Z1645,Z1645⟩,⟨(R Z2858 u103 103),(R (R Z7771 u47 47) u111 111),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,(R Z5063 u36 36),Z925,Z925⟩,⟨(R u98 Z1758 98),Z6956,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2887,Z7840,Z2887,Z2887⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4742 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1142 u85 85),Z5403,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2170,Z7110,Z2170,Z2170⟩,Z3172⟩,⟨⟨Z621,(R (R Z4825 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1381 91),(R Z5779 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2455,(R (R Z7406 u47 47) u111 111),Z2455,Z2455⟩,Z3294⟩,⟨⟨Z753,Z4917,Z753,Z753⟩,⟨Z1543,(R (R Z6793 u21 21) u85 85),Z1543,Z1543⟩,⟨Z2753,(R (R Z7582 u21 21) u85 85),Z2753,Z2753⟩,Z3563⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4006 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z977 91),Z5122,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6990,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z323 u8 8),(R (R Z4760 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,(R Z5471 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2242 44),Z7162,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3195⟩,⟨⟨Z668,(R (R Z4856 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1425 91),Z5845,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),(R (R Z7439 u47 47) u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3317⟩,⟨⟨Z789,Z4947,Z789,Z789⟩,⟨(R u27 Z1570 27),(R (R Z6815 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2790,(R (R (R (R Z7618 u21 21) u47 47) u85 85) u111 111),Z2790,Z2790⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4154,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,Z5184,Z1018,Z1018⟩,⟨(R u37 Z1959 37),Z7036,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z481 10),(R (R Z4791 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1227 u8 8),Z5636,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2345,(R (R Z7320 u21 21) u85 85),Z2345,Z2345⟩,Z3211⟩,⟨⟨(R u10 Z684 10),(R (R Z4874 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1500,Z6717,Z1500,Z1500⟩,⟨(R u52 Z2600 52),(R (R (R (R Z7496 u21 21) u47 47) u85 85) u111 111),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3382⟩,⟨⟨(R Z824 u72 72),Z4989,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1622,(R (R Z6869 u47 47) u111 111),Z1622,Z1622⟩,⟨Z2830,(R (R Z7662 u47 47) u111 111),Z2830,Z2830⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4662,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1110,Z5359,Z1110,Z1110⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7083,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u57 Z3106 57)⟩,⟨⟨Z560,(R (R Z4807 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1253 u72 72),Z5734,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2374,Z7367,Z2374,Z2374⟩,Z3272⟩,⟨⟨Z713,(R (R Z4898 u8 8) u72 72),Z713,Z713⟩,⟨Z1518,(R (R Z6766 u21 21) u85 85),Z1518,Z1518⟩,⟨(R u52 Z2660 52),(R (R Z7552 u47 47) u111 111),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3472⟩,⟨⟨Z898,Z5029,Z898,Z898⟩,⟨Z1649,(R (R Z6927 u47 47) u111 111),Z1649,Z1649⟩,⟨Z2862,Z7785,Z2862,Z2862⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z930,Z5075,Z930,Z930⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6960 u21 21) u85 85),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2894,(R (R Z7848 u47 47) u111 111),Z2894,Z2894⟩⟩,⟨⟨Z247,(R (R Z4746 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1146 u85 85),Z5409,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2219 u108 108) u111 111) u123 123),Z7119,(R (R (R Z2219 u108 108) u111 111) u123 123),(R (R (R Z2219 u108 108) u111 111) u123 123)⟩,Z3176⟩,⟨⟨Z643,(R (R Z4834 u8 8) u72 72),Z643,Z643⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5785 u36 36),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2481,(R (R Z7414 u21 21) u85 85),Z2481,Z2481⟩,Z3302⟩,⟨⟨Z764,Z4924,Z764,Z764⟩,⟨Z1547,Z6798,Z1547,Z1547⟩,⟨Z2771,(R (R Z7587 u21 21) u85 85),Z2771,Z2771⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4022 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z5136,Z985,Z985⟩,⟨(R u98 Z1857 98),Z7006,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4765 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1198 u85 85),Z5485,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2284 37),Z7170,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3199⟩,⟨⟨(R u10 Z672 10),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1429 91),Z5851,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2552 52),Z7465,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3351⟩,⟨⟨(R Z802 u8 8),Z4957,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),Z6821,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2800 u102 102),(R (R (R (R Z7624 u21 21) u47 47) u85 85) u111 111),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4214 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,Z5190,Z1029,Z1029⟩,⟨(R u37 Z1971 37),Z7059,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z485 10),(R (R Z4795 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1232,Z5656,Z1232,Z1232⟩,⟨(R Z2353 u38 38),(R (R Z7330 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R u10 Z688 10),(R (R Z4880 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1504,Z6725,Z1504,Z1504⟩,⟨Z2639,Z7504,Z2639,Z2639⟩,Z3390⟩,⟨⟨(R Z828 u72 72),(R Z5015 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1630,(R (R Z6877 u47 47) u111 111),Z1630,Z1630⟩,⟨Z2837,Z7675,Z2837,Z2837⟩,Z3737⟩⟩,⟨⟨⟨Z176,Z4722,Z176,Z176⟩,⟨Z1114,(R Z5376 u36 36),Z1114,Z1114⟩,⟨(R u121 Z2096 121),(R (R Z7090 u47 47) u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4811 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u10 Z1327 10),Z5744,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2380 u102 102),Z7375,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3276⟩,⟨⟨(R Z720 u74 74),(R (R Z4902 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1530,(R (R Z6774 u47 47) u111 111),Z1530,Z1530⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R Z7559 u47 47) u111 111),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3491⟩,⟨⟨Z907,Z5037,Z907,Z907⟩,⟨Z1653,Z6934,Z1653,Z1653⟩,⟨(R u52 Z2866 52),Z7794,(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3974 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z5084,Z934,Z934⟩,⟨(R Z1788 u36 36),(R (R (R (R Z6966 u21 21) u47 47) u85 85) u111 111),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2901⟩,⟨⟨(R Z272 u38 38),(R (R Z4752 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1158,Z5431,Z1158,Z1158⟩,⟨(R u44 Z2226 44),(R (R Z7140 u47 47) u111 111),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3182⟩,⟨⟨Z650,(R (R Z4843 u8 8) u72 72),Z650,Z650⟩,⟨(R u27 Z1401 27),Z5793,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2485 u111 111),(R (R Z7420 u21 21) u85 85),(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3308⟩,⟨⟨(R Z775 u111 111),Z4929,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1551,Z6804,Z1551,Z1551⟩,⟨(R Z2778 u38 38),(R (R Z7602 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4042 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,Z5147,Z1001,Z1001⟩,⟨(R u37 Z1881 37),(R (R Z7022 u47 47) u111 111),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2946⟩,⟨⟨Z406,(R (R Z4781 u8 8) u72 72),Z406,Z406⟩,⟨Z1205,Z5591,Z1205,Z1205⟩,⟨(R u101 Z2310 101),(R (R Z7307 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3203⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1470 u25 25),Z5857,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u98 Z2577 98),(R (R Z7481 u47 47) u111 111),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3357⟩,⟨⟨Z807,Z4962,Z807,Z807⟩,⟨(R u91 Z1592 91),Z6830,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2805 u102 102),(R (R Z7632 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4526,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1039 u116 116),Z5201,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7068,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨(R u91 Z544 91),(R (R Z4799 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,Z5691,Z1240,Z1240⟩,⟨Z2358,Z7335,Z2358,Z2358⟩,Z3264⟩,⟨⟨Z699,(R (R Z4886 u8 8) u72 72),Z699,Z699⟩,⟨Z1508,Z6733,Z1508,Z1508⟩,⟨(R (R Z2645 u116 116) u123 123),Z7513,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3418⟩,⟨⟨(R u65 Z866 65),(R Z5020 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1641,Z6890,Z1641,Z1641⟩,⟨(R Z2853 u103 103),Z7699,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3746⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4734 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1134,Z5382,Z1134,Z1134⟩,⟨(R u121 Z2109 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3143 121)⟩,⟨⟨Z608,(R (R Z4815 u8 8) u72 72),Z608,Z608⟩,⟨(R (R Z1354 u74 74) u89 89),Z5750,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u44 Z2447 44),(R (R Z7389 u47 47) u111 111),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3281⟩,⟨⟨Z725,Z4906,Z725,Z725⟩,⟨Z1535,(R (R Z6780 u21 21) u85 85),Z1535,Z1535⟩,⟨(R u37 Z2703 37),(R (R Z7569 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3536⟩,⟨⟨Z913,Z5044,Z913,Z913⟩,⟨Z1657,(R (R Z6941 u47 47) u111 111),Z1657,Z1657⟩,⟨(R u52 Z2872 52),(R (R Z7809 u47 47) u111 111),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z921,Z5052,Z921,Z921⟩,⟨(R u98 Z1752 98),Z6951,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2877 52),(R (R Z7834 u47 47) u111 111),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4739 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1139,Z5399,Z1139,Z1139⟩,⟨(R u98 Z2148 98),(R (R Z7104 u21 21) u85 85),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z3158⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4822 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5774 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u44 Z2452 44),Z7400,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3290⟩,⟨⟨(R Z747 u47 47),Z4913,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1540,(R (R Z6788 u47 47) u111 111),Z1540,Z1540⟩,⟨(R u101 Z2738 101),(R (R Z7577 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3994 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z970 91),Z5115,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6977 u47 47) u111 111),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2910 u116 116)⟩,⟨⟨(R Z298 u102 102),(R (R Z4757 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1183,Z5455,Z1183,Z1183⟩,⟨(R u44 Z2235 44),(R (R Z7158 u47 47) u111 111),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3192⟩,⟨⟨Z660,(R (R Z4851 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1422 91),Z5820,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2519 121),(R (R Z7429 u47 47) u111 111),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3314⟩,⟨⟨Z783,(R Z4942 u36 36),Z783,Z783⟩,⟨(R u27 Z1560 27),(R (R Z6810 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2784,(R (R Z7609 u21 21) u85 85),Z2784,Z2784⟩,Z3613⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4094,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u52 Z1008 52),Z5177,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1902 101),(R (R Z7029 u47 47) u111 111),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u10 Z475 10),(R (R Z4788 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1219,(R Z5612 u36 36),Z1219,Z1219⟩,⟨Z2329,Z7317,Z2329,Z2329⟩,Z3208⟩,⟨⟨Z681,(R (R Z4870 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1496 u89 89),Z5871,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2589 u116 116),(R (R Z7492 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3376⟩,⟨⟨Z816,(R Z4981 u36 36),Z816,Z816⟩,⟨Z1617,Z6855,Z1617,Z1617⟩,⟨Z2824,(R (R Z7655 u47 47) u111 111),Z2824,Z2824⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4574 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,Z5348,Z1107,Z1107⟩,⟨Z2054,(R (R Z7077 u47 47) u111 111),Z2054,Z2054⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u91 Z555 91),(R (R Z4804 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1250 u72 72),(R Z5713 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2367,Z7362,Z2367,Z2367⟩,Z3269⟩,⟨⟨Z707,(R (R Z4891 u8 8) u72 72),Z707,Z707⟩,⟨Z1514,Z6740,Z1514,Z1514⟩,⟨(R u52 Z2654 52),Z7536,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3465⟩,⟨⟨Z888,Z5026,Z888,Z888⟩,⟨Z1646,Z6920,Z1646,Z1646⟩,⟨Z2859,Z7773,Z2859,Z2859⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,Z5066,Z926,Z926⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6957,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2888,Z7841,Z2888,Z2888⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4743 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1143 u85 85),Z5404,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2172 44),Z7112,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3173⟩,⟨⟨Z628,(R (R Z4826 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1387 91),(R Z5780 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2475,Z7408,Z2475,Z2475⟩,Z3299⟩,⟨⟨Z755,Z4918,Z755,Z755⟩,⟨Z1544,Z6794,Z1544,Z1544⟩,⟨Z2755,(R (R (R (R Z7583 u21 21) u47 47) u85 85) u111 111),Z2755,Z2755⟩,Z3564⟩⟩,⟨⟨⟨Z35,(R (R (R Z4010 u8 8) u36 36) u72 72),Z35,Z35⟩,⟨(R u91 Z979 91),Z5123,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1845 98),Z7001,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z324 u8 8),(R (R Z4761 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1195 u85 85),Z5473,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7164 u47 47) u111 111),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3196⟩,⟨⟨Z669,(R (R Z4857 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1426 91),Z5847,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2532 121),Z7441,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3319⟩,⟨⟨Z796,Z4948,Z796,Z796⟩,⟨(R u27 Z1572 27),(R (R Z6816 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2792,(R (R Z7620 u21 21) u85 85),Z2792,Z2792⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4158,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1021,Z5187,Z1021,Z1021⟩,⟨(R u37 Z1961 37),(R (R Z7055 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z482 10),(R (R Z4792 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1228,Z5643,Z1228,Z1228⟩,⟨Z2348,(R (R Z7321 u21 21) u85 85),Z2348,Z2348⟩,(R (R Z3234 u47 47) u59 59)⟩,⟨⟨Z685,(R (R Z4876 u8 8) u72 72),Z685,Z685⟩,⟨Z1501,(R (R Z6718 u21 21) u85 85),Z1501,Z1501⟩,⟨(R u52 Z2604 52),(R (R Z7498 u21 21) u85 85),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3384⟩,⟨⟨(R Z825 u72 72),Z5009,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1626,Z6871,Z1626,Z1626⟩,⟨Z2833,Z7664,Z2833,Z2833⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4670,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1111,Z5366,Z1111,Z1111⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7086,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u57 Z3112 57)⟩,⟨⟨Z565,(R (R Z4808 u8 8) u72 72),Z565,Z565⟩,⟨Z1307,Z5735,Z1307,Z1307⟩,⟨(R Z2376 u102 102),Z7368,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3273⟩,⟨⟨Z717,(R (R Z4899 u8 8) u72 72),Z717,Z717⟩,⟨Z1520,Z6767,Z1520,Z1520⟩,⟨(R u52 Z2662 52),Z7554,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3475⟩,⟨⟨Z904,Z5033,Z904,Z904⟩,⟨Z1650,Z6929,Z1650,Z1650⟩,⟨Z2863,(R (R Z7788 u47 47) u111 111),Z2863,Z2863⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,(R Z5078 u36 36),Z931,Z931⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6962 u21 21) u85 85),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2895,Z7852,Z2895,Z2895⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4747 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1148,Z5412,Z1148,Z1148⟩,⟨(R (R Z2220 u108 108) u123 123),Z7122,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3178⟩,⟨⟨Z645,(R (R Z4836 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1395 27),(R Z5786 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2482 u108 108) u111 111),(R (R Z7415 u21 21) u85 85),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3303⟩,⟨⟨(R Z772 u111 111),Z4925,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1548,Z6800,Z1548,Z1548⟩,⟨(R Z2774 u38 38),(R (R Z7597 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3577⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4026 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z989,Z5141,Z989,Z989⟩,⟨(R (R Z1869 u108 108) u116 116),Z7007,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4766 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1200 u85 85),Z5491,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2285 37),Z7172,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3200⟩,⟨⟨Z673,(R (R (R Z4862 u8 8) u36 36) u72 72),Z673,Z673⟩,⟨(R u91 Z1430 91),Z5852,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2554 52),(R (R Z7474 u47 47) u111 111),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3352⟩,⟨⟨(R Z803 u8 8),Z4958,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z6823,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2802 u102 102),(R (R (R (R Z7625 u21 21) u47 47) u85 85) u111 111),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4226,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1032,Z5191,Z1032,Z1032⟩,⟨(R u37 Z1974 37),(R (R Z7063 u47 47) u111 111),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4796 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1234,Z5661,Z1234,Z1234⟩,⟨(R Z2354 u38 38),(R (R Z7331 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R u10 Z689 10),(R (R Z4883 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1505,(R (R Z6726 u47 47) u111 111),Z1505,Z1505⟩,⟨(R (R Z2641 u116 116) u123 123),Z7506,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3413⟩,⟨⟨(R Z829 u72 72),(R Z5016 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1632,Z6882,Z1632,Z1632⟩,⟨Z2839,Z7676,Z2839,Z2839⟩,Z3742⟩⟩,⟨⟨⟨Z177,Z4726,Z177,Z177⟩,⟨Z1115,(R Z5377 u36 36),Z1115,Z1115⟩,⟨(R u121 Z2100 121),Z7092,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4812 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1329 u25 25),Z5747,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2381 u102 102),(R (R Z7383 u47 47) u111 111),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3277⟩,⟨⟨(R Z722 u74 74),(R (R Z4903 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1531,Z6776,Z1531,Z1531⟩,⟨(R u52 (R Z2672 u36 36) 52),(R (R Z7560 u47 47) u111 111),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3493⟩,⟨⟨Z908,Z5039,Z908,Z908⟩,⟨Z1654,Z6935,Z1654,Z1654⟩,⟨Z2869,Z7796,Z2869,Z2869⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z5085,Z935,Z935⟩,⟨Z1799,(R (R Z6968 u21 21) u85 85),Z1799,Z1799⟩,Z2905⟩,⟨⟨(R Z294 u72 72),(R (R Z4753 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1170 u21 21),Z5432,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2227 44),Z7142,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3184⟩,⟨⟨Z651,(R (R Z4845 u8 8) u72 72),Z651,Z651⟩,⟨(R u27 Z1402 27),Z5799,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2486 u108 108) u111 111),(R (R Z7421 u21 21) u85 85),(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3309⟩,⟨⟨(R Z776 u111 111),Z4930,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1552,Z6805,Z1552,Z1552⟩,⟨(R Z2779 u38 38),(R (R Z7603 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4046 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 Z1002 52),(R Z5152 u36 36),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1883 37),Z7024,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4784 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1206,Z5594,Z1206,Z1206⟩,⟨(R u101 Z2311 101),Z7308,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3204⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1476,Z5858,Z1476,Z1476⟩,⟨(R u98 Z2584 98),(R (R Z7482 u47 47) u111 111),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3359⟩,⟨⟨Z809,Z4963,Z809,Z809⟩,⟨(R u91 Z1596 91),Z6837,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2806,Z7637,Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4538,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u116 116),(R Z5274 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7069 u21 21) u85 85),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨(R u91 Z546 91),(R (R Z4800 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1242,Z5699,Z1242,Z1242⟩,⟨Z2359,(R (R Z7338 u47 47) u111 111),Z2359,Z2359⟩,Z3265⟩,⟨⟨Z700,(R (R Z4887 u8 8) u72 72),Z700,Z700⟩,⟨Z1509,Z6734,Z1509,Z1509⟩,⟨(R u52 Z2648 52),Z7516,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3420⟩,⟨⟨(R u65 Z872 65),Z5021,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1642,Z6892,Z1642,Z1642⟩,⟨(R Z2855 u103 103),Z7703,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3747⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4735 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1135,Z5383,Z1135,Z1135⟩,⟨(R Z2112 u97 97),(R (R Z7098 u21 21) u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5751,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u44 Z2448 44),(R (R Z7390 u47 47) u111 111),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3282⟩,⟨⟨Z726,Z4908,Z726,Z726⟩,⟨Z1536,Z6781,Z1536,Z1536⟩,⟨(R u37 Z2708 37),(R (R Z7570 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3539⟩,⟨⟨Z914,Z5045,Z914,Z914⟩,⟨Z1658,Z6945,Z1658,Z1658⟩,⟨Z2873,(R (R Z7810 u47 47) u111 111),Z2873,Z2873⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28841 ok28841)
