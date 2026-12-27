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
private def s23896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265185058846) (lf 57349) (lf 57349)) (node (lf 11142112670088899641358) (lf 9150666050922397696102) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1549291054145634328) (lf 8117504229121800667168) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16980599019)) (node (node (lf 95668115988618) (lf 131956428636256) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564823) (lf 990890335318802468) (lf 1564823) (lf 1564823)) (node (lf 141302345474257) (lf 8707755018878469062716) (lf 141302345474257) (lf 141302345474257)) (lf 70926620958785)) (node (node (lf 88521223397517) (lf 8855247889082935050268) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 130851279847436) (lf 4362592315) (lf 4362592315)) (lf 16846282987) (lf 3522875)) (node (node (lf 88255274378863047984037892) (lf 9297996781644673400884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 647179) (lf 8781541969884674048014) (lf 647179) (lf 647179)) (lf 132507191877809) (lf 10604339230))) (node (node (node (lf 89070240874630) (lf 116559775957036) (lf 89070240874630) (lf 89070240874630)) (node (lf 1450033) (lf 792710503654096908) (lf 1450033) (lf 1450033)) (node (lf 68725987057693) (lf 7305757420083579682852) (lf 68725987057693) (lf 68725987057693)) (lf 68726792364093)) (node (node (lf 5838725143) (lf 900805697581842456) (lf 5838725143) (lf 5838725143)) (node (lf 16711622825) (lf 17181892736) (lf 16711622825) (lf 16711622825)) (node (lf 1053968771944571042) (lf 8781641085360360095824) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9482770506747171569856)) (node (node (lf 18144022454287) (lf 8855401011470265925660) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738356162593) (lf 8707800028486463782924) (lf 35738356162593) (lf 35738356162593)) (lf 1135039063399415980) (lf 3211601)) (node (node (lf 11342766243) (lf 8855392024062220468288) (lf 11342766243) (lf 11342766243)) (node (lf 7449731087) (lf 103364428267546) (lf 7449731087) (lf 7449731087)) (lf 2056439) (lf 774704907143184412))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607913) (lf 806232303759261710) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008927827197329564) (lf 140749300564016) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445872513900345000124)) (node (node (lf 1269787) (lf 9371720692151699734552) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 6493893502061884063756) (lf 68723839311931) (lf 68723839311931)) (lf 7449927751) (lf 3211535)) (node (node (lf 855771900802187414) (lf 1008916278968844328) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197728417) (lf 8707556835206096961550) (lf 141300197728417) (lf 141300197728417)) (lf 131407411994799) (lf 3244383)) (node (node (lf 12416524453) (lf 1035951073020133472) (lf 12416524453) (lf 12416524453)) (node (lf 14295916691) (lf 7674737332057157451802) (lf 14295916691) (lf 14295916691)) (lf 16712114357) (lf 1080980468130512980))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 1112497969947000858) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321697) (lf 129757136912476) (lf 6510321697) (lf 6510321697)) (lf 70927023841393)) (node (node (lf 1946378253) (lf 6641584557038233780252) (lf 1946378253) (lf 1946378253)) (node (lf 106115557187757) (lf 6936696424625011425292) (lf 106115557187757) (lf 106115557187757)) (lf 8121098341) (lf 3244321)) (node (node (lf 123705863954585) (lf 8265006130714777223212) (lf 123705863954585) (lf 123705863954585)) (node (lf 1867988) (lf 108861181181966) (lf 1867988) (lf 1867988)) (lf 62129856716849) (lf 3359091)) (node (node (lf 130304007577765) (lf 9150593984532266614870) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839052823) (lf 7674584212968361459744) (lf 5839052823) (lf 5839052823)) (lf 991349) (lf 123155503644696)))) (node (node (node (node (lf 155655) (lf 138549069316126) (lf 155655) (lf 155655)) (node (lf 131403519221927) (lf 639588116323221516) (lf 131403519221927) (lf 131403519221927)) (node (lf 761947) (lf 8707854082677108604960) (lf 761947) (lf 761947)) (lf 17114816731)) (node (node (lf 679955) (lf 126459138850916) (lf 679955) (lf 679955)) (node (lf 2023575) (lf 13289021510) (lf 2023575) (lf 2023575)) (node (lf 140752589652176) (lf 8781641074365243818044) (lf 140752589652176) (lf 140752589652176)) (lf 141304359002353)) (node (node (lf 121506572230797) (lf 9297996768450533867548) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 8117360102938608271372) (lf 8523341855) (lf 8523341855)) (lf 13429788193594314408036) (lf 3473729)) (node (node (lf 125905424130211) (lf 8855401024664405458996) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794187) (lf 8707854072781503954958) (lf 1794187) (lf 1794187)) (lf 141303419117745) (lf 14362435670))) (node (node (node (lf 1105927) (lf 131952938975276) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 1112497969007476748) (lf 62126769446959) (lf 62126769446959)) (node (lf 12839492374438441861148) (lf 8781541981979301953572) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180253)) (node (node (lf 14429659287) (lf 6641539518842936737816) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751533025091634) (lf 1112518862144634928) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7315693605) (lf 9445804936808404729936) (lf 7315693605) (lf 7315693605)) (lf 3162371)) (node (node (lf 2214846479) (lf 8855446047466539712540) (lf 2214846479) (lf 2214846479)) (node (lf 70922862534705) (lf 8781641047976964751372) (lf 70922862534705) (lf 70922862534705)) (lf 62129856929895) (lf 3342673)) (node (node (lf 11745419427) (lf 9298167925027583557696) (lf 11745419427) (lf 11745419427)) (node (lf 184725470322766) (lf 129752707727386) (lf 184725470322766) (lf 184725470322766)) (lf 2056403) (lf 864777999202385950))) (node (node (node (lf 13490266265) (lf 123157382692916) (lf 13490266265) (lf 13490266265)) (node (lf 1080969475564880040) (lf 891790796242968590) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510272591) (lf 129754989428796) (lf 6510272591) (lf 6510272591)) (lf 2089087)) (node (node (lf 102815008792731) (lf 1117002668952191000) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064438813) (lf 8707502790911056789516) (lf 33539064438813) (lf 33539064438813)) (lf 131407143526567) (lf 3195157)) (node (node (lf 1318945) (lf 8855401018067335692328) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 7305631307199385174030) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1144046262788374702) (lf 3195235)) (node (node (lf 33538393350181) (lf 1117019164847833190) (lf 33538393350181) (lf 33538393350181)) (node (lf 981902380739747986) (lf 9445624763136495632410) (lf 981902380739747986) (lf 981902380739747986)) (lf 16443547861) (lf 1144037459983581280))) (node (node (node (lf 9887652997285959254020) (lf 15034024032) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098979476296319140) (lf 1153057304628690970) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8657838161) (lf 7674737344151785357360) (lf 8657838161) (lf 8657838161)) (lf 70927023808577)) (node (node (lf 51129237069837) (lf 7084324429206577840156) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 8781370831999322030092) (lf 106115557138605) (lf 106115557138605)) (lf 1621361844068073572) (lf 3227941)) (node (node (lf 864779649745649816) (lf 8855392013067104190508) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12027736546106338197510) (lf 130851414065166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 70926084186193) (lf 3449251)) (node (node (lf 103915460010125) (lf 9298239994716249522262) (lf 103915460010125) (lf 103915460010125)) (node (lf 135254360244374) (lf 114359947362336) (lf 135254360244374) (lf 135254360244374)) (lf 140754200477940) (lf 92369446043676)))) (node (node (node (node (lf 548883) (lf 117659019165736) (lf 548883) (lf 548883)) (node (lf 131403384938639) (lf 806229005090111500) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846135515) (lf 96768029491236) (lf 16846135515) (lf 16846135515)) (lf 9372081034554964132026)) (node (node (lf 945853788618670227) (lf 136355548954736) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953526453) (lf 14765416540) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214430625952) (lf 9445669823322025230406) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304358772929)) (node (node (lf 121508719763613) (lf 8855301932278463594524) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114341567) (lf 8117414146134136815628) (lf 17114341567) (lf 17114341567)) (lf 13429788193594314358828) (lf 3211591)) (node (node (lf 125905692598437) (lf 9150666023434607001652) (lf 125905692598437) (lf 125905692598437)) (node (lf 663631) (lf 87971265249306) (lf 663631) (lf 663631)) (lf 1153054011731607728) (lf 16107266160))) (node (node (node (lf 1171591) (lf 98967723868206) (lf 1171591) (lf 1171591)) (node (lf 11216124835161333678120) (lf 1112518859728715788) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123709890977949) (lf 8781587017975575740452) (lf 123709890977949) (lf 123709890977949)) (lf 141304224719037)) (node (node (lf 14429708439) (lf 7822131139562495524888) (lf 14429708439) (lf 14429708439)) (node (lf 1126004373065261234) (lf 1071971072536854608) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16443613413) (lf 3383707)) (node (node (lf 88521357615247) (lf 9150666010240467468316) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691421857) (lf 9445804899425009385484) (lf 106115691421857) (lf 106115691421857)) (lf 110620845065368920025317422) (lf 3178845)) (node (node (lf 15503515783) (lf 9372026958916594040896) (lf 15503515783) (lf 15503515783)) (node (lf 131956429430984) (lf 7305703371390492999706) (lf 131956429430984) (lf 131956429430984)) (lf 1728691) (lf 109962706640940))) (node (node (node (lf 109962438312070) (lf 105565599039546) (lf 109962438312070) (lf 109962438312070)) (node (lf 417827) (lf 1062947927880466446) (lf 417827) (lf 417827)) (node (lf 8523571287) (lf 120959567364166) (lf 8523571287) (lf 8523571287)) (lf 141304358887615)) (node (node (lf 8043618172539944263818) (lf 9150539907251877609496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311925) (lf 84671790792716) (lf 68723839311925) (lf 68723839311925)) (lf 1108012517094375590) (lf 3326229)) (node (node (lf 53330676293657) (lf 8855473075661373751336) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 9445453619753585475598) (lf 581699) (lf 581699)) (lf 7584211053) (lf 3178861)) (node (node (lf 59927477755949) (lf 8265105231896812109908) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804051) (lf 9445669799132769419290) (lf 14832804051) (lf 14832804051)) (lf 991351) (lf 1144050654123114616))) (node (node (node (lf 1171471) (lf 16913072252) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 891811143248035872) (lf 1564857) (lf 1564857)) (node (lf 8657838173) (lf 8117504237917893689392) (lf 8657838173) (lf 8657838173)) (lf 70926889590897)) (node (node (lf 6241394717) (lf 9150359765465805717532) (lf 6241394717) (lf 6241394717)) (node (lf 139100905971885) (lf 7305649320498383061004) (lf 139100905971885) (lf 139100905971885)) (lf 1925227) (lf 3457327)) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575462789254) (lf 8117360104038119899150) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8657969201) (lf 3391869)) (node (node (lf 846773498580074636) (lf 9150666047623862812768) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120967255) (lf 140748226822176) (lf 8120967255) (lf 8120967255)) (lf 140754200477880) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 136350717116456) (lf 1335431) (lf 1335431)) (node (lf 1071953480082833550) (lf 806234502648332300) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1126020867820241050) (lf 129753378816036) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 70926889492573)) (node (node (lf 10182981059645553180690) (lf 139654620758136) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12953526441) (lf 15972810803) (lf 12953526441) (lf 12953526441)) (node (lf 15369789603) (lf 8781713137456840015942) (lf 15369789603) (lf 15369789603)) (lf 141303956250849)) (node (node (lf 990895282853224602) (lf 1035937875927810076) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819226783) (lf 8707754992490189996044) (lf 12819226783) (lf 12819226783)) (lf 139104396091565) (lf 3342663)) (node (node (lf 1026915284316102818) (lf 963880284305670208) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7449731143) (lf 7305649328194964455450) (lf 7449731143) (lf 7449731143)) (lf 2056437) (lf 864774700667502616))) (node (node (node (lf 10134610055) (lf 123156980039726) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607919) (lf 1112519959240359948) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709890928797) (lf 114361021104176) (lf 123709890928797) (lf 123709890928797)) (lf 139104664395965)) (node (node (lf 3825475609) (lf 9297870665461944008728) (lf 3825475609) (lf 3825475609)) (node (lf 1548349) (lf 1112518865097424988) (lf 1548349) (lf 1548349)) (lf 1099008066820260004) (lf 3260685)) (node (node (lf 87421577519247) (lf 9150593953745941037086) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557171377) (lf 6936669404126758780942) (lf 106115557171377) (lf 106115557171377)) (lf 132507192090799) (lf 3293533)) (node (node (lf 3825541157) (lf 1035945575461994582) (lf 3825541157) (lf 3825541157)) (node (lf 131956429430984) (lf 8781442897289941483546) (lf 131956429430984) (lf 131956429430984)) (lf 8389566517) (lf 1116998270033264704))) (node (node (node (lf 221195) (lf 13423345728) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 12013748250) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 120960238452816) (lf 1843297) (lf 1843297)) (lf 1153061708850118846)) (node (node (lf 2214830107) (lf 8855446045267516456984) (lf 2214830107) (lf 2214830107)) (node (lf 68723570810925) (lf 7674539165976971395084) (lf 68723570810925) (lf 68723570810925)) (lf 6913040425) (lf 3277083)) (node (node (lf 10625756967207516209176) (lf 7084360466799689891884) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15302557896) (lf 7674584203072756809742) (lf 15302557896) (lf 15302557896)) (lf 8657969263) (lf 3342701)) (node (node (lf 59926403915789) (lf 8855446078252865290324) (lf 59926403915789) (lf 59926403915789)) (node (lf 712787) (lf 9445804907121590779930) (lf 712787) (lf 712787)) (lf 2040055) (lf 94568200896536))) (node (node (node (lf 9961593105864873598986) (lf 126458199326806) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564851) (lf 12013830180) (lf 1564851) (lf 1564851)) (node (lf 70925010313249) (lf 8781641067768174051376) (lf 70925010313249) (lf 70925010313249)) (lf 70926889525313)) (node (node (lf 4093878285) (lf 900818891990007836) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401697948) (lf 108861046964236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16040960235) (lf 3408183)) (node (node (lf 55528088969251) (lf 8855446057362144362542) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027399367) (lf 8781496933888400261134) (lf 14027399367) (lf 14027399367)) (lf 132507192107217) (lf 3441023)) (node (node (lf 8707709976289488437388) (lf 9372063005305799114848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510256153) (lf 7674737335355692335136) (lf 6510256153) (lf 6510256153)) (lf 8523833451) (lf 139648446742556))))) (node (node (node (node (node (lf 155653) (lf 105563719991326) (lf 155653) (lf 155653)) (node (lf 11142328850567662002214) (lf 9298276037806919712880) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1549304248956272664) (lf 8707800039481580060704) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16980599003)) (node (node (lf 783713206178758790) (lf 136354475212896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2023615) (lf 12013928496) (lf 2023615) (lf 2023615)) (node (lf 123709890896033) (lf 8781541995173441486908) (lf 123709890896033) (lf 123709890896033)) (lf 70926084087873)) (node (node (lf 103914654638235) (lf 9150395794262824747036) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592303) (lf 140746884644876) (lf 4362592303) (lf 4362592303)) (lf 1126030764565946594) (lf 3326269)) (node (node (lf 88255274414894044026257412) (lf 8265006135112823734324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876635) (lf 9445624756539425865742) (lf 876635) (lf 876635)) (lf 141303419347153) (lf 11275427880))) (node (node (node (lf 106501) (lf 123156845821996) (lf 106501) (lf 106501)) (node (lf 35737416622125) (lf 792710508217499660) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725718556701) (lf 7674737337554715590692) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658288700)) (node (node (lf 10268893331) (lf 7822122132363240767512) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 1112497971423395888) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 9445723872015111913552) (lf 1876069) (lf 1876069)) (lf 9482770506746634698944)) (node (node (lf 34636831121435) (lf 9150548916650155622428) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738221944865) (lf 8781587004781436207116) (lf 35738221944865) (lf 35738221944865)) (lf 1135037413930598572) (lf 3244369)) (node (node (lf 11745435815) (lf 8486511185782886891584) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 108861986488346) (lf 1712209) (lf 1712209)) (lf 2023651) (lf 810733699330375708))) (node (node (node (lf 11342651527) (lf 138550143057966) (lf 11342651527) (lf 11342651527)) (node (lf 864788446912544936) (lf 1112477078420455438) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1135030266232520860) (lf 108864268189756) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872513899808129212)) (node (node (lf 85232590831888008332066826) (lf 963880281621315608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504365) (lf 6936615359831718608908) (lf 33539064504365) (lf 33539064504365)) (lf 7449927719) (lf 3244303)) (node (node (lf 855771900802187406) (lf 1035937876733116456) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 141300197695649) (lf 9445426598155821203470) (lf 141300197695649) (lf 141300197695649)) (lf 140203773485231) (lf 3277151)) (node (node (lf 12416589993) (lf 1080987069293920352) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 8117459189826991996954) (lf 14698602707) (lf 14698602707)) (lf 16980549861) (lf 1080987065200279648))) (node (node (node (lf 1206980094170578948) (lf 138551351017536) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702591025317) (lf 1112503467505221658) (lf 134702591025317) (lf 134702591025317)) (node (lf 794705) (lf 130856648556636) (lf 794705) (lf 794705)) (lf 70927023841345)) (node (node (lf 4093878299) (lf 900812294920142876) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187741) (lf 7305631306099873546252) (lf 106115557187741) (lf 106115557187741)) (lf 7584129065) (lf 3277089)) (node (node (lf 106113677893785) (lf 9298023798844391161900) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 114358739402766) (lf 1630279) (lf 1630279)) (lf 8657969261) (lf 3391859)) (node (node (lf 103915728511117) (lf 8855464093750886432854) (lf 103915728511117) (lf 103915728511117)) (node (lf 135254360342726) (lf 96767761055776) (lf 135254360342726) (lf 135254360342726)) (lf 1056889) (lf 131951596797976)))) (node (node (node (node (lf 286727) (lf 95668786282536) (lf 286727) (lf 286727)) (node (lf 105015240155279) (lf 806222408020246540) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869851) (lf 9445723845626832846880) (lf 6241869851) (lf 6241869851)) (lf 17114816699)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 16577511494) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709823778976) (lf 8117504250012521594950) (lf 123709823778976) (lf 123709823778976)) (lf 141304359002337)) (node (node (lf 121508719730843) (lf 7822284264148849655836) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575611) (lf 8707655913298387664908) (lf 12953575611) (lf 12953575611)) (lf 13429734148749317144620) (lf 3522881)) (node (node (lf 125905692565667) (lf 8855446060660679245876) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925259) (lf 8781641049076476379150) (lf 1925259) (lf 1925259)) (lf 1153054011731837136) (lf 15033524320))) (node (node (node (lf 4764852231) (lf 136350985551916) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446953) (lf 936847138179645452) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492372788973043740) (lf 9445624768634053771300) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149)) (node (node (lf 10671546515) (lf 6862900447727854010392) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 936857586157355078) (lf 105016045559963) (lf 105016045559963)) (node (lf 15906676963) (lf 8781713149551467921500) (lf 15906676963) (lf 15906676963)) (lf 3195139)) (node (node (lf 4228128799) (lf 9150593952646429409308) (lf 4228128799) (lf 4228128799)) (node (lf 70922862469153) (lf 9445723834631716569100) (lf 70922862469153) (lf 70922862469153)) (lf 69826572574827) (lf 3195219)) (node (node (lf 15503515811) (lf 9371954901322555981888) (lf 15503515811) (lf 15503515811)) (node (lf 1513271053890756686) (lf 130852219371546) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056371) (lf 109961767116830))) (node (node (node (lf 11275534470) (lf 131953475846196) (lf 11275534470) (lf 11275534470)) (node (lf 1080969475564863656) (lf 891811142040076302) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8523620439) (lf 130854501072956) (lf 8523620439) (lf 8523620439)) (lf 8658083951)) (node (node (lf 120407194837147) (lf 7896161310237346398232) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860077) (lf 8781289767206029213708) (lf 68723570860077) (lf 68723570860077)) (lf 131407143297191) (lf 3227925)) (node (node (lf 35736342749209) (lf 8486529186987256873000) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595480224) (lf 7674566188674247294990) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1144046262788341934) (lf 3228009)) (node (node (lf 26941055082509) (lf 1117024662405972080) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8117504225823265783834) (lf 1744981) (lf 1744981)) (lf 16443547829) (lf 1117024658312331376))) (node (node (node (lf 94568470126730) (lf 15436677222) (lf 94568470126730) (lf 94568470126730)) (node (lf 1098981675319574692) (lf 806234503990509600) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510223393) (lf 8117459201921619902512) (lf 6510223393) (lf 6510223393)) (lf 70927023743073)) (node (node (lf 51131384569883) (lf 900814493943431196) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472885) (lf 9445453618654073847820) (lf 139101174472885) (lf 139101174472885)) (lf 1621357445350457384) (lf 3260709)) (node (node (lf 1008894837821505688) (lf 8265105209906579554348) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 126458200129735) (lf 140747018862606) (lf 126458200129735) (lf 126458200129735)) (lf 70926084186161) (lf 3187075)) (node (node (lf 130304812884133) (lf 8855464099248444571744) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272597) (lf 120957017227296) (lf 6510272597) (lf 6510272597)) (lf 1153058410315284664) (lf 94568469331996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125355600674856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458745999) (lf 1112473779751305228) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853147) (lf 108862657576996) (lf 14832853147) (lf 14832853147)) (lf 2072701)) (node (node (lf 5704491033) (lf 138554572243056) (lf 5704491033) (lf 5704491033)) (node (lf 12416622761) (lf 16577691740) (lf 12416622761) (lf 12416622761)) (node (lf 106993846205060452603936802) (lf 8707854103567829532742) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304224751809)) (node (node (lf 121508719730829) (lf 9150449837458353291292) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 8781496932788888633356) (lf 12819325103) (lf 12819325103)) (lf 130307900350637) (lf 3227975)) (node (node (lf 125906229469349) (lf 8265006138411358617658) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 7305631313796454940698) (lf 7449747535) (lf 7449747535)) (lf 1153054011597390000) (lf 16644137080))) (node (node (node (lf 1237127) (lf 102266258800686) (lf 1237127) (lf 1237127)) (node (lf 11216124835161333661736) (lf 1071933684510515212) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 139103053766869) (lf 9445669804630327558180) (lf 139103053766869) (lf 139103053766869)) (lf 141304224653533)) (node (node (lf 14429642887) (lf 7895918115857467949080) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1112519963803762768) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134706081079461) (lf 3178765)) (node (node (lf 105014166282395) (lf 9372062967922403770396) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691323553) (lf 6051225688587089690638) (lf 106115691323553) (lf 106115691323553)) (lf 110621361578709332299202606) (lf 3195229)) (node (node (lf 8486285992611741450374) (lf 9298276011418640646208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15034097864) (lf 7674638252865355120666) (lf 15034097864) (lf 15034097864)) (lf 9224480056518695862450) (lf 1080958477897957420))) (node (node (node (lf 13423149208) (lf 123157785346106) (lf 13423149208) (lf 13423149208)) (node (lf 417811) (lf 1112519959374577678) (lf 417811) (lf 417811)) (node (lf 8523472927) (lf 129755660517446) (lf 8523472927) (lf 8523472927)) (lf 140204578824383)) (node (node (lf 8043618171440365453450) (lf 8265105198911463276568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221912093) (lf 6493947545257412608012) (lf 35738221912093) (lf 35738221912093)) (lf 1108016365720617126) (lf 3162395)) (node (node (lf 10625612834976808796184) (lf 9150620980841263448104) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 680003) (lf 90169483231246) (lf 680003) (lf 680003)) (lf 70926084202605) (lf 3195245)) (node (node (lf 59926672416781) (lf 8855401042256591503444) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 8781641055673546145818) (lf 16443482325) (lf 16443482325)) (lf 1040503) (lf 85772107743256))) (node (node (node (lf 43433863667727) (lf 131955623329876) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515687) (lf 1112497970349654048) (lf 1515687) (lf 1515687)) (node (lf 6510321697) (lf 8707800048277673082928) (lf 6510321697) (lf 6510321697)) (lf 70926889590881)) (node (node (lf 33537319477261) (lf 9297933718055750565916) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905906333) (lf 7674584201973245181964) (lf 139100905906333) (lf 139100905906333)) (lf 7449976939) (lf 3178801)) (node (node (lf 15235063971) (lf 8486529189186280128556) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121478) (lf 8707655914397899292686) (lf 126458200121478) (lf 126458200121478)) (lf 7583965233) (lf 3416479)) (node (node (lf 1062952877965025444) (lf 9298240000213807661152) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510272537) (lf 7305703374689027883040) (lf 6510272537) (lf 6510272537)) (lf 2056315) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 98967589650476) (lf 1204363) (lf 1204363)) (node (lf 1071961176731410574) (lf 9395658764) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1810525) (lf 130852890460196) (lf 1810525) (lf 1810525)) (lf 70926889492541)) (node (node (lf 10182981059645553131524) (lf 139654889193596) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12953526425) (lf 15973376110) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 9445795924111591833670) (lf 15772475619) (lf 15772475619)) (lf 141303419248833)) (node (node (lf 990895282651873420) (lf 1117002669220626460) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 8781541968785162420236) (lf 17114325167) (lf 17114325167)) (lf 139104127590573) (lf 3162443)) (node (node (lf 1026919682362613922) (lf 1008916280579457088) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5302181903) (lf 7674584209669826576410) (lf 5302181903) (lf 5302181903)) (lf 2007267) (lf 109961364463640))) (node (node (node (lf 11208351879) (lf 125356003328046) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766697) (lf 1153019920293822476) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103322218653) (lf 120958090969136) (lf 139103322218653) (lf 139103322218653)) (lf 139104127525053)) (node (node (lf 10805780631) (lf 8855211858086892765208) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026805) (lf 5682236762817187397644) (lf 35738222026805) (lf 35738222026805)) (lf 1892455) (lf 3293453)) (node (node (lf 105014032031887) (lf 8855473070163815612446) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557171361) (lf 7305604285601620901902) (lf 106115557171361) (lf 106115557171361)) (lf 140203907735783) (lf 3342685)) (node (node (lf 11342766245) (lf 1080981571735781462) (lf 11342766245) (lf 11342766245)) (node (lf 102157552558725185994768402) (lf 7305757414586021543962) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980582645) (lf 1135012668542779456))) (node (node (node (lf 1155211) (lf 117660629778496) (lf 1155211) (lf 1155211)) (node (lf 1466515) (lf 1112485875318915098) (lf 1466515) (lf 1466515)) (node (lf 794717) (lf 129756331606096) (lf 794717) (lf 794717)) (lf 1148555360443678910)) (node (node (lf 18143888236557) (lf 9150593950447406153752) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570745373) (lf 8117261023746805940236) (lf 68723570745373) (lf 68723570745373)) (lf 8121098343) (lf 3326235)) (node (node (lf 88521357631641) (lf 9297969755648862617644) (lf 88521357631641) (lf 88521357631641)) (node (lf 1736904) (lf 8117306060842591354894) (lf 1736904) (lf 1736904)) (lf 7584211025) (lf 3285391)) (node (node (lf 59927477723149) (lf 9150593983432754987092) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839151175) (lf 90170691190816) (lf 5839151175) (lf 5839151175)) (lf 2089207) (lf 95667712540696))) (node (node (node (lf 81605370723245044522893318) (lf 131955757547606) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1466535) (lf 16577232932) (lf 1466535) (lf 1466535)) (node (lf 8657838161) (lf 8781713125362212110384) (lf 8657838161) (lf 8657838161)) (lf 70926889394241)) (node (node (lf 6241361933) (lf 7896017197248293535772) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808194401632412) (lf 114358605185036) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15906726115) (lf 3424567)) (node (node (lf 55528357437477) (lf 8855473078959908634670) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712329) (lf 7674737325460087685134) (lf 1712329) (lf 1712329)) (lf 132507192107185) (lf 3211649)) (node (node (lf 1433647) (lf 8855473108646722584676) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 8707755003485306273824) (lf 8120868889) (lf 8120868889)) (lf 8523833435) (lf 94568603549726))))) (node (node (node (node (node (lf 286725) (lf 123155906297886) (lf 286725) (lf 286725)) (node (lf 11142328850567594819598) (lf 9372063014101892137072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248956256280) (lf 8781587015776552484896) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980598971)) (node (node (lf 1204243) (lf 138553498501216) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 16577331248) (lf 1368215) (lf 1368215)) (node (lf 141302345474209) (lf 9445624781828193304636) (lf 141302345474209) (lf 141302345474209)) (lf 116061638510497148122693696)) (node (node (lf 121506840682651) (lf 9297969746852769595420) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228243487) (lf 7305703363693911605260) (lf 4228243487) (lf 4228243487)) (lf 1941613) (lf 3350935)) (node (node (lf 88255274414894044227608580) (lf 9298023803242437673012) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12175328519692063621130) (lf 8117504219226196017166) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 141303419347121) (lf 12886040640))) (node (node (node (lf 2483134469) (lf 125355869110316) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622121) (lf 1112485874379390988) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441861204) (lf 8117459195324550135844) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224768221)) (node (node (lf 10671562903) (lf 8486204919017992585240) (lf 10671562903) (lf 10671562903)) (node (lf 9150449853405299277976) (lf 936847140595564592) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7315693667) (lf 8781713142954398154832) (lf 7315693667) (lf 7315693667)) (lf 9482770504547611443392)) (node (node (lf 2214846491) (lf 8412724189696705167388) (lf 2214846491) (lf 2214846491)) (node (lf 70922862567473) (lf 9445669791436188024844) (lf 70922862567473) (lf 70922862567473)) (lf 1135039063399366828) (lf 3260753)) (node (node (lf 11342766215) (lf 8855446067257749012544) (lf 11342766215) (lf 11342766215)) (node (lf 1513271053890756686) (lf 114359544709146) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023635) (lf 109961632899100))) (node (node (node (lf 13490135175) (lf 102266661453876) (lf 13490135175) (lf 13490135175)) (node (lf 1080961229026328744) (lf 12013649934) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1135028616763703452) (lf 114361826410556) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9335178535360133824700)) (node (node (lf 85232590957988797898440714) (lf 1008916277895102488) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 7305550241306580729868) (lf 33539064504349) (lf 33539064504349)) (lf 6912794663) (lf 3260687)) (node (node (lf 855771900802154638) (lf 1080973873006903336) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 141300197630113) (lf 87970459942926) (lf 141300197630113) (lf 141300197630113)) (lf 1144046262788374758) (lf 3318163)) (node (node (lf 828759099802173604) (lf 1117015866312949856) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430134419) (lf 8707755000186771390490) (lf 14430134419) (lf 14430134419)) (lf 16980549845) (lf 1117015862219309152))) (node (node (node (lf 1206988890263601156) (lf 139650862661696) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 846777897163571364) (lf 990890334647713818) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1056865) (lf 130857722298476) (lf 1056865) (lf 1056865)) (lf 70927023808625)) (node (node (lf 6241361947) (lf 6641602571436743295004) (lf 6241361947) (lf 6241361947)) (node (lf 139101174472891) (lf 7674566187574735667212) (lf 139101174472891) (lf 139101174472891)) (lf 8120999977) (lf 3326241)) (node (node (lf 123705863938201) (lf 1035937877001551916) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504854511682) (lf 120955809267726) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7584194641) (lf 3539315)) (node (node (lf 130304812916909) (lf 8855473100950141190230) (lf 130304812916909) (lf 130304812916909)) (node (lf 135254360342678) (lf 103364830920736) (lf 135254360342678) (lf 135254360342678)) (lf 991289) (lf 136349643374616)))) (node (node (node (node (lf 548871) (lf 105564391079976) (lf 548871) (lf 548871)) (node (lf 131404458762415) (lf 639588120886624268) (lf 131404458762415) (lf 131404458762415)) (node (lf 745499) (lf 8781713116566119088160) (lf 745499) (lf 745499)) (lf 16846250171)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 13960110160) (lf 8120705081) (lf 8120705081)) (node (lf 140752589652128) (lf 8707800060372300988486) (lf 140752589652128) (lf 140752589652128)) (lf 141304358969585)) (node (node (lf 103914654638221) (lf 8265006121918684200988) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575599) (lf 8781442889593360089100) (lf 12953575599) (lf 12953575599)) (lf 13429788193594314407980) (lf 3547567)) (node (node (lf 125906229436579) (lf 9298167918430513791028) (lf 125906229436579) (lf 125906229436579)) (node (lf 15705260170) (lf 8781713106670514438158) (lf 15705260170) (lf 15705260170)) (lf 1153054011731837104) (lf 15301959780))) (node (node (node (lf 4764917767) (lf 138550008840236) (lf 4764917767) (lf 4764917767)) (node (lf 11216124826914795126824) (lf 1112503466565697548) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12839492374438441811996) (lf 8117504231320823922724) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719085)) (node (node (lf 14429642899) (lf 7084261376612771282968) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 1112503470458011718) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681061) (lf 9445804943405474496604) (lf 130307497681061) (lf 130307497681061)) (lf 3318163)) (node (node (lf 2080595983) (lf 9298185919634883772444) (lf 2080595983) (lf 2080595983)) (node (lf 96718788228421268288241712) (lf 8781713105571002810380) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 69826438324327) (lf 3227993)) (node (node (lf 11745419399) (lf 9150666030031676768320) (lf 11745419399) (lf 11745419399)) (node (lf 1513271053890756686) (lf 140747824168986) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859795) (lf 1008893187278503966))) (node (node (node (lf 13423018118) (lf 136351522422836) (lf 13423018118) (lf 13423018118)) (node (lf 434227) (lf 1112497969141694478) (lf 434227) (lf 434227)) (node (lf 6510272543) (lf 140750105870396) (lf 6510272543) (lf 6510272543)) (lf 115457138711704186634747966)) (node (node (lf 6862900449933387776138) (lf 8265096191712208519192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221977645) (lf 9445372553860781031436) (lf 35738221977645) (lf 35738221977645)) (lf 1108016365720846534) (lf 3277077)) (node (node (lf 53328528793625) (lf 8855464068462118993960) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933327044768) (lf 8117288046444081840142) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1144045712696983726) (lf 3309929)) (node (node (lf 59926672416805) (lf 1144046260170244208) (lf 59926672416805) (lf 59926672416805)) (node (lf 696403) (lf 8707800036183045177370) (lf 696403) (lf 696403)) (lf 16443416757) (lf 1135039056821846128))) (node (node (node (lf 10470137994) (lf 16107765872) (lf 10470137994) (lf 10470137994)) (node (lf 93696104730989123072213014) (lf 12013797408) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838113) (lf 8707755012281399296048) (lf 8657838113) (lf 8657838113)) (lf 70927023743041)) (node (node (lf 2214830093) (lf 7822194192156302082076) (lf 2214830093) (lf 2214830093)) (node (lf 106115557073053) (lf 90169349013516) (lf 106115557073053) (lf 106115557073053)) (lf 1621361844068073512) (lf 3309861)) (node (node (lf 1008911880453079196) (lf 8855401020266358947884) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117661167575174) (lf 7305703364793423233038) (lf 117661167575174) (lf 117661167575174)) (lf 62129722499121) (lf 3219847)) (node (node (lf 130303739076749) (lf 9298185957018279116896) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885333) (lf 129753110380576) (lf 8120885333) (lf 8120885333)) (lf 1153058410315284664) (lf 95667980976156)))) (node (node (node (node (lf 1138823) (lf 126455112319016) (lf 1138823) (lf 1138823)) (node (lf 855780697969049742) (lf 806232303625043980) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698569883) (lf 114360215797796) (lf 14698569883) (lf 14698569883)) (lf 68727732019293)) (node (node (lf 10182836931263069306884) (lf 139654083887216) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12416622745) (lf 15839158380) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 8781641079862801956934) (lf 15504023779) (lf 15504023779)) (lf 141304224686305)) (node (node (lf 846764701413228684) (lf 963880281889751068) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325087) (lf 7674737324360576057356) (lf 12819325087) (lf 12819325087)) (lf 139104396091621) (lf 3260743)) (node (node (lf 125906229502117) (lf 9298023806540972556346) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465167) (lf 8117288053041151606810) (lf 5436465167) (lf 5436465167)) (lf 111830139851395718072385586) (lf 16912572540))) (node (node (node (lf 1368199) (lf 105564793733166) (lf 1368199) (lf 1368199)) (node (lf 97318524526761) (lf 1071955127001006092) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510733455517) (lf 103365904662576) (lf 121510733455517) (lf 121510733455517)) (lf 141304224653501)) (node (node (lf 1253401) (lf 8264852997332330070040) (lf 1253401) (lf 1253401)) (node (lf 1126003273486450842) (lf 1153057308252569680) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15906676901) (lf 3195149)) (node (node (lf 88521357582479) (lf 963880282023968798) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744817) (lf 84671925010446) (lf 141300197744817) (lf 141300197744817)) (lf 132507192090855) (lf 3244381)) (node (node (lf 1384489) (lf 9372062987713613070400) (lf 1384489) (lf 1384489)) (node (lf 16107839688) (lf 8117360110635189665818) (lf 16107839688) (lf 16107839688)) (lf 8389599349) (lf 1008911878976176192))) (node (node (node (lf 106507) (lf 131953878499386) (lf 106507) (lf 106507)) (node (lf 1482931) (lf 1153019920428040206) (lf 1482931) (lf 1482931)) (node (lf 12913288357932333449294) (lf 130855172161606) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 1153061709118619886)) (node (node (lf 8043618172539877081226) (lf 8855401009271242670104) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311917) (lf 6936669403027247153164) (lf 68723839311917) (lf 68723839311917)) (lf 7584145509) (lf 3195163)) (node (node (lf 10625756950164884652056) (lf 9150666016837537234984) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 811075) (lf 6493992582353198022670) (lf 811075) (lf 811075)) (lf 62129856946257) (lf 3260781)) (node (node (lf 33538124849165) (lf 9150548947436481200212) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283858) (lf 8781713113267584204826) (lf 134155184283858) (lf 134155184283858)) (lf 974951) (lf 86871619387416))) (node (node (node (lf 9961593097067773902854) (lf 136353669906516) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515671) (lf 936847139521822752) (lf 1515671) (lf 1515671)) (node (lf 70925010313297) (lf 8781587024572645507120) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590849)) (node (node (lf 51129505521677) (lf 6862999529118679597084) (lf 51129505521677) (lf 51129505521677)) (node (lf 7084401006900703232156) (lf 96766418878476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8255283307) (lf 3211569)) (node (node (lf 1017911383462019235) (lf 9150611975841031946284) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027399367) (lf 7305757407988951777294) (lf 14027399367) (lf 14027399367)) (lf 70926083956785) (lf 3383707)) (node (node (lf 1062946280693858444) (lf 9372026976508780085344) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120885273) (lf 7674638256163890004000) (lf 8120885273) (lf 8120885273)) (lf 8523849851) (lf 136349911810076)))) (node (node (node (node (lf 1335435) (lf 105564659515436) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 12013633548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 68725987057749) (lf 7305703376888051138596) (lf 68725987057749) (lf 68725987057749)) (lf 70926889361469)) (node (node (lf 10182981059645553180676) (lf 5829873772398985314328) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 16711688377) (lf 16577839214) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 9445804931310846591046) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700960)) (node (node (lf 990895282853224588) (lf 8412670146501176623132) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325151) (lf 9445624755439914237964) (lf 17114325151) (lf 17114325151)) (lf 1135039063399416036) (lf 3195211)) (node (node (lf 1026919682631049378) (lf 1080973874617516096) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 909391) (lf 8707601877799440515098) (lf 909391) (lf 909391)) (lf 2007251) (lf 1008889888743620632))) (node (node (node (lf 13355835527) (lf 126455514972206) (lf 13355835527) (lf 13355835527)) (node (lf 132503030833321) (lf 806229005224329230) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103053717661) (lf 129754184122416) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345131228)) (node (node (lf 12416458905) (lf 9150359763266782461976) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026797) (lf 5903597691702104670220) (lf 35738222026797) (lf 35738222026797)) (lf 7449927779) (lf 3326221)) (node (node (lf 7010483411371519295630) (lf 8412490009113151242280) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557105825) (lf 7674539167076483022862) (lf 106115557105825) (lf 106115557105825)) (lf 132507192058031) (lf 3162463)) (node (node (lf 11879653543) (lf 1117010368754810966) (lf 11879653543) (lf 11879653543)) (node (lf 14430150867) (lf 8117414153830718210074) (lf 14430150867) (lf 14430150867)) (lf 16712114405) (lf 1144019867797536832))) (node (node (node (lf 1171595) (lf 123158187999296) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 846775146571595802) (lf 1482805) (lf 1482805)) (node (lf 6510321745) (lf 130855843250256) (lf 6510321745) (lf 6510321745)) (lf 2105473)) (node (node (lf 33537319477275) (lf 8855464059666025971736) (lf 33537319477275) (lf 33537319477275)) (node (lf 95509714830349899516968988) (lf 8781343810401557757964) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 7584145449) (lf 3178785)) (node (node (lf 106113677910173) (lf 7084387488397454164012) (lf 106113677910173) (lf 106113677910173)) (node (lf 1867976) (lf 96766553096206) (lf 1867976) (lf 1867976)) (lf 7584210993) (lf 3309935)) (node (node (lf 103915728511141) (lf 9298185950421209350228) (lf 103915728511141) (lf 103915728511141)) (node (lf 712775) (lf 6493992592248802672672) (lf 712775) (lf 712775)) (lf 2023655) (lf 105563317338136))) (node (node (node (lf 86871016292486) (lf 136353804124246) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466519) (lf 1112497970618089508) (lf 1466519) (lf 1466519)) (node (lf 6510223393) (lf 7674737350748855124028) (lf 6510223393) (lf 6510223393)) (lf 70926621089889)) (node (node (lf 6241624093) (lf 8412526031313100505116) (lf 6241624093) (lf 6241624093)) (node (lf 9298010295745849426076) (lf 120955675049996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16846266603) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 7084387492795500675124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 745551) (lf 8117459183229922230286) (lf 745551) (lf 745551)) (lf 141303419363537) (lf 10201686040)) (node (node (lf 26941189316623) (lf 9150621013826612281444) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120967193) (lf 8781541979780278698016) (lf 8120967193) (lf 8120967193)) (lf 8523833403) (lf 95668115193886))))) (node (node (node (node (node (lf 90119) (lf 131951999451166) (lf 90119) (lf 90119)) (node (lf 97318524477583) (lf 9372081028500401651824) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794139) (lf 9445669802431304302624) (lf 1794139) (lf 1794139)) (lf 17114816747)) (node (node (lf 221203) (lf 139653010145376) (lf 221203) (lf 221203)) (node (lf 2023591) (lf 12617932860) (lf 2023591) (lf 2023591)) (node (lf 141302345375905) (lf 8707854098070271393852) (lf 141302345375905) (lf 141302345375905)) (lf 141304359002361)) (node (node (lf 103914386186381) (lf 7084387479601361141788) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 7674638245168773726220) (lf 8523341871) (lf 8523341871)) (lf 68726792429613) (lf 3408193)) (node (node (lf 95119098552483) (lf 8486466143189543338036) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925339) (lf 9445669792535699652622) (lf 1925339) (lf 1925339)) (lf 132507057660081) (lf 1638539))) (node (node (node (lf 303109) (lf 126455380754476) (lf 303109) (lf 303109)) (node (lf 62125695688745) (lf 891811141905858572) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839366271999406669852) (lf 8707755005684329529380) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224768189)) (node (node (lf 10268893319) (lf 6346391613663047041048) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 1112503468981616688) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 9445795929609149972560) (lf 7852630117) (lf 7852630117)) (lf 9482761497348356702400)) (node (node (lf 34636831121423) (lf 8486511165991677591580) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862567457) (lf 8707854071681992327180) (lf 70922862567457) (lf 70922862567457)) (lf 1957999) (lf 3293521)) (node (node (lf 15503532199) (lf 9150593972437638709312) (lf 15503532199) (lf 15503532199)) (node (lf 184724396580942) (lf 120956614574106) (lf 184724396580942) (lf 184724396580942)) (lf 2056419) (lf 1116978478823964700))) (node (node (node (lf 13490266247) (lf 105565196386356) (lf 13490266247) (lf 13490266247)) (node (lf 1080969475564880044) (lf 16577052686) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1135030266232471708) (lf 120958896275516) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9445872510601273245884)) (node (node (lf 87421711769747) (lf 1035937875659374616) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723570860085) (lf 7674485122781442850828) (lf 68723570860085) (lf 68723570860085)) (lf 131407143526599) (lf 3326223)) (node (node (lf 855771350710796430) (lf 1117002670025932840) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7121298999747529801888) (lf 6936696425724523053070) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1080995317913796782) (lf 3342687)) (node (node (lf 1417261) (lf 1080990367828803686) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 8781541976481743814682) (lf 14698569875) (lf 14698569875)) (lf 16980549813) (lf 1135030260728823904))) (node (node (node (lf 1206988891270258698) (lf 14362935382) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1098981675520925874) (lf 1062947928685772826) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 794657) (lf 140753327095916) (lf 794657) (lf 794657)) (lf 70927023808609)) (node (node (lf 33537051025421) (lf 6862963500321660567580) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 8117288045344570212364) (lf 103916399599773) (lf 103916399599773)) (lf 8121098281) (lf 3195173)) (node (node (lf 123708011454621) (lf 1080973873275338796) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027664488512300269574) (lf 129751902421006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7584194609) (lf 3252619)) (node (node (lf 130304007577741) (lf 9150666042126304673878) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108003719927611542) (lf 108862389141536) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956283577) (lf 86871887822876)))) (node (node (node (node (lf 286739) (lf 13423149096) (lf 286739) (lf 286739)) (node (lf 131403519221903) (lf 1112467182681440268) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832853203) (lf 9445804910420125663264) (lf 14832853203) (lf 14832853203)) (lf 16846119099)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 16577593424) (lf 8120639513) (lf 8120639513)) (node (lf 140752589553824) (lf 8781587036667273412678) (lf 140752589553824) (lf 140752589553824)) (lf 141304358904001)) (node (node (lf 121506840682637) (lf 8486367050803601473564) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575583) (lf 7305757406889440149516) (lf 12953575583) (lf 12953575583)) (lf 13429788191944845590572) (lf 3162439)) (node (node (lf 99517413531813) (lf 8855473082258443518004) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465223) (lf 9445804900524521013262) (lf 5436465223) (lf 5436465223)) (lf 1085498367919390896) (lf 15436177510))) (node (node (node (lf 4765048839) (lf 139649520484396) (lf 4765048839) (lf 4765048839)) (node (lf 11216124835161333678124) (lf 990890333708189708) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709890978005) (lf 8707800041680603316260) (lf 123709890978005) (lf 123709890978005)) (lf 141304224719069)) (node (node (lf 10671546503) (lf 900806797093486616) (lf 10671546503) (lf 10671546503)) (node (lf 855787295844221082) (lf 1062963873282097232) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789605) (lf 9445804952201567518828) (lf 15369789605) (lf 15369789605)) (lf 3547567)) (node (node (lf 88521357615255) (lf 8855473069064303984668) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228421268288241696) (lf 9445795892225754628108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 110621361578709332567834702) (lf 3277145)) (node (node (lf 15503581351) (lf 9298239982621621616704) (lf 15503581351) (lf 15503581351)) (node (lf 184725470445649) (lf 6936768489915630878746) (lf 184725470445649) (lf 184725470445649)) (lf 1859763) (lf 1116979578335592478))) (node (node (node (lf 13423149190) (lf 138550545711156) (lf 13423149190) (lf 13423149190)) (node (lf 483379) (lf 990890333842407438) (lf 483379) (lf 483379)) (node (lf 8523620383) (lf 114362497499206) (lf 8523620383) (lf 8523620383)) (lf 141304358985967)) (node (node (lf 8043492070650799079562) (lf 8855392002071987912728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977629) (lf 5903651734897633214476) (lf 35738221977629) (lf 35738221977629)) (lf 1108016365720846502) (lf 3293461)) (node (node (lf 53330676293663) (lf 9150611973642008690728) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602263833815416992) (lf 8707583856803861233678) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1974385) (lf 3391851)) (node (node (lf 33538393350157) (lf 1135043458961997944) (lf 33538393350157) (lf 33538393350157)) (node (lf 761941) (lf 8781587012478017601562) (lf 761941) (lf 761941)) (lf 9298276040562678857908) (lf 1135043454868357240))) (node (node (node (lf 11543879818) (lf 16644636792) (lf 11543879818) (lf 11543879818)) (node (lf 1515699) (lf 16577200160) (lf 1515699) (lf 1515699)) (node (lf 6510321745) (lf 8781541988576371720240) (lf 6510321745) (lf 6510321745)) (lf 70927023611969)) (node (node (lf 4093911069) (lf 7895981168451274506268) (lf 4093911069) (lf 4093911069)) (node (lf 103915996946589) (lf 6936714439023520940044) (lf 103915996946589) (lf 103915996946589)) (lf 1621361844068057128) (lf 3440943)) (node (node (lf 1008911880453062808) (lf 8855446056262632734764) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 126457260597382) (lf 7674638246268285353998) (lf 126457260597382) (lf 126457260597382)) (lf 8657969233) (lf 3375485)) (node (node (lf 130304812884109) (lf 8855473106447699329120) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167513) (lf 130852622024736) (lf 5839167513) (lf 5839167513)) (lf 136905708437688) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (node (lf 1071961176731410598) (lf 1112477078286237708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16846119067) (lf 120957285662756) (lf 16846119067) (lf 16846119067)) (lf 68727731888189)) (node (node (lf 10182981046451145162756) (lf 138555109113976) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16711622837) (lf 16577822828) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 9445723866517553774662) (lf 15772459235) (lf 15772459235)) (lf 141304224686273)) (node (node (lf 990879889489084556) (lf 1008916278163537948) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325179) (lf 8117459182130410602508) (lf 17114325179) (lf 17114325179)) (lf 132507057823917) (lf 3293511)) (node (node (lf 810742502202319010) (lf 9298167921729048674362) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 647239) (lf 90170288537626) (lf 647239) (lf 647239)) (lf 2023669) (lf 711652313336627224))) (node (node (node (lf 1630343) (lf 13423198254) (lf 1630343) (lf 1630343)) (node (lf 132503030849709) (lf 1071933685114978316) (lf 132503030849709) (lf 132503030849709)) (node (lf 139103322218709) (lf 108863462883376) (lf 139103322218709) (lf 139103322218709)) (lf 141304224522429)) (node (node (lf 270361) (lf 9150296712871999160344) (lf 270361) (lf 270361)) (node (lf 1126004372998078618) (lf 1062970470351863900) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443547813) (lf 3244301)) (node (node (lf 105014166282383) (lf 1008916278297755678) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744801) (lf 6493947546356924235790) (lf 141300197744801) (lf 141300197744801)) (lf 140203907735787) (lf 3277149)) (node (node (lf 3288670245) (lf 1008923977697722454) (lf 3288670245) (lf 3288670245)) (node (lf 16107962577) (lf 8707655920994969059354) (lf 16107962577) (lf 16107962577)) (lf 8121131061) (lf 1080969473014235200))) (node (node (node (lf 122891) (lf 138550948364346) (lf 122891) (lf 122891)) (node (lf 1532083) (lf 806234503587856410) (lf 1532083) (lf 1532083)) (node (lf 12913153246644708950046) (lf 140750776959046) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 1153061709118619838)) (node (node (lf 1286173) (lf 9150548914451132366872) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 7305604284502109274124) (lf 33538661785629) (lf 33538661785629)) (lf 8121016421) (lf 3244315)) (node (node (lf 10625756967207516225564) (lf 6862999537914772619308) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15369674953) (lf 7305649321597894688782) (lf 15369674953) (lf 15369674953)) (lf 62129856946225) (lf 3309933)) (node (node (lf 59927477723173) (lf 8412724220483030745172) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 9445795899922336022554) (lf 1761367) (lf 1761367)) (lf 974935) (lf 92369177608216))) (node (node (node (lf 9961593105863866925062) (lf 123159664394326) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023609) (lf 1112503467907874848) (lf 2023609) (lf 2023609)) (node (lf 53332555735073) (lf 8707854091473201627184) (lf 53332555735073) (lf 53332555735073)) (lf 70926889525345)) (node (node (lf 51131384602653) (lf 7084360458003596869660) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697964) (lf 103363488743436) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13355992209000642732130) (lf 3309873)) (node (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 1646791) (lf 8117414147233648443406) (lf 1646791) (lf 1646791)) (lf 141303419363565) (lf 3408255)) (node (node (lf 1062952877965025420) (lf 9298276029010826690656) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120967253) (lf 7305757417884556427296) (lf 8120967253) (lf 8120967253)) (lf 8389615675) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 13423181868) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 16577036300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555767837) (lf 7674638258362913259556) (lf 53332555767837) (lf 53332555767837)) (lf 68727329366109)) (node (node (lf 2080579607) (lf 6346382606463792283672) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 17181335680) (lf 12416524441) (lf 12416524441)) (node (lf 15772442787) (lf 8707854109065387671632) (lf 15772442787) (lf 15772442787)) (lf 9482770506747171700928)) (node (node (lf 1302559) (lf 8265105201110486532124) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8117504218126684389388) (lf 1581121) (lf 1581121)) (lf 1080994218402152620) (lf 3178833)) (node (node (lf 1026919682631073957) (lf 1117002671636545600) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 647183) (lf 96767358402586) (lf 647183) (lf 647183)) (lf 2007219) (lf 1080947482781679640))) (node (node (node (lf 13355901063) (lf 131953073193006) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 1112473779885522958) (lf 132504104607917) (lf 132504104607917)) (node (lf 1135030266232520916) (lf 130853695766576) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513900345131196)) (node (node (lf 101165808427158) (lf 9297933715856727310360) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026781) (lf 78074720927756) (lf 35738222026781) (lf 35738222026781)) (lf 6913024071) (lf 3162383)) (node (node (lf 720663361889681550) (lf 8855211866882985787432) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 141300197728433) (lf 8117261024846317568014) (lf 141300197728433) (lf 141300197728433)) (lf 140203907735727) (lf 3211615)) (node (node (lf 11879653541) (lf 1144031966519083094) (lf 11879653541) (lf 11879653541)) (node (lf 14698586323) (lf 8781496940485470027802) (lf 14698586323) (lf 14698586323)) (lf 16712114389) (lf 136352864755832))) (node (node (node (lf 1269899) (lf 131954281152576) (lf 1269899) (lf 1269899)) (node (lf 4094074917) (lf 1112492472388780058) (lf 4094074917) (lf 4094074917)) (node (lf 8657838173) (lf 140751448047696) (lf 8657838173) (lf 8657838173)) (lf 70927023841401)) (node (node (lf 51129505521691) (lf 900806797361922076) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557187765) (lf 87970325725196) (lf 106115557187765) (lf 106115557187765)) (lf 8121016361) (lf 3211553)) (node (node (lf 123705863954589) (lf 9297996777246626889772) (lf 123705863954589) (lf 123705863954589)) (node (lf 15302557896) (lf 103363622961166) (lf 15302557896) (lf 15302557896)) (lf 70926084202545) (lf 3482023)) (node (node (lf 97318390243469) (lf 8855446079352376918102) (lf 97318390243469) (lf 97318390243469)) (node (lf 712727) (lf 7305649331493499338784) (lf 712727) (lf 712727)) (lf 2023639) (lf 13423018008))) (node (node (node (lf 95667109314694) (lf 126458870415456) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564839) (lf 936847139790258212) (lf 1564839) (lf 1564839)) (node (lf 8657838113) (lf 8117459208518689669180) (lf 8657838113) (lf 8657838113)) (lf 70926621089857)) (node (node (lf 51131384569869) (lf 8486313007608072929308) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808193998979228) (lf 129751768203276) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16040943843) (lf 3391803)) (node (node (lf 88255274414894044227608610) (lf 8264979113515059462196) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 876623) (lf 8707754993589701623822) (lf 876623) (lf 876623)) (lf 141303419363505) (lf 10470121500)) (node (node (lf 61026184060943) (lf 9150666049822886068324) (lf 61026184060943) (lf 61026184060943)) (node (lf 1549304248956272724) (lf 9445624766435030515744) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17114833147) (lf 98966650126366))))))
set_option maxRecDepth 524288 in
private def p23896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17436f815708b20edc036839d08da11846ba8109192e15f464a4d75978e15f45e44d238dee0e445f38d47023e36041918d6b07020dfc1be8d230a1a0e7464c8d751b07116423683b70afa326a6c0c3231ad60dfc646850d0ea61db436f846702ad359611786f50eda1d4c6bb4d4987020dfc6468d491629348e1c0837d1a461d426a3c6f71ad6351c1918d649ad7071c6704d6586fe35dc02e8d6b0ea5351e37b80611ac91bde37b8d4717ee03b45874d4781f203bc57146f787020dfc37b8c81161e074c6a446f780ba0dfc6ac8d4706461bdc58c850d0ea61db437a8d808def35646a3832300ba0e0403386bb0e8a1bdc6c0c22f03f600c403f4d5983a2073c58c4d47870235646a38ae29aff1c1435e4d7d872a2d82690c38106fa34826bdc03119d51b8e3ad86e29aeb055c6ba86de9a3f0e041be8d1f15f135e63b687329aef14346294d758eda1b546904d73836a012a6b8c4a306c10f9e2ef83e69adf11f41d74d6d8eaa33742144d6b8eda1bd411781fb010135a66218d6783a2314a6b2cae31abf016c6af4d6381ee10a26b0c05d1abf00c403e4d5d8d7a1c1439483ae9ab701740874d5986fe2fec5fb81d10a19355e69f87269aab0dfc6a74d25822205ba36cc0db1a4a34e2318c75b0db1189e31386310b65354e01b837706dd354610a854c99cf06dc6734d1f8ea21d5c3b587450da61aec68f4d4f9a8201926a6c1dd0485352e31081db01fe35262868d47997a019a6a2cd0b0e710cde19b83430515350e12d82590041350665e850c8a7f1a9c29f86a09a7f1d1437b4d3d8e521cec1d3837d084d34ee231846508b6328a69cc055004603b40314d37809e013414f80be9a6304d409b828a9a5b008c0348cbd0a15342e3a287568a6f14dc1c647cf815a0f923e2c5db062e342a32bc5db0cad1eee12a829504cd0abe12b82ae8f7315f41db421b8f761ee43e786790f95050e696814304361f12678c27504e2051a3c2c7850f251ed603287a9874e1e7635e87050e510abe18a82ae8ce71e4c339878a8f33176467845f18bb217c23c4c29900951df614d8d308bdb1db43a941518f261e243be414f854617b20a5c14f0f6a052c3ce414f82a2053c3cc415182a21ea269ac3110d1e0d32699c0a5017d34c61a68281017d1e261fa87889a5f09c405f47819a5e1e0402f805d024a04a459b4d2f8292345a696c1430f7134ae206812d018534a6140834c9a4f059c1a54d258d66348e3b586d31a43021c0614d1f80c6000c0614d1d8e1e1d42567c0c319821aca3d6c3bd07cd1e5e38987670d851dd639e876b0e3d1bf63ba86fc829f053c3cb414b829605443d64abd80be017402d8acf025a2af2683c1a709a10a862ec82a10bd917ae2ec85ea8abf15d42b5855f19491f462ec85ec8f87170c28a863c86370c6c2a347b78fa21f0c3e586810f6d1f4668387d10cfa1ed23e8c67f0d021f0a3e3c05b0f8d1ef63de87d09a2b171c13447bd9a2a1ef256dc0fd15b5346e121857b043d34662ed85ff0ca91f3612a82eb0522171c13347bb8f7619d433887b68f771f3433f87ba8f0b1e5433a87849a2f017c02e813e8f932b7c57e80df15a11ef63de86810f911ea60a687a884d709541354d158cce19a43da4d0f80be095c68747c78a3207da0a1c1430f8e19d43da41438ce61a043dd413f827e0a040a14d1382aa1ad4688c76d0dbd1c2e2e386408d5f1abc3854d0f86160aba3b0c5d90b820a5c2f546b18d621d842ca4d0d892a1342685c60b0cad14f60d7853d09a534262e582689a0f1ee434187c48cf7095c33d426984aa09a2682cc3d03b22bd2500c1db18690aa62fb824f055119ee3058a00843719ec3e74219843209fc10d41b382e206ca366c75b0d99191e20980ce84cb095413246438c8e16643214d038bbe02a41de83e49a0317642de88d099ff170c3228cfd8b4e12e267dc257055d33d62ec8cf499f3171432248d38bb2234a67bc5dd03561274267434f8b3216a41ea434b869e09c41a54cf5854216fc2f74a03935627d433f89f88e9b26b450186631409043e087806c8d231a4418886568d5b1ab43a6406f80b607b40374cf384fe0d22678c29d0be133be13686ef0ed21bea46dc5d9054217c23e8c7d10f8a19bc3dc475f83be01ba378c75f0de1235e0d384d291a30a842f748cd871200821f5c8cd11a2235c1f588da99db0a8c2f848d3854617ba466c8cb11a60fb446648cb87e20fdc4654ceb80ba01fa674c5bd0bd1339e01281cb00ca339611686b50eda1bd2671c05d00fa01fc027804d01620c6414f8cb899c3016c0374cdf8d7233763ad873699b713e466d817509a212d42a283610a3a18242e283bf0b65336e0d581a90a8d336627c838c8ddb1d143764cd78af213e428f4cd58056334e0ff80768dd30094374806580aa01922f6c5bb0bd901de02b807699a30a7c0e24ccf8ee61d8a387c76b0e1d33362ab850a999706fc0274cc9805601da663c5790769259626089648d1717fc3454cc58d661afe3b586be998702ec1454cc18ed61b4a65fc6d50eda1b0265ec7570e8a1aea374c1810d6e1d9c3744cbb8952142a180c301049e0af4154468b8bb61a2c32b4cb98bba069c1454a01862e0ada4aac1890041254e14d8163017d138e4aa8a0109c6254a4aac4d509b2255265bc1a7099d32d605483e499670e2c658c1870041) (q (ReplayFast.packedGroup 6 0x3ec0334d9f9982102c062801180221be26cec0870189366e26083689b331d1438b4d2d837e012a695c20f19d5338e1ee876495ef10343a74acf83a61dca465c6b50ee7008c032477183fe33223b6c12d0e7a1dae00480748ed307dc3f54767837a070c145476580560d9a3b1c03d00f91d7e0188ce28eb70154696474f80462b3a3a5c38f07511d260e88af68e7b0164695470d80b61d7a382c3fd119519362e9864c818b0164062436586a20d921b4c35106d1030e02c80c280f3015c03c407b80ae01ea03ac05700e90d9e1a8836680c70154031406780aa019a034c05500d1181612b86048e031c34380426d8ed209b2381c7050e051b6e38286da8da31c1436846c78e0a1b1a249c76d09250eee3b683ba870b1db41c240138eda004a373c76d0dcd1cbe3b9876289ef1dcc27b472d8ee61dc237fc7730dfd1cae3ad872e8e3b1d9c3a5471b8ece1cb2389c7670e251be63b586f88d531dac35446fb8ed61cf22cac7650b2913de3a784f689271d2424943bb8e560eea1c2c71d07091be638d838484db1bec13646ab8df209b2009c6ab00251aa63548012820304040364cc98736015c664414f8bb2053a683c5dd1a0d1f3e1e287ce8a7b177429e4d0d8bba3432348c5db0d21191e02f864699db17646764ce98bb233a2468c5d911a1235e2ee88d681a3017c06840cd80be0332069c05f01a5035602f80d48107017404146558bb6195215bc257056d0ad612b82b48cb7176c32d40cf80be033a035c05b00d517be2ec85ee8bd317642f446598bb61962048c25b0121099e12a826689a3177426844cd8bba133265bc5dd196d133e2ee84ce89a71774269417584b205d203ec05d00f901b602d806c996b177c65a43e38bbe0f8a1f2c5df07c90fa62ef83e88e871d6c3a14acf80aa03840438acf00d1365e1e98d95896e0d826c3c4111b0d364e2f188909b23070c0de8133025e0a2a6c7c0bd0386012a3aec3dd070a0d9c38e876d0e2106ce10381b28e8b1d143ae4d8d806600d41454d8b8bc6271235ec6bd0e0a1ca41d44d898c4210a2667c26d0b2a333c37c407f80ba00ec108807e8b87170c3224737872e1cda6c3c40f0b65190e1cb86428a1f35142874d118ada314a36ac76d0da91cce688873295ef074c57b46b58eda1ad26c2c32b1899360e0e98c489b03182432b4d778c421432159c257062a0aca6acc37f06fa18846ac4d7590ca217433388609adb11e42144d69864608ba6b3c0f901fa2c7a6aec3bd0b6535666b6850c8ec71d8c2ca4bff80320662039c39700e52f1e251850a97270f3c2134ae3814a34da539c42714e335e4390496189460f2c1b047538ea61db4390407380e6310a1c0cd5d00c901ce039838118a2188462946c98eda1b22224c281068d0e061c0805b0e6e112403687b988721b661bd835a8893347c39b43818e6e01cc1c086d90c361124240839f17051b661cf8b7e8893186c224839f0f722e0a224c39f073a2e021c0cc531ab21cdc03983810c36112422c848309022ffc58e832301e6019c35a876d0dbe055c08f8d60889301cc30987371ab2186c691844904420c8c36c81f7076e15f41a5846712c11b66309861b1a4611241918a7108260e741c0837d16362f1c09286d894e3110c06b839d07022c6c0338467016e1ae43718158889301745718bff14e60e745fe857d14e2104c2078b9301ce359c21a892908920f8c4904d67822a111a538ca7314e2359621f83d31ab70f444174d49816e025a365c7670d950ac612b82b08da7054c369876b0db9326e018804e98fb1ca4372c7050dc920be3bd838c8f5b177c3d6477b8a0213fc2d9408180ba02023abc32302ad1cde1c88c4e8c870e441ce8c8e80e7310c6b3807288a7120c1d9407380e6114c321839f06fe0df45bf850d0eaa1d6c39b810f16fa03f43bd410f80b6043a321c07308a60e4463e875707423524321482d817a07040294643844207dc64d882d103a1974321848310461e644158667105e17fc6aac3110cad35261c8845318fa1d5c1d083251935348e2418d1f86f60eca64dc22103ee20a462a857d18ad320629c838c8eaf2dfc3ab8ac498fb2c5407c8d4880e701cc0778be68c0b181415840739ace2f9c191845307220dfc63e8c53189e14343a9876d0dbe2d841d0807318aa055c22c83b70afa11fc62b4c7d86460dfc6b2478985360d1a37bc45f08511a163c4816e88a7017437b868518fa114c37b8c8106fe0df46ad8c7f19c2071c28687550eb61cdc3bd4c7d8dee017434283910dee35ac229837f18fa313c68f850d073a32646918c9b1a8f121c3dc4d1f88a61bdc1c88c7d023e04c46278d1f1a47017432e83251ab601b4321815d10c5347e3a8876b0da60e746908d751792321624383b698fb357c37b477b879e10aa37bc6f719022c3c0e987578046355237bc4530dee3584098875701f22b5a3abc0e715f11bde6ac845306fe358408f81311aee0e043ab8d1f0e8a2b5c35d806688a701741c8837f0dee348c6408bf718fa35a428687530eaa1db43ad86df0ef61cdc229868581ae01b2229c39d1906351c642832b08da1a1422981569a8f0df42be83b708b212042148c7e9a471bdc69180d700ba01b2691c3910dee35ac02e837f06fa2f9c1918d47023e36046918d850eda1d4c399850d073a2f1464c8d830852324c084806c9b0b) (ReplayFast.packedGroup 6 0x34da781c08f07913c062e283d49dff18d42924ec19d82019a77ec02300c61e743a543ad88f60eb277dc0e70ed93be639283a68f531ea40314ef7807a0db277ac3930ac20ea2779c38f1da93bc600f819a9dab11ac1d34e399c72012a3b2c39b0ec925661ca83a6928f038c043873c91d3075403442d3822601aa147c36f07cd027e2e8828f013e09b2167c2d305ae0b244be42c5859e0afc47282bb11d10afe16782bf058a25624a1ced5128e136c4a1495d8722255e23183a6859f239c4ab82cf12b93ba60e78a011879258e12b82551dd1257e1ee8b0492b7044417d47098e12258c4ad82bb12bd1c26384895d058e2562384c2c105a2255a378c6f10e11051e05281469ddf029c05180209ddb0e5403b4eeb822218dc2234ee982220d0431b82f88edb330435f839f0ed918c631887249c2f06dc12f81849bd715dc74e49d19c2e274436080031bd53b9e0e7874e9dcb00ac74f4ee3815a0082770c4df10dd3a860cd859b04cd232626383728e5b173413445f58bea3a84311872d0eed0ff61fe8ee1118a0fc44644ee187ea0fcc4e243fd936e230c1fe89bc80f700ac1cd807a9dbf118c76ec39107593b6e1ca83a89db30e1c76bc5770a393b5627384dd13913b4e1ca8b6c9da30e1c767c5dd0bb615124edc0e700cd00fe01f836e93ab08bc3798cc893a3385c382ccbf0e790fae1f5870513a20fcc1f789da93a327541fc89e08e0b0fec38283f513a13b362b9874a9d9715f41d84ec9879e3b0a763c4f307261be2762c56d07553b0e07d8eab1d83337c213438588120e441c2436980560da275fc319042d3af623783a69d77036c0e980669d5f1ad435f8eaf00c5068e026804f0346334275cc1131d6f078c0354d419a8201a23afc3770ebd37262058dc89d6b0f3c6dd47038e061cea759c1311ac13ac63ce83aa9d5f000403a4ead8e421ad4755c02301f6018a301c6590caa09c42cc85ea835300846a181a905151806300860307193aa6109813701013a9e6808cf506bd3a9635286a30b76234265ec025095232f2751c03d19d53a862fa864c9d3f0e541d486c700ed3a7627c85209d3717fc32b46f788121bda74cc02503b201922a3c57b0a8d3a5e1c9855b07511ba625486e89d2b130474a4e939b36156c7494e9589d61ab438b4e939d021d2a32dc31d0cb53a46082841308813a3e71487209a7b35fc69e4e8d81ea018a745c1fb010113f621f84fb89fa13ec1e98e8987a216ca743c34504951b1e36387289d0b11dc1d34e838e3e0e9271dc4b51c753a0638987229cff29c42164cbd8a1632f40324e7d8e9639ee3ce80649cf30ea4465c8cb0e4139de11680790de71afc3794e75892a0dba739c4f90a911c060fd87009ce300ac1cd80749cdf1b1c7154e6d9abe0c646bd4e6b83fe01e2302c0d30c0a033a3afc0370ebd334e1d08cd29cd30a1410b4e67888611042e286010b653996043803a9cc71cac38a4e61877a0f5271ac12908c238d272fc417082a397625584b10b6537c636a8df095c72b8c0264e5b821201b272cc3dd13751b5e38986d68ebf0db43af836e9caf155c3ad496b87ba25aa72ac0b107d133362798ccc9ca738a43884e51873a1be23a0c0db081a049422b873f0e821b5438980c300120d9a727c3c90b651b46368873a9c9b0844109828a9c9700c46964e498062332a723c3c507cd391608f807c9bab11846ea4e4383f633aa720c02300c51c0608f8082831b063401045958e02165201dc125081a030a01cc03900760a2a71fc417082a38f66d383609b370e646cd4e3b83c2067a6e2c40b024237140614e398032066a6a4c3cf1a9138de09484671c6b38ac719c1551c631b8c3624e2f8d7e38ae1cf8e2a9c5b021c04b4e2b825201d2662c02b0736048406d8075198a018a302c3150c09375e25a8dd69c531ad469c4e2788be1092712c1ed00d5388e36686b89c43072c0324e1f825a1d3a70ec3dd1c1d386e1ee8e19898226e270bc39f025a01e270ac3dd1b7638047074e1380fe34c46b04e11890a110a707c39909820d92706c4fd09f616ca705c5cb04d5382604380e10e79381e1b481fb0976151a702c31f0465380e25a81e1037e0d840cf81990b9a006402580bd04cd380638987349bff0f741b34dfd9b0e16cc27e838c9be70e7c6f94dfb803e06626fcc29704cd37de20a85b29beb0c4c3024dc381c2370a6ebc4f903c2375a6f9c12d00e937c639f84569bdf0f744334ded8e2237ae35a80689bd31d9c0254de78c6614726f2c3771bc712d41ae4dad806e0ddc6e58dad06b537860f38ce08c1712d41b04317862e182c32d4ddf892a133a6eec07d00720a2a6edc3bd07c9376627c8dd78af6147a3ddc5cd0f75031620580c49bab10242134cc3817a330a6ddc4091b75374e22b8dd18e861c52276c4b10a4617141b0417b89da05ec2744dcf8b8a19026e6c3c10121372e1bb80370099372604380e50185371e05580af0041371631886c500e9370e04380c29b831b9c0c04dbf8c3215ac2884dbd802e01326ddc45b084d36e61ad8db78b9212e26dac027030a258404d4db3806e00826d8c091004136be30c856b0a1936b6681836c9b1b363402547078cb61a7a37fc6ff0e0d36ae1a2857f049136a628683830851369e25784b70b651abe35785949b4b02ec3b34da3806e0ddc02740119982102c00880c29b43))) (q (ReplayFast.packedGroup 6 0x176c35250599a86330a82bc3951cf541560b780a502d9414e2c4904ca0a31c3c671504f89e61554285504d890e0ee2361c6c30e26338a825ccc31b1941260ee824a9d9712047654d6d81ea18646b645d38ba6175429750478826042c221504581c2018a09bc0311bee40048058136a087119c80c46b188c21ac2709c0311bee384a820c173004140fe130828aa07b06bc269503b88260352672cce51e1d40d61c99034a073072c61350378396306281ac4f30a6135166a285109d0715541c98e82a0673b7c818ce811bfd3c8e3a983a483d307a4791502f898213aa1b9c7231dbd04de02e8ea30ec604dc69881a9035e1f3c1b94df7817a37da816c7530a2140ae1928c06a0531884213403b8daa00ea369c1250da63992813c323202302dc808502586221962728c0071ca1408e0b984a09b5303dc6d448dd91ba27fc1fa89e29cd30a0473450219a161442045c08b0041407e12a825903353ed608981f282f3156c7da401382f2004a80ec28504e602fa80dc1c103760a2a80cc3dd201d35a60e88d68a02f007c0cb4d7783a235da399c7cf0041037e20580de884f0564399842c81bf037c2135015814a022c3235013820e07ca808c0ef02b1403e092840d08ad399e733838c9d7f1d8c75f8ea2a01b0cac119500b80ba00c46a14b9581c203b407d8b94a013095412c819ca00f075460a5005867a0bfa801c3870a4140062ee85df007a0dca7ffc13101a13ff67fe80e701fe2f4a7fecbbf01d23222105c20b026e020a057c20f1d5213e42bd8549015e091c2d583450cad3fee0f2863b0a4939ee73d83a89ff317741b94ff783ca3daa7fac0f51ba93fce28e8387087d3fc61c9855b07493fbe12d825701a5388e711809a9bef07040254417882e37da7f6c3870a453fa63908edc9d2f178c2024ddd8b8e099a695ceb100c532e67478e96848b34c46ee40af841e13e47f48d2b0a9209141238081015e0c7414c8cb89fd7123c2214f818bbe02c41454e178c6a3a6a37cc6f90e3d37160138e169b3f037c6e24741872e1d0238cc0591b3d004602c8010873734647c042cf87361c6215fc2cf057d387e2068e1e997b076465e4d4b80aa352a671c39b19c5276e0ed89da9dd30ae47744a0183a628027f4c20f0a8d124e1aa849287770d4c1dd436987360da27f3c5bf0bdd3bae2428eea8e5b0a5439647ad81521eb23e7c5df0f9d226e44c88650cea226a7f2c33d04953f8e209838c9fc300dc1bc8cca9fbf104c08284429fbb1c847edc47d12b13f6631d8fc4849f102422b40c584a6093c062431b863615127ebc3dd1fab178c4de4fd382660ccc0b64fd186f2114a7e7c495196d3f362b283a89f970ddc1ae4fc986f60d727e3c4111cb93f16209810b0889369608182ab026603323b3c767009a36940274767806a00cc661876700a53f0e0f78ce09f8310247614fbf87ba24d27dec0090dbe1b2404b4fbb88ce0f741cb845699ab002c1b3479780560e6c3cb8cd49f733d2c3ce8f609f6f0e5475e4fb5898222327d9c47d1e853ec67d28faf8c6239927d6c11900d93eae0f98ce09f5300dc1bc8f049f4f0e4475e4fa587223b52358c4090851188e358876f0c453e8e0148e449ccb03647324fa183da148a716c0d91c591f863f083f510ed3e7e2df85e89f3b35e42f684270706142a7cdc3d1085e20ba7ccc3930aaa0ea237cc35108120e5c37c4ef999ba3be269ec46f1d5603ec1e78d3c9f2f0dd41da4f958b0e0ed27c9c37706b53e461ca8e849f1f0f2c7614f8d877a0f8a0b0c0311ac20dec1d98161009939462048e509f1713cc2a8850a9f1315943a54f878b023e161bd83b49bff0e5c6ff4f83815202fa7c0c6590f8a0c4417d45438a860e322fbc5f70c451bf637e82a896072c0c0ec8c669eff017c67d82b504e216642f74f7d8d260a743e84f7b83b230527bcc05f00b601745a180e115993dde18982b69eeb16f446945cb8c6e110a0c9c2930b96064c1344f7385de07da68bc5c11ee5052e0a48d1702953dce14b85ee9c0f0e6c7034f7184da1bbc1014f6f8b0a18d42904f6d862633ea711ce2300d13dae31d85209ed315841d74f678b7e234a7b2c02b0f2f1e5c6cd4f6385020f9239ecced11b6014a03dc12d0e7a32fc03d4f6181ea019a7afc1c91ad13d760898f469eb704240354f59839e03fc0334f5788de0eaa7aac25f109138860128e209deb019435a87211de93d4e31c85b29ea3234c0b74f4f81f201a27a6c1c91cdd1bce379822c9e9711dc1d54f4983d233827a3c1e900d5099614a82649e8b11f479a4f43816e05527a0c20f1af53cfe0158d9a9e7b00c4036815b01053cee23e83a49e730f3c2004f3794e210a279ace8f075d3cce74783a89e63006467b836e9e5f192c4fc4f2d86f200dc1b74f2b892a1332794c031038606f469880829e4f33940334d25867a349247dc3dd11f53ade0868eb6825f022c09780ce9e4b0a4c1324f23821a01aa790c1bb02e2065a78fccdf00cd3c7625984ad0b653c6e7588eaa9dbb117476e4f1986820cf42c84f17872615541d54f158ae60eba789c3930751381e01586bf0e1e381c03b4f1183de01aa737c32304652b8e0188ae31ac11c66671802b1cde1c62061c40b01be030a1acc37506b13c3e0e980649e1b12ac2588f0b9b0e10fa784c37f03b2142a783c37506b53c16026836d0152) (q (ReplayFast.packedGroup 6 0x81e09b81b3046a06fc7258f4106c6081c11b83a30e1a1d1c5748b2d08fa182c71d87ad1a2e1eec84d8b31091e082a3a3c237046a04dc10381b31c963d041c780b5037e3bcc60683dd08c6182c71d83cb0f76100484d872b181e1c948514237826e081c1b181b3046a06fc7258f4102c23014652860b1c761eb468b87bb213632a4247846d0417178c1ee89e0840f06cc7a082350e1a2c04103838f03663d045f78e8f1f99081e0d98f4102c231720d9c1b320022a2c85c823503664004724837b14e106ce11b8137846a392c05d8137006237dc10581bf1e82017482c81b3040e05c479584cd1a9a3a8211bc747046a1c3456f82350e1a3924018837715c60e8c3a381bf1c963d0411b8aa1163211f43058e3b0f760a5405f82811e5d2a8685c8ae2846f08d4724874706ee1c3457c82351c920ddc0188ae3037e08dc5508ae3098215541c990350e8a2d3211bc4c1006233ac2aa823695c71d1c0b082350e1a2bea3a3c2351c920ddc571874717cd319670690808e8f32e43a34ae3a1721d1e11a8e4906ee1d1c0b08c4e8e8f058479e84c1046a05841cc8e4b016a38741ee84670e2e1c543a2872b08020f2c3058747038e08d40df803118b613cc2a88531154307ec57180828e8f387438886b5004641da11ac2350e8e3d0454e4a7b82620242538c5dd0bbe37a4556474794f608d43a38a71200242e45144a7b806208d42d285a30b2e0a1c144805d1bc212e40ba836100420f5472d809094e308d48008a8b046a29ec3a382350ab613042ec85dd2166223c44681d9152e16142f18aa08e8f1d1c11a85a30b2e0dec7e48f9509711d1e5478235806201746a182350e8e3d043af8c548e271d7c0b08c8e846b08d40b0c1610e2508d63a38df114e23194018820b046931967a08b0094e342543a38a711e820e5c23183dd17562fbc36dc6db1cc929c684a8df10e8e3d045808de100da396c63280d718c642a45388eb4a12b1d1c84a4df1a14e1d1c0188eb3212a3d041b186431756118c1ee8e451b8710346f88dc2a14f1d1c7a08bef212a3bce69c86b50e423bca84ecd390d6a1c847d250959e8231726d0c0fb1b42403e85386b88e8f00c402e8d430e8d3cf685c8be8846b08d479e804a9bd313041ee88788e8f00c467580310e8e082c1038cc31bd209d41224ff19d6a314257bc11f15ed14a61b285291dbd1d1e7f887471bc230647f8875f18261d1c3af84c10aa2403a7f8c7130e8e42746f08ff10ebe314a7f8c747213a33843af81c717ce12a42a884f3212a11f428587531fe142763a3909d09820d8c6f0900f0ab6316a85ac4970a06166425c509d8aa213041b1900f99c200c47a0805d213a020c85b900f009608f4446509d99c208de0e38f41040e134c11b500f80da34cc052827304e2050472d80c700423cce0ba85ad0b361264413c3d506c11d1e389875f104e1d1c57c4f2fa136012c58e848f19da19642f18f2e8e8f209c85c8afa8db7403c36d8746904f209c84e90b50726156c3af8f3317bd42d63af8c22a13b209c85a909d17b542d660a8827904e425465c875f17cd42563af8c4e904f42e441381d5188a2fa405b90951c3a119c1ee87150e821cac5d284030802178c1e583cf18be31643198fc4904f42ec85a803119d61d7c7a0820709a62be42ad8826a17742d41c9855b1cf142e62ad837386e63872842d08500c942d657d90b5182942de46b84d3009609cc69950b597d21d7c627802501da41d279dc70f1c39209e2608237911a08dc4134b4d8e4e3cea571c04b169a090a389c37b15c50dce3898372a1670e4c73d80010e963a046cd507587ba01a483a8e0ea13312a484c4f3d9986081c79e50b1804e03bc12f8094a15f0f744ef50ad81520fa2855c6b50e423cea0c1c25f0305421635a90849dab3a3c76a4f298ea6413a275c4eb0e3b1c7439142359e5208d467050a997de15946b750a799ba3ad2509ca1314220a2a852ca1f143a0a2a4bac6cd0dd525ce1328052927b25cc49e84df12e92ef60708bbc990f03ec64350a38ade0eb2850c345090a05ba84fc3dd06c9426e0f2909aa13b03b42ad8efca137161412550478c76411a84cc1d909e615443ad4f538c6e411a315c62b1ea540560859014a12f314c0ec8c12a12b3dec62d4b4d814a2d1e14d80be950333c40b44a6b968e2d340798b76938f29ac07a8a809287250c4e589c709be251274bc47b1d2d1dae79f8c64818704843b580c2a12700dc1bc836c9ff7044419e81e50c760bfc7fd81931fc9401e8038c4491f3097c47c5091871e0e9a0d6c1a9035a0a2a846c2732119423e83a8ce2990f03e4643508d84e2087a5a3c0f501fe2d1a845c125167942265258a4d0b65421e1c38444a10b1c8476a50839fba018a840c63b0a4541fe0948e7085470a8c05f431586221522069c0d3019e0c540a25079841241e27eec6b51fb9092e19f824aa0fb0a2413b80bea0f7095412c8196a0f30834145507781da01a23e8c7d10bd616fc22250758e1e1aca839ce8f1f3141c63248d750cd219bc441506f88320e326a6c33d1a99345617d8d1505e9408681086baa0db00dc1b8506b8aca3b6a834c61b0a21419e07c8c44a0cb176c2a5506388121092830c0e11679353e1c184248aa7154c2798d4ea0bf15a482b505d83b62d7a6a7c61b1a9d412619e9048a0b700dc66546a58bb2) (ReplayFast.packedGroup 6 0x41c444340ab8156031c6e6480b99d60c6403e478f896a066228ac6331bd503a60748062878b0f1405680908453205c406822910150bde1bb905a84af295c6f48a4505ee145412b8a788a2b3b6c39086b504b62a1c4ed878f1b3d0bde2b2825a84af096c28280c10b56167c12b8255067a14540ee81110c7a0bda6f4ca450182096c68d87210d6a367c4b1878f13b62a1a3c7c0c10f1e29626cfc6b51d562a4268dd06b04b50fe61fc809494af096c528c565147700940ec8cbd06fe39ea51ac7271e2520460868f108faf097c425478f820a2ff23c1c1c50095145612b8255067a077417a425b952a096c3c78a7884b7145451a827b04de05dc0e28a83036e0ddc2d8827d07ce167c13785ef04b2096c3c188111032008402283f50fad28d628a83770b6209f41f3859f04de17bc2d7827b09a2378452b8a2714a228d42f18d9f1476161444684df102d28d644788190982137451a857b1121295e060859f04de14542f785af04f60ddc2688a3d072a01c40128a571a3639ec6cf888f09ba20626cfc4db09ce205268dc27b04f2071c6f48fe5067a346a544c21f0485295e1bb85b104fa0f9c528c047009205446a14515947a16bc2cf827b04de095c12a835d14a2295c0128787181a134443585ef10de136c26f905710da203c0e38de90482145417b4a579bc216bc2cf827b04de1e1c60684d1144e21ac2608a350af621b426d85ef10dd29460bb827b04de071454181b7101d28f68058a448f1f16bc13d84b50c16378c51e8de5008e33d42688d430f261e3c26b878c949f071c520ce4b087528f612c8255096a066a4e3c475085910ee54181cb14f1042622e8fc0819b019435a872112b90306805810904f609e4137827d214a10ec06089c7148229440e98a4f0e421ad40338ebb01ae033451e4a4f818210ec4e38a510ada35bc52049c7818210ec54a856d072a29b485580c114da10ec54a81d300ca3aec0008e2f14b1218e74f800120ad207654d81ff148910ee40e8a890876293c53680c10442019c71089c701ae036c2fb886303d6295a40eca6d103a303e35a87211add010e0218020938f2a2421d8a4f138e0302544c27904de09f40848f40938f08840338e2101ae271c0f58862903b15cc060443b818229b454383230442207413c826f068e10ec28c857310bd20760608a4f14da088413c826f068e2a1c191881c949f04240608a4f1f8e073c5434a4f821209ec13c826f04fa429406081cb14f207ac725486384f209bc12b825505ea0bf431a834c821329b47578a891c9200c4014838f148a04240668f2f14b21b140908a4e821339240188eaf021200a4083811314da2a4452c8a89148a021c1c78d9e90a3048405b88ac82132a1c0608a6d0646303c110827904de0d1c2d5859f0212191421dc25704aa05364238851058e218a084ce4900620304191827904de09f412b8255021204f405f806d108e214440187dd058e0534431843b10b93cbe03a812114b1303e06a80c114da088413c826f068e09ec53c8a87064607140db880c81ab07b472540c19506303c53680d501813abe02d8c0c9c93016c6a140c18182291252ec1d9152903061ca80c114ba048406d8fdb0e423abc38f4a5d9c9203047ee8a5d00ce035c0664e2f819a035c0338e2f0d6539260608a95038e076455bcdf114f1299e08f8fb294bb299c74c8a571be207740e38a5d01e6019a532c25704b640ea505c1df1be1030650580c100b6096412d8e2f00520082060c0c10e3e0e547c88fcd156d060e01381829423078c08c40c1941603040848a58941703041ca8a111416017c06680d71e5e1b747d940c1872a29940608a2f0d631ac438f8f90818309e413e80c1027a036409080c10fce1d1c08c4a6584f209f4060813d1f8e3ae409082550ffe1c3453c825f150d293e3718a1381b23eca06aca6d181e2a0c13d827904de09f472480d5214a291406d8a13038e3f740334a1381b637c453c802521051ac635f8cc1018503567248a8314da303c5098f3d141634e435a872101aa29947c88a3c81ab34e435a87210d723374076811f04ae096c06680d5023a07940948a4f0d623fbc76e4a0b8252282a79ecf3d1f8d3fbe309854f20053f1e13c826f04fa3d0613d90a49e7b03b47a040cd84f209f412b825b028a0332509cc0f14da392412b825b1426017c5fe841301ae035408f8f3d14163d0669c8f410d713cf613c827b04de09f479e90a49e831b8c7d94f3d872a34e43598f2f8d7e01d40148d42942709ec13c826f04fa284c7478a3c9def07846f84e8f9fba34e2725c25904aa12d40ce4e499bc22a0a6f8c1bf20f537a60ea8a869b6712e41b04d1d9f4e32963908d7901e23ad22a3c20f09f2151a3d4c0230f51303e09b8a82981b096412d8db2821304245fe45f782162ff22dcc5b90bed2ff62098fee969b00f402e8ef71e621cca574c007001a3b1a571c6dd02a92a8625183cb06bd06ce07b81b2953b18dc6224a719bb6111224dc49b099d2786323810b18891f662308ca28f77000403447ad91ae3cac67b8198870b0e147f4474783c63382389c4771e3509962078fc6846f1c543a18454846b206c13287d88417366c68e850a840f03f40d9c621085904de7a081b3153a06cc11a8e491e8204dc103820b06ee1c345fe909d1635082e10381b300623d0402e8d430e25)))) (q (q (ReplayFast.packedGroup 6 0x4f42cf85870b5e374410b813d0b3e16242c385ab03ba18fc1bd8a9f150e186c438413d951a207409e825b0182085c2a78257047a128c12a904e847b209450c901f047a402240ec21704ae05dc2f5c25b0a0a03042d7859f104e287209ec13d1535085e13c813d0bd609ec10b8d7a8bd72a0c09e85eb103a09ec13c821d06f620da40cc1ff106d17de0ff83a100ed17ae09e8a8d04b614142c742598e423c4a12acd0b146904f609e825504b204f440c885104b2206455785af04f604f475784d10b3e09bc552857f141617ac25c8a7f095217da428c85114162a0a428c0c10b5e167c413c4b9104917de2fb8888904b043c41345f7904a222c11e84df1025096609e854f147a09642fb88158a0a20522fbcce10bee214446584a300da035c5578a8d0182043c54883cf12b1232e724835d008e407a428c22103e517de2d7859f00da3d2408984b9104d096609e82558b3e16c41bd835b0f720f5209ed00b148a04f45468fc71196346a09ec581150615f42a78d9b027a06d47e38a9f14da0cac1198e290de904f680585810af215f46cd8a9504f609e4137825904fa09547008197214a09bc13c834d03ee09e4137827d153e29145368ad506562a442fb80bf027a214452c4e018af2167c2d78dd189723f226e1c4a31f91366e2cf85b106f60d6c22983d4903314142bd825b1549205612d8a8c9027206440a84d710251ee603687b91a3d209e2cf85b1104d215e0118e7c909f213c15d88568ea71d4c7624d05821a01b25dec883110a197c4434b95806a013a4f6c27f038927768438f6a84730c3411c834c93af2bf461d81cb182d1f265ca87c8925b16941ea42cd859a073457649258d36164a20fc30f061a020220ec41f0839208641583f7104124761c580208beb197c2fa491b8826103c04848179fde0b320ddc1bb102d1fe627c8522883b24b448e841d12491fde3d280208fe31fdc3fc865f0fe9137626e891a8847104c21f442187e21fc220fc423083e10844ee442393ae108c4f64adb81f230d24ffc0f916ed27f661a80ff01d62b4a48ccc4d08d23112471c30f0281205e0b8819889b7136c40b80fb1779205e26d881689c717642ed869c89bb238c26f891889b703e40718ada834b136c27189ff09ba27f20d0c1a503410c06181830099fb1d2c740876499df00c40254ae386c613041ee84d3215a26e24fdc1210eda2b8a335ccc10dba3d0a230c12908c21024335498d8a020e324c0c0250f6925460948e371f7a3d0a47ac02b1b36156c47a45bb8bd233a42dd851c8dff04a4735432d9ce21d9422683a683430684010430184460c0437f832c929f126401046078c0e19523e8c3dd08ca0ffa1d8c5790761080667782008e7f017466c429d9df210b20c2c4771cfe3a120bfc29d0fa100160c2800502fd00ee233840d024a0e5c80c8dd10e7e002401d45998b3233f24a6c49902e9252e4c682bb1351127e0ba85ad0b4e127c83744e79d4a092226ec4dd129d136e26d84e7129a135c4a844e789ca137c4fd44db89ce136c270894a8d630e5435849099d8e3a0a47bc37b198d0d26187834891eb3a0476d42db825a370a16cce011d690b5e7b288f685973ca478b42138426020a164c2c905860b6416b890885930b2447a82db13010b2616582c9120925f616c82cb12f90b366828c10857b0af416a82cd1301425601b83771b96013c6818fcf20d93e967d286c71c5541161bb803700a13ba677490948b730b1c2dc49ab839626aa7f1c0232089391e02f8fe28ebf402c3af40ad815a391a53ac0c114e92abe12d8aaea153181c1c650a78d821ad47104ec188e63b025c9c46f1725428e0ef8f3ca1371ad43908f1492af0e4438f89569c970e547254ebb88c63aea5d7cbaf026e2ce284aca011891420e1d583cb14e51c762b081b70e9612a438e902e81871c84061871e92b311bc4ac8f9d0e4141de2c2863320063842835c06d19c23f242e4837b009e01340c8816520720f5482dc5ad097141660f6851ea07707340c050398772145c1ae50378aba40d60ff8ce6a01b15c480650318b5a166c1ea4e6b874239aa807c1d320713fbe0e990369fbb178c4e54fc183a630da7ddc3dd0ace277a68acf3f1b320e662a884c109e60e642984a07802e013a4d9c319028d26be00c804e8e9b202c10b4661913619843a68a07135d1986332866d0cc226ca503c67f0cd2281a4d7c6650cbe26ba503c675140d1bce13e85b107c90cc613883310626345203bc6f300ed3d0e2338f429c6b03c471a4cbf825a372465f8e709e833aac07d900e8a830cec0b7449b8a8206bc24d4f3d9f960ddc01b8e7514ad3cbe07087a89d7740c41d34dd19bfe37447dd4e4b88c60e9c7408ce29c2318cc7084e2f841e36aa24bc35d06b6172424b84b89bd7000407880091a9137a602f838c85a707bc16940c38daa1afc0614dd389f60e326d7c0411bbe0d726cfc4f30aae35da6b6c8d30d412c460f786351bd52b560e98f610d761ae46858cdd1b5e0e0c6b64a579f9636dc7c949f98af20eda4dac3931d79241e0838f46893b06ac24e84d091ef0484738466b873e0f746e98764858b12d47e442bf858a0afc33588f5057a23da335c2cd0586241a053c0a70cd6269c33689f89357075461a466b8cd61a0c4da40a78cfe19f433289aa814b0294053807c902f2c440728ad4901b) (q (ReplayFast.packedGroup 6 0xeda4bec03706d90b5616a897c955f0e5c82145538046154a552ced119b52a7e2078fea83cf079c8514a9ba072338254ac0f11a912a362ad902e8aa7076c2a946d381b21b4a538c1c91b890c560968b9085270a4c134430d861a0c52536c30d042909061398cf28473090414c82390a9929a6079863894c317341354a5f8bba0a0c14385db1aa105f60618f4a801f003c0be4a45836a02d402546d79c121b5c6714a3f83a230e2482c2751a51240648189010ce2241250ec3c107a9277602f841319b11d5e20580e5172501d61cb802b025201d471887569367160c64248e584e6099c79048c98ade3102443c1af1a1a151243acc4d039e3102429c037036213422fbc55703a617dc0ff800119c9205e21e8dce84830a641208d3484570c7c2a7822b04511f961e883c91f2639523e2c1c100a626bc14a81968117017c019808a8f130ddc2684753a06236da2e1c51b0b85063e0c78f2482c7058c3c446bd853208ec1a3467585220ba41a346398d7a019a01cc039010517f62398471180d06be2a281af0a9117a625a851e8b97127401045bf859a205c57f4475858e2392166c8170599111e14281c4870311d43a98dbe81d7102c07581d71a8a10a2198c4f91d9e361c39f4319936605b2180c1eb18c90ace4f889f30cea26920a7c4850b9503862df8f50819b03340708a1d1749051e2f187d1012628aa066c0ed01c22e44066814f1b96035c07c802313ba088412a8a6d028e0acc09b8ba1067a18e46928169086e17a408f83010bc62f5c5a186c717910c0643a80930fc9053e07c80e11742051c07c80e101da2e444ee80cd01ae088412a802314da0acc0a78137067a0c042ed8a69147e11ec40684371f26392c5304301819a03b40708b910442095418081370ece0ddc59a8e4b17450c0607c80e117420e4407680e11722287406680d701f22774110825514da008c0a382b306020ccc0a7831917ae11ec2f187b510de071c024833104850c6618c80650d6a1c842b283ab08f62eb2180c333037e077418043198666071c0ec8b97037e0c068248243041a162a159c2210cba12148508637068a18bc312816d18922ebc159811f07020c6418e84e708c6234c2a7888310ba20e4429888720ae17942fe8300870308845d78a5f0ece0ddc3638bba828f035c07c80e101da2e444ee80cd044209545228381090a05b422390a1026e0f4c0a3831d1ad90e0606b80f901c203b45c889dd019a29b409b83811686392c5e4803705ee372c5438f931f9602ec53883d3212a232425c438181f203840768b9113ba03341108255148a008c1c087c4948b088419e833314be2ebc3b3837714890e0606b80f901c203b45c880cd004611ec546856f07012a363b081c7200a2e823e2c7c5112d29e644288830cea21723e2c47b0f8a15bc1d787210d6a01940e3895b174129b6536863b1ff60cf40f28a1105fe256c2c283171a2e225c5ec90b914f1225e2f1889b112e198c4304a799b5a2f22536c221175e36b4522ce4b17750dfe7588e20819b291406689dd143a03b40708b91004603e406b8a6d090a0dfc53c80e100462a3403286b50e423b32546c1d3175129e653c8bc486ff2a1c2218637189215b40e9837f1e1d2a1e7c983d107a63f2c01b83770712104451a8c0d1cea16ca53fc53b0d4129b62c98a5914da29e61c88a5c94db2f5c2b98d9294bb15b40e98e7a94b333a47cf8360819b038407c8ba101ae03840768b91143a27740118a4514b2071c0664a598c7629647f690810a4a384427c859094b3033425a81cb172d29160708b9e937b0f744de4a1d81f6291450e49b99e5626e2522c0ed01c2348c5c84a418bc61f4251ecd871ccd28d62ef85dd06d509961328fec9457178c2328402943b03845d34a19839639ea508c57b1d39282e6c38d5a93bb038407d8ba692b309d41388144919718ec4ee488b87061422438c4090c32389a187c30f028914b6279852c8eb3074c66687510eb21afc6bf8cd300023c3a428c45d1e351b1e73886c71f1118fe0e98bed0c7e072c25a8bda8c7f073c0e581c70c7e2fac4288d3d17d121461628bda8c7f29b45ed8be514de18fa265c80b0281010602084cb06dd20de53983a486ff1aec35a8d0b0e420ea41bf8bc71f95209e2e283bf07a920961c783dd08c6115a40eceef017d205607c87a88e4b10e421a843d1ac918fe30584fb2101186e27c857b1fed17ae6708a1100d9082e2798551041517061e98f9a8b3f3f2424a8a568a5b154465e4311862236020d0c1a100a114a62e08df8852f170414b8268816702cc771428f877a0a3a1dbce25096a182c27d843d1f4109ee6708fb500d9095e1ee838306fe118c12b874308aa14ac2968edf1d020d9212bc3dd06fe1c54392852884ab2a0c10bc255151a04dc10b4255827a3e1210bc257042d08f62b2886c842f085c11e8a2b06f6085c11e8a2b027a0ed211ec59f0b622a346f0870d00da08f412a843907a9095609e83b6847b16bc2cf8db2842f17ac3868a1c827b04f40e38255042e290411e4255842e2a0c11e813d03a62a5211ec27b04f209bc13e823d2149085e11e8a1d027a085c2c38a5d027a071c55b423d9ad604f210bc815027a35ac10b8a79027a2abc0ec8a1c842f04f40e38df0827b085c09b82170b5e167c09e8587047a37c46e8423d827a085c2c38a95042e) (ReplayFast.packedGroup 6 0x1afc83f849a973b1884204845d1e6e3b725cbca93172e39d40f48a93172e2d946d48d5d173a42e463c4b9d99c2071c0f4806d020e0d8c080849b173a2e5c7374b9d972e305a3b7c76f1e292e5e1c7836303d2040424d8b35994a3a12426c4a908ee3e243908565039a03c442641ab83561e22549c3630dfa00ac55b484d879e3e7237ec10103d3213404a81e9172e1bf45498b9d026e2cd25cec5051c4a2cda426c70d10992e5e015809506c6043c55bcfa509352a4e42681e91bc22ea2426c6fd03d22e7a382c5e3109907a67d8836303d2126a37ec095172e3d7437e8ba1012a07a4382838f0ada0ea41b1849b0dfa2e5c7ae87271a7e35a40fd8a931af62ada5cbc0951c4e1c161b181e9093602543828f5d00de31242b98a908e0b1bf41b181e9093602542b98705173a06dc6b787271a7e3d346248b93822601b2382c1e906c615cc24d809505a62a4c55b803100da035c235870517412ade5488b3895270d8c0f4849b00563a92548c47d1ba11dbe63e90268e0b15cc78a87270e5234fc3728df1172d1bf60f48363093617ae23585eb1cc907a60878095801e2e9c1b18095093607a47d78f888b7316e437e876e83d302540078eb518c102560f48ce1001e02540ef8c3a812b003c04a8c1683d3003c5d3800f00da035c04381e90e0a18c65498a9116ca384c85c8c62812b003c5d3815500da043406b800f010e18c404a813716ca060e0438704812b009c67081c7071e30d412f8fcd09521c8438f86c90dce1c3c04d809503060fbc66a463182ee07a60aa850504423aea0aac00f02aa07a22f5c6311e2907a66b18c1682ab003c5d3800f02aa37846304155801e30ec043800f19c2071c036810d01ae311c12f81b71a8a1c842318f14801f003c2f58155001e338475b81c71d7a2ea43868b971b362e820aacde1001f05540078f111d7a07a455b806c83d307a476687210bda35e42b9806d01ae2ea45d08d7707062e4a788c06f001f003c0aacebd173d003e0078ebd172e3b341b18ebb093611dc0788ef90ae62ea459a81cd02a93be60158fa49dc711dc24d400f9d7a2e5c76687210dce1b240db800f1d6a20445d0400f804e03f40e4825f001e3b460e4825f1b693af61c78cb399663af2763ccb307513aee6828faa9d6b3f0c7d6470580561c12758c38f1d753a96715846b0d7e1c7c78a4e6f8ae606dc7528e6f188d355e6ab8f4c9d4b34fc3938ecc9d0711dc2b28e669d0315942b98c769cff01b467080d7038e055237cc6f91f4d353e3108d4f1aed355e6ab8d6e82ab1ca437287271a7e055273ec47d204d39d609b8b649ccf222c4b081b29ac701bc630488b8c42222c6b14e49943e282a718c4f91bcd38a623e82ca9c4f1414110827a9c4b04dc13d4e098d9242c2700c5611ba30c8c6e883ae864f36146208327186906b613981ac8d7b107c35e4da9826e01b48098ce0948b188423b8f4b0e4235e42f68da882ab00c46bd8d5f03f6047c1168a4502a910b639087291af21b24372842d00060b440ac4df98e521b947d94df186463d3452281588a1f18841ad835d0796128c28781b29bb3041c0364d638c42358a6e8c7290dca40426e4c25f079e02dc0014d85864636120d1c031034635ea16ec1c904be187416e4db3872a39e224dc49b17cd06660df819884970774125419983c2182c25a83d109f6148c31481988937126c09b8db29b8b118c3da46f18c02106224dc49b17c615cc6e24205865e1bc41024dc58c7e215a605c45d1815126e24d8ade9b7f07c428f49739e4a25ca65dc565197536e6254820a8937126c5f38db39c962d126d7c0870e0b1c146f94d9b8c4235aa6c4c1fb0a9e3a7a6b5c5651f1212a48164d49a0620d82659c721123b35e43ab449b826e352424d8ce101821e0c13d806d1cb639b46af805b14de1c941b0818b1b8e050224dcd5f023e01b424d8fc3020e2e445f38be317d62fb41c7856d1b9218c47ab449b9a9200c46bd8d5f19c201b402d8fad1aba032c06381f3071a2474659849b0a72062c02583611ece0692354c4a9036e1aa23c1ce5b1cda00c46af807f00de050413a80a50f0535766af873f019601b26a8c4a901d535265f390b917dd351636486e71b6934d66cb805d06ba0d6c2578a0a9a531cd436580029a4b07640eb8ae09a3717748324cf389f215ec7034a119bb2284402e820f0a8e1cfc3008d0d1cba0a14139827f082a00e2672c0ff1b11271e310850d1ab23c8a354c511000a0b4411942539af2271a0ccc199033e05cc2e685b284a3094412986a88527173414941a7834e34324cfcdb906b9266e2e48d5c9333424c7968fc90db23f3c681904481d71884075437d9e360df4761409d88b6322a04cc99f13360fc44cc4003813a000c04c41ab835606c401046579b0242a432b44eb895213ac7c44a7f80460334034475d86a210243ae4039828200e23a9cfc90ea61b62201ca7f0d4d06d61c781b51dbe0f74231871f0e461c3c38d8dff06ca00a426f804b016a100a66dca21190b15943638cfd1dca02846424cbd83f63b92100c30704010dae1ba836d1b5e0daa642c3051ee12f6e1a086a6889309d42244bd7820e3c424f6c2990d7a06444f64bc984ee37725e3c27705060d1a5d7cc69098231d234fc5d90bb61a7a56acc3903fe2d8a55bcf490231053e088814e876f07947b740d581aa))) (q (ReplayFast.packedGroup 6 0x10241ee82571c963ac4412836508aa28cc51b8b0d1596001c017802d023e12fc1848573036e1be474582318bf208c427b87770d560ca432641b99c9606e2102c6331c621214102424d805640ca102c4b109560d5c78541b9800a0d4402a800f071e0d8c0dc854f0ab615cc2b78b0915822c3462084f91c621cfc443840712be192423184550eea42420dcc055001e0d8c102849b08fa0ebc38f86fb0372017412684f9071a0c0c5848413155e2b4a181c1b706c6126c12684f900ba003c02a847d075e1c7c37d838d080e1c3c3938d3f071e0e8c1ee8aaf04660d9422a811f09761924040854503f615dc1168231091e275c6c2904715a1093602a800f06e62c02102c205037213e402e8d61023e0e34203823388c620943ba83ae840b015400783a306c6118c1ee90b9165221dc5988591040329646c941b980aa215a044c55b0ae62c32002c33f00aa003c2b28f8909521c9c38f86ad0e1e06e4002822106860e6a002cf890e4e1ab42b284a90372022438f870f00aa003c100820519fa0da42eb84c519b63e2438f870f06d212fc2b28cfd07b6175c0158e9f0d8e0c1439386ad095206e469f87210dce17b41c781b7039a21341c086a909de35ac11980050bc21854197824d0d5d08167c487270d5a159425481b901120154007820115ea15942548f890e4217b43938d3f0dce0e3c0db81cd109a0e0435484eb045a08cc26283030409080602a800f0e3a28845118200811301540078089077604dc7258ac8879b23d456443bb868615942548f890e4e1ab40dc871f0e1e088402a800f07370d4467e83690bae131450d8c8486a301540078cd4837306e42f284ee86873e2438f870f0e4e1d142b2838f098213cc7498e0f0a5e1144574408980aa003c0448af4840315942548f890e3e1c3c39386ad0e8a0e3c2608f3f09e63a4c54683990a5e00bc01681b904010226044833f80aa003c57f4089836e15cc7c484a9039a35ac27587210e4e175425f85ed0dce34fc35686a90a160014277838309ea09342db85e30c460f6c1e6808907750cb62b78d9280ab392c02a4065871e1b043888721065901560328055194907a60e7863880cb392c03241b58aca39e2032c065036a01546088ecd0e3e1bec0f4828d8e7e101c7588fa3104907a602a8b52836b015485c8c1a80cb0154608805502aa306202acd3d00aa01947258e7480cb01541c78a191875015602a802507460d8c03281b509f215ec72581e909362e8423e81c71b3614542b785e30b76123c4f841e9836a13e42bd8ff7004a299c0e381d5015e2d7a0dac363036a07a2136c63b0b0a0cfc1db88cb0d3e13ea0dace4b0369094631984852006138c27e8520836b09b42b7855b004a299c0e381d504a206d4088907684db0e3c012874b1cf61c840ea86b500c6035c72581c720ee1d2c39386ad036a178c0bd84c104a218ec19e839b200a345c44b4251826e2de20dac13721722e3a032c055071e2864012836300ca06d424d82510ade310428a81c7174109461c78a1906c6126c3c084f914a2096c01283a30e9639ec39081c703aa1ad428a8c3500c6123c31d9081208e035c06d8a9f096212ac52d8a3c836b294412d838f143206d42a7856f188218cc7188485096212ac2718d87087e091e1e88e5d0c9e1a7435183430bdd06d61c78a19004a1d2c73d8727038e07543568c3509f2420425185151882178c0da84ee80cb01541c78a1900ca156c61f416986c6118c1ee887680cb294412d838f143200941d183630e9639ec39081c703aa1ad461a806301ae05a42c88065040703b424d41699ed62a1446540659c4e033202aca5118c239441b180550a9e15bc0b48d7700562adc528825b004a003c03281c703aa3124088833d1fca091c0de820d152e2c0c66190a080cb0e3c03287b50d661afc3878e71089a1d920b4c55b14a204dc050ce4b17190156728838f14320094528805506a20d8c3a58e7b0e421c7c0e381d50d6a1afc3878c4900c6035c3b585271aee00ac7728cfd1ce20da412881fb060a175c08f80a1098a080c377826d02d2090e69c849a82d30cf4123824302d215fc46d804910de0a3442c4d7794a235da3b5c74b14a21c7c387876b026e42e45c64e51871e28645288c3c9b37071c0ea8d9a9c4f12148234df181ea06126e8c5771dfd366e27c85151fee31326bbc13716cd28660128573143135a613284449ac712244404cd5826e2afa652c13716a531f6209814e982f03346954ba99a7a31e25d3cead1e252a1654284fa97430e3c8424b979f1a219a11ac25f046921de242863310ee3e341f1840f087d2bb61ee887a84af095c1c7846f074e1c7c1a88e511d612a4e0118a5c94cf0e3c6e24857801e2afa0f4cef3093505562b681d310ad0256576800f801e396c0f4400f972e01bc04a800f18c102565cb870d001e30ec04a8b97120e2a4c1b181551f121c9c69f800f0a0a3a0424d8b65188e35a437ec1fb1af505560808094801f2e5c38683630dfa05541c7849b08ee0e9c39486e5172e003c5d0806f120e31240788477174e299c6af4ba7a04e2dca5d0c38f08ee0e9c38f86bf20fd055608081548dfb2e5c3868363172e1bf47c487211af2126c2f68e83001e241c61a8ba11f120d8c37e849b0aca11dc73f83630dfa126c7c487211af217b4741890716bd2e861b18f890e3e) (q (ReplayFast.packedGroup 6 0x18c02a8007001e096c016802f037e0d8c032849b01f20334624805f082641246408d4c80cb001c076802e80c700bc12d800f005a001c03180fb1955018e1b1800704b6003c016802f01da126c02a8c87037e35340fd81dd1fca153c3a5871f0d7e33240b4402f801e096c0168137000e2d9c01180630d6a0192016c137000e01541b18dd7005a00bc0cc8a53013e080a017c02d00aa06fc71d860b0b9a078425a8bff037637ec003836301da0f5424d85a51c06012c6618da5019900b602a81e1037e0d8c00381510936380c0168fe4801f392c12d800f005e31ec5b9836300aa096c5548e1302a2126a017c25b001e001c1b1802f01da033424d8eb316cd05a612d80ed01f6126c5c48ab91c2500be0178006801f392c007402f8ae63bf2007c0550c1612d4003800f03d2090c0b48adb071e0154003800f096a182c0f48243005e008c2b98e7a82d30d8c1c78055000e003c25a860b03d2090c76a849b04a605a44648efc84a700bc12942438466365c25a81eb060206ec19f8a5283d30f2c0038055071e13e4194837303d2310461a847b102907a600385730e961c8c38d81e901f2290462641e98ae6001c1c781e9000e31342b78efc801f001c0078ba900aa182c1e584b5000e0e3c1b18243186a0e0424d81b916e20c1c07f846f0c260a721c0cc3508fa03cc3d4424389f20154003836303d617a42a7874b0e421ad412181b91a7a2dc2007c007071e0d8c0078381005e0e6c24d82531ffa3acc5c580ff16f10e6e12980f501e632221c0c00f00aa12d400381eb03760cfc69e8b8a867f00c43a68cea82a33bcc003402d8a9e3bf2007c055000e0e3c1b18151001e06e401680071a7a27fa016c055096a05441c78007060e184c27c860b079600b42f481c704a715cc31c402d800e0e3c2a785770e9618e4390802d04a621d2183c4f9000e0e3c28e85230a9e071c73c41b99c2616840dc400f89f2182c1e584b509360c1c535833f0c2637c45bb8573001d0c1e27c860b096a1cfc1df8306867f1474291854f038e18e2183c0ed07aa13b42e281c70a3a153c31c415180aa378c27c81eb096a37443058f9f09da0f541df83bd060e01240a8432f891234ec146415182a23362183c1eb0f1e007466c41b99c261cfc2d280b99d661062047c3d5077e1cfa044c0f90c7100be0e78c4a805b073c623400f839e29a2003ce4b001e023c0dc8acb01123e64391871b0e3e1c3c39386ad0e8a1c84003847d09e615545048a0d071e13041cc8e931c1e14bc183800b005e00b457483db0bf60cbc25184a5094e0d8418180b8865f13a42498302837302240dc8f990e4e1d1437e83988373023c0dc4089867e01546cb808f000e0524060800f0112283c5658ac9096a08cc1808ac3065e0664560432f88fa3802044c137011e003c044832f000e11ac1d78f3b0e3d0cbe19f80551b2e023c00381490182003c51c8b2d161a12d4119830115222c4a047c0071df2003c55f8137001e2afc0078af50702003c197808f00ba003c3a587290dca0e9c3a4874b0e4217b419f80551b2e001c00783bb08260e6a1ddc14901820e3427884ff0a16128c7248360874f0e040038e7d1891023e0078007011e0e6e2f58ad0811f003c02a833f000e05240608a1f00ba104c1c6810b1b2e1dec04787e5019d0e0672580551bae003c003833f070215cc560873f1f62104c5694381801e001c19f838f07521c8436a83811cca2b421c0c4130e7e2afa1b9c1eb21010d467c6860a868718ec0f584b50a450cfe0078afd000e0e3c59a432f8aca15cc58543298aee38c2184cd9706c2408c74442058aee0812003ce4b000d0c165128e131581001e007805506c6126c0038abf201605e212bc45d20c505e655f8a1f1c25001e0078b01000e0d8c24d8179026e0d0c00783cc82f305e40078e9300562afa0bcc3a300ba163c1b1803102f240f426684d30b9602042d6828514f508ce1e8860a800f001c0dc409f80aa078470181bf1fca35342a78cbc800f001c1b18055013e07843d681bf096a38ec68b84c110262224272888e813f027c0078797157d027e00788f51581001e00383630936015400783a3026e00c412b80891bee027c26081690b222cc42f88d92813f126c1d1888d0b221214231887e800f003c09b8089000e0dcc5944007801e04dc04483a308ba001c2c88d62800f3e9c391871b0e3e1bec387840908ba0154007813701120e3c32e8305098213145198eb107ba08cc003845506121be42fc860b0c9a0f2c3bc83ff013e1002182c38f213d095e0188df71e561eb42668cf711ae07ac75042318c6612141a286a30ca208143b3409587860f8a02ac00500aa02520dcc00f160100161c78005037211bc1d3871f0462095c27c857b1c0e0d44118425783720e3c23783a70e3e1c3c12b8f3f001e015458040b98e5e0f2c35580b908090c0e2f285e1199d095e118813703720154007825715950a3602488db0fc2220a118ce4b060606e41c7846f074e1c7c37d800500aa003c118828d158108c600281b70ae6149c0dc838f08de0e9c391871b0e3e1bec38787270d5a34fc2828055001e0a345048a0d08120f74758823306ca1154003802f005a12ec25f864906121be411881fb0a9615dc56685e309de25843e8430383720e3c23783a70e3e1bec38787271a7e00142828055001e) (ReplayFast.packedGroup 6 0x181400b801f1b1e1284264828a84ff15ec1ab8e5d0ece09fc10686531a1a152a1d3c02506c212c42558d870f6a116421f851b10410e6e0ea8c42864b15ec27c8ff7062a28a45788b0f0462097c52c832516390e661bb80371f263f2c1b684b11cc10e0622e840914e63b721b9cfcb1f260ddc01b836d095628d41a7899a86cf072c61b436586ee372c6d1804119a10d0e01783431b5a313a1a1c02f1b5a31440178dad1a7a2be219ac031101609d405281c51b190cc61068651066a139a122c40901fa20da0b4c07f1d52017475980311ac2402c09a81690222246c0108175129a168c1b08245198617042a042dd89f201741c68eb30062358409a8169123600844a683610866043c16e43258ade178c4c8431b9b42316218ac26b0b9a12c41b04307804e097c538897501350b760f88522841f180438540a188261cfa01cc0fd064a187437b870305b900be0508de10142375c05084f90af600e47fb802e807300bc4ee802f0142088412a8363041e15ec39f84f9007214742198360841f001c5b1800715f6001c803820e854f0b3c56340a1814200ba0f4c67d122502e61f488fa814307a405c800701422d8c129c10f0f0508be3718f4283d302e40f4822f04a6001c1678ae4845f001c0808afa83d305440f442118696200a0f4c0071749060609483148173001c1b1802f017207a40c0822f0826041470882a707ba0842153c60b079600ac0038dff0e2a1cac5208c5e845f07a4003822f16c5084630584b51f1a0ca47cf821110f908be0c0808f005e001c27c822f039e0d0c622422f800e083e70f8ba4830307a405c808f005e001c1b1820f16b20f740c08413020a04bc70883e90422296443e4181800e06dc0e58025072e2cf48308087081a01a435d86b30d6e34fc3768cc10e1e1b2c6ce836706ca3b446da82a70016311412e8181022218ec17c84d51c09083e017808f0172083c20981051c22001c1268ce30e2a1c3c3958307188a317c7ec822f07961f42107c007011e093410743078d660b660118f4e82a300ac0a8420fa0a21acc53f41e9817200bc00383630e7e3584207813507ce083c80581e91c262ad42ec83dd0bc621f2107c02f01721cfc6b0813500fe3aa4018805d2016246c0108175129a168c1b08d3119861c942e08684817300bc05c800706c613e430584b51f1a0ca41b98f9f091e032c1a5886110b60fc442e40b9800e2fa4107800705b202e45ac42d9841e023c0038b630056429c715422f800e178c62f42118bc62e1a107c02f0e7e1044209840f00ba001c1b183e3041e29dc53a83dd1cba0d8419487250b82301c23280cd123d083e017873f0826001c1ee84670e822e920f4c3290aee12b425983308127024c49141579aba3ad440881e882a31b0c6f9402f805e055a05cc2cf17c100be05c802f02a2023c7558cf30d6505460a880071bc22bea0d1c2d919c5054605c808f800e30e201cc57b041e39cc27c8ecf0e7e151c0aa8063034e34346c0828504e638bc01c402f805e001c09b8b62805f023c05c800716de1cfc2038505005e018427c83631d92117c6208577042205446df408f81720954282802f09f2001c1b181a30af60edc0f28e9d011e2e1c30980fb1d561ae466e86f6834702e40038b6f0e7e101c282802f09f20d8c764845f188215dc31a82110a3902e60038c59045e02e40d18253800e04041678be8845f3d0405041a3800e32fc5d24157800e316205cc00716c60d8c0038505005e068c0a8824d0e7e0174030822109f208441b0851f0a3a0efc0f886350c0202e462c803117d2055c62f4211a01600c439f805d095608bc552821082af11cc2b8815682a313e40a8873e845f13e439f900b1d9e221c3048e5f0831055e07a8f610d761ae469f86e3065608bc380815683471414017800703463d045c241a383461414017800718b215dc2a78253006230cc7218ce6853b03d4760425389f201741c6840708e23b220d1c505005e068c2bb813d044213e4003805d071a182c7cf840703721244129829d1802328c195847f0bc625c44d381eb06950a762fe8f8f0c15094e30583cb0c7e317c62c84791d8509360e58c1484870a141398035012206a2108c3c70041080e0078dcf0c1500be0178b67005e23dc0d1c00716c5055602f8e5f071900be09b802f02aa2bfc670837b1f92068c0c88c9a82ab001c62d40cb988a0c9c8158bf480ab066c24e81a4805f0d8c0aa873f00aa01bc065857909f207bc66b8063005d01560038fc300aa07a6065873e80ab07b402a40cb80ba00c46bd8d5f00da08440658119026a05a624f8021078e02420aac1610141054625a860b104e1472057c4ed04d6206a050c00715f5027e0e48c14811f151c05785dd1421018e13f8d0d0635015602a8ce11641015630584f909da023a017c57919ae13e44438e171d39003e27c81eb0bd1001e7258007005e01540078f890e421ad43b9813720b9015602a802f037e0d8c0ee80630056054424d8fe51b1201960df8d4c80c701540178063001e001c7c487270e8a077409b81bf06c603b424d8fe51a9a07ec1cc8b6901f6033429c8e4716c900be007802f0aca0932017c02f000e018c1b180ed093603347598b5c80c7003c03186b50e423e22031ce41000d00be0078155000d003e85c800e805b03fc61a400f801e04dc12d802d0142))))) (q (q (q (ReplayFast.packedGroup 6 0x378c25a860b1bae141401783ff0876061c0f48f7d001e18ec21e84370f9a05ac0cf851900a905ae1a58299009205aa007c02f07fe005c6eb860b03d2141421d8187001e14642448d3b1f1a09041cf8822848314646f184b505d60a340cf400f9bae080c00785a70bfe09042688418841f14640cf82eb041d07a6282802f07fe10ec0c381e905420b5400b84f90c160cbc3148433086e315c21085db061214ec3db838c865f005c0f483ff1bc6182c7c6832e83d30b54282802f07fe10ec0c3801709f207a428c819f0f1e127422886290c762f241844451805e0ffc00b85050876061c0f485190f1e007430582d5033e171c27c83d506770efc1c641e985aa141401783ff0876061c00b84f9001e315c82c860b1f3e1714228843d086e07a402a8ddd04e23a6c161891901f20cea228c641091234ec2ff82c28877096c55543cd89362fe219acef10b9e0c468208e4e830f061c16a83cc861b33ec0a64187802e01bc186407d806201f4405805d04ea0a240528dc7030e3632186c01708a20c4419a83ff005e315c22a860b096a296423284f9005e0ffc00b81eb0a3a0c34693842f188610ec3f8877f0a6d115618884f9002e12d428e860b07a6296444b85db0a76408c3c28a0a887703e457c430d8f160c345de4311802e01bc188401f98d22db400f8bf28623005c22881eb05aa0cd41ff802f09f2182c28e8f9f091234ec188843b177a0c3453c402d960a00b4635445185aa1fe2072c0cd162e039456b410998d22c140848c6a873f310c1cf8c36883329b42a5439f839e2be2188cb1d10ea0c4219dc46916290c466488c97163a313405780ff072218e2186c3110a6d0b763e087cb07f61e7a0d7c30d035d0b6e1cf82da854b0b74234841884c306048458b4a808300dc1e18041198601420e0c1c104c20cec05e82a4880327c420089f2887719cc3ca42dd85ba1f6460344219aea41c4406868111311066236845f180107a620c81e912621a0448841e98d0607a220cc92b125219fc486441793ea27cc33189a4831300dc1e1805106da0624059901a881b118c62242bf857e3112160c85f10aa0b0444944018cbe27d214ac1c1052a012a1a1c343080219fc3368898880322443348894841f1464107819e87ff379400b43f588922d1a1e6c4f91dad0eee1e2802085670acc1dd89f70cfe26a21ddc6790cee19c44d34349844a1fa20b5c16b069205ba109c14d077504ee09d82128787177c7fc43bb989a41c444d43a7917625dc1fa896c87031e343c884e10f250d9e1b3894b132d0d9e1b382d1058e264a1b3c97f0582260a1a1c85f10c2199443241af835e08542a4414d829a213c16082d110890b5625a8016819f105c06742c9859223cc23a88e68587029c50189f10cd2269215ec2bd0e120b544c282c313290af618f82bd0e110cd66eb801685bb11ac6054291852209c41858d0905fd0a4617e82fb0522342213fc3cf0701099630782b084af178c6204205838e10ec13241698046305a0abc031026e01fc19a81688143072c6d04017802e1d7c0178c4f002e1d7c0178c13002e04dc050825302ad05a6265807c814302843af8016814300bc00b80a102d2126c1028025026e0e4423583730f6908167d88ad682d3005c03f813700ba13e41c6816905b9028613f801709f2081401783430ae602846078e2081430d0c0db85730142141412d813700ba13e45148b17071a055476e836106e61c8439383cb1af234fc12b900d0c263b6458e4343814204dc6358b05072211dc1b3898084ff005c75984f90936081602f80371a860e347e58377146a397a0bec0b70801005e6d6801681bb03bc7a1401f872a31ac0be8bb0802f00bc627802f182600bc5b0801704fe007c06e8205005e3f0c1a14205893600bc7d88bb081bb005c00f827f005e304c0178bd709360dcc06e8b6d158a11f4102437386ce2be206ecbd7005e03741a1c39514322be206ec395093600bc23e80dd208e123c58889811609037623e834318d61c8435a8f6117ae2c1200fc02f189e00bc6098017093609fc0178373005e09fc00f8017093611f406e8573036e3c543938d3f1e9a310a06ecc3501ba2ec21cdcc6b0d622ec2194cc131886072461b401f805e304c00f801706510dce5b68b750ae606dc6ab4329862a396c24d846b09160ca21a1cfb71e2a31aa194c02f1eaa310a00fc017093609fc017801f1afa3b5206ec0dd0eda255a13fc27f002e00bc627861b1bc200bc24d8329065b3d0462843299a3a2c5a192cc1307362be213fc017005e313c6f08d7d093609fc07680ef161d09fe57c84630f51005e00b810f04fe3abc1b9427f805e313c01780171afa04040878c5119662e8a102d09b1c4102be2b988c8802f36b41a1802f002e313c57c80af14fa2a8c5268025039615cc82b40af95f2141412d80af182635f413f802506ce081213fca191881091e0118231839e415a102c56f1cf502be1948577040a121431984b1048e0d6a00fcb0515e213e458781c904be07c40574017868600bc27c857b042e3fdc18a801718462ab4622823104be324452c8704802f0c942bd84f91fee35f400b8a7d004a0e6c6e240178af608c452c8017065a30aa00bc57b0462296427c8ff7004a0e6c1d383d307a23e3413f851d0c5210cc40b84370f6a16cc00b80cd08421fd200bc12f1fa6) (q (ReplayFast.packedGroup 6 0x2f02075cc45094633fc0c784c907ba322c04e80eb1781063e62289e90c4230b40db825f1292063c4c440bb9f1a0f8c024c04306c10066130801904ca0a8402480bb06c20b740e883dd19222c5424281d312de0fc41f989771ece22ea0e8c9e312da141c0e981d113d22a7459242dd84c2099405d836519222aac55682dc86cb09941508aec85bb05cc0fb40bb84ca0a8405d42c19e3e3392024c357009202ec16081c703a6074483d8b25145a05cc62242c186ae12dc25784a315da32445558b15155a12146c38e91087e184c8108a7e817702ec25688288177071c576805580aa2c52024c0491a0206441d381d301762c52150cf8d07d200cc1b083e30b3a0fa413a85ef215a3e3416e8f8d07ae12b424484a6853b25540c884ad0f65099600c84a504ca0a84160829c863b121431b8bda858301241608cf515da308c25488dc858312940fa896911760fbc4b642a19f1a0d82132c01900860f8c13280490541099602183e304ca0a86252829d83ea24fc4b681b7099109962528d01096502ee1ee88d513ce0fec4e940438b3a416a00cc35d04c2010c14e8019096e234c0d38942803312dc25780510582006405d89430bb2345c67485ef032e09bc18e82a104c90c766c3814f03ed0a860e3831a853b0d740c880bb04ca074c4b342659cb22c5205dcf8d06b5010e1ae899f0b36125402180bb11a6250a05dc043053a267c2d683e3092a128c13084bb00a2250c132802919d20c7424280ba853b2bcc0db8944817712940118f0f0d761acc68586bf0a2237cc3098fdf15da2f02021c99f0932129414e849704c20d9415080bb0086246c1c64365933e0c76818835a85433a9c4cf85ad07c61294259413382660aac15042c190a6341c028429d83ea1eca130c567053a0984153cf931f9633846d182a72129099626589ba82c7107c0b14261853a09847c6806d19c20d9443d843d0872044c72d8881188a11342258807112a19ec18e82650cea0b02130c05b06c201b46708873038e0d9472d8113188a098442f8323079a0f74244887a84c3083c22488e312a6201c025803104c10d96245836511010a76249829c86cb119c22d8c00854f06441b2429d853a0a9c7c6839715ca2c542b383dd016e26ec46a83571ece01244f189e709ca25221cbc5671f1a074c1e58aed079a119c3b9802301da02dc35986b70d72330436586e31cca025c7a190271782021408f89e0854f0e5c2b384b915ca0a9c58a44b983a60d843c88873091221ec1f783ed0fc63dd4448448987c616742d684c509710e5e14e848915ca402c02e836108ce2c541ee83970ace28b405b86db15b221ec85683e31caa1f3c467859d0b5a033c25c810b0e92131226cce951c3912262b3829d189e074c018805d06c20f742448d97094e21ec262d0ad07d209d405985ef031625dc1fd88ba894f25a44e9818b0e6512260118f0f0d661c3c6ff800b0912305214ec4a709163e34262845b053a3eec58a429d9f1a131422d83cb0916074c2b389df053a0f741e644c58ace1312253c48b094e116c2b383cf13b1129e2458c010ace129c23380b7215a23620d3cd0d034e2e5215fc2f5057d135621c806c884b102422d862108490a76204829c89a3256469944cb87ba2dea264c3dd1845131624584a6897700c402644b383ea0e9a256c1d315f5129e6008c8b08ce42ba149c72d05260142252c1cd03a62bca250ca011cf1127e01b8d03078a12764aa904488eb0ddc23a4493806e0ddc782448983a606dc3744479869e07a223ac56d10d911b623189c288d3122c231888088bf155c27981ff07421d642fb84d90a61066e10c89788137026c368842a82e718dc6cb8341029e3bac2428411081e361c3538da702e6345c67a819a88b3357c6708e6d1cb601f40a044558c8a33e46ca445180b6338430085c319f20d821c0c64b08ca0e02219cf0d1fe510867e590951f25106658d8a1918510ffe32e89f307020ffc32f879913e1105e258851c870319744fa90251a320e021ffc65d082e0e0630182b2867f19742348d62865f181c32a860907190bae32e8d6285ab003c62e42cd843220fa161c101173d029e05382c3059a1a043378a04859b0b0c05389b10cce26b2129c0af04a50a8608180d0845726744e58669139908a60478c36844b001c6214017845208941158016844b217c112883e851b13044bd426590aa224c163884a84a715642b88c74848323340108d0f0c2108ee1328de919f508e6449885f05a2212a113c137067d085677b81988407080c712420f847627b2101cde104a507a62ef899a82cb059436c41b9a016384a0d2c38f1af900160bb80048343149c571419f8a0a0b320cec05d0e49061e01a81a082d7167c7964165821e41aa017c287005d01566d08c8a808f0594029402f8506085468d4017844e20d2007c0170a0a00bc1ff843b030e003c2bb82d500aa05ac27c862d0c66182c6f185e9008e0e0450e8cb082d70154282802f07fe10ec0c3800f0c5a234202ac16b002e003c2bb82d50a0a00bc1ff843b030e18d4319860b1bc6069402a90311bba09cc3c4416b85aa141401783ff0876061c00786350aee005c27c86870a8a1274294819a801f005c03781e90a0a00bc1ff843b030e005c27c860b096a003c02e873f0c0210cc1018dcf041e1464175819d0372127411c400f802e) (ReplayFast.packedGroup 6 0x1cc11880e3087e03ae00380eb00da040467080d709ee13d463f8ec7177513de6498ec7178913d60e3800718a213a6310846f075903ae0038b17161e2c647db846f0e4235e42f680ea81c708c400780af08be3114274810f162a28b45638b2119c61c4437384ed15e613bc56c80e3030513be6cb8485027a017c2098d5b1d2113a662284ef189e13a45b144ef81ae01b46b344e983463162118c0af0a9e003c03984e509d2001c2778b75004608c2277c54f011113b62548a7089d7008c07c8ded1bfd13a6622800f09ca03e45b18067211e313a226c44d159d0e3e1c78ed289cf003c18bc633090a04f40f58f19029e256c18b8411081e3fb435085d91e3913960e78d8284630e5452e8230895b12b462d44e196c6305481a8c5c899706dc26c44c9804216b40ba4079893a01e225dc1cf1de912760ff8b0088f71d247748afe8403003c100445f8b26003c2c8444d88be1aea100cad518b904365628b8116ae0e4c50c40af815e003c086865d04a6080219fc797189d067e0ff8c54815f04340cf833f18e611341bb865d08f602bc7ee444d833e12cc19fc10d0cba0cfc1bb844d14b215d47ee447b86ee127219fc10d0cba11342ba84bb067e043c086844d0aea067c2648b19184e11ec1c8837e8993001c22644bb889e364a19fc10d089a15d419f444d98b6067e086865d033e113c22685691b2511362268c388973001c628449d99da3a9c822444d821a19740cf844d089f33b43b088db19d238e20cfcebb033d0eb64e38d5907063cdc1d2419f889e2bd408684b9089e12743af83ad16aa008c0cf905e875b3f2c25185691d321aec35a8d0b0e423c241d6449d8972113c24e810d097215a451d44b99872113e086865d14b211362b58d92888f001c5b04231846231221bec3cf08de0df221dc1ff10c50eee1b68f31077510ce2278ca0873b1dc46274251a06a308a098cbc109722f3a086c131054e0944084800f021a0b5661f90b9186d0436084800f0c860944098806d021a043c0378315073a0b542b0800718fe1f5c612439d80da043419682250ac209161e7845d04890cb60038c5485ab001c64a4251826230e41538109001e04c4036810d188a043c0378315098a3174627855d0982263c116c25f182904c6084800f084204c40d78afb02630424098822d001e1084282825b000e257439086b50ee6071c1288c56845b04c4084800707320cb2098c10905aa04c46208a83154e008c242863301c209442198fdf188a071c1e584fb176603346f38087096a307c12f8e22826304240078421026101de03b822d0016370437a413182120b5421d900b073a2ab464884850c6603842198131188a0f2c27d80cd1782379c04384a3096a0c1c611439d8062402c223855d001e0f7462f84c100ba0e742428633089a3f7c2718e55019a10cc4f289210156172a21dc2d50212111c28284bb08762dec64881ff090a18cc1288fdf038e03344e88bc08977111c3cb8b62888f003c6548ab31562121431980e108663f7c62283cb09f603345e78de7010e128c25a830718610b56084800f05aa31d4638839901f60f3c70a8c6885ab04240078399098a0b5425d80310992157422344c98732313a223c3dd098227941a8d0ad07d20d440258275088d12ee7a084ba898b3cac6a484cc8977113c5c244b98f2e2cf2227c7971915113604181fb207a27bc49d844f089a14cc6cc8e0e8213042400c8c3c896731cc244c00718d908a63af84888213006408482a7045112760038c1c8213006424e81090966001c2498b048967042424e8019213a2f8a244c007186d042624e848900320424620423d800e2c12084c0e102120ddc11e44a794a23072084c00718d60f3c08444a59e8231c224ec0191871122600c8c3909122bd21b8c5dd06e112261c88c3508c6205223ac0ff08121d7c634845b19ca1cc439d870f1afe1eec6ff446d800e30d4635802d1739117e3a2845e8263041420981311ffe02046fa8fde88d7019c35c86e308ce409a225cefb0d66276a21fc00715890bee0fa867b05f5107e11786c487f702dc3ea42dd821e126c7ae876f1891074658c8a19184d00be0038c92803300bc0e880190583001c629402f854e0b040e8801909260ddc0178b2f0ae61214236402f8ae6319c543814f1892073c0178f3c858300642b9801907220b040e88aff1e363182160c4630031074600c82c103a20b745c9810f093615b46b783a78e521b9400382a188d60a821cbd02716e90b760e882c100320b740364365991242e463f431d8b2e24b216ec0d70722001c2318ec50e4235e47f842c1854e0742150d02718850a76841836084cb12a45ad4261836e12a481d41d1803211d40e841798ada3b7c38f870f02f22be46ff8ae9160103ae1e78d4e805f12141bb835b07a20d742578d970ebe00dc07581f711ca1ecc606802f1bbe41b43e78cb5093907460c781af800e2be20c7c391152505ce1de897c81c312140888341063a038477540198032316a017c02f0b661dec3278601035e1a8a075c963068202ee24286a502e500662b38018813b03fc160401980323cf41538fcb06ee00dc7c9836d006e1f3c681829d20890066130801900da0404087810d19c2027405d8aed189d02ee02d8f8d07d20d840c580b2813b311405d80eb06c20d3c67c818f09920f74645809d1aa2))) (q (ReplayFast.packedGroup 6 0x1ec63484a502632a1c0a74103801e3cf2044c07b015e02242c781031bca323c19f8b7a820702bc22f802d0112163c31a807b0206389c0a78a87191e2ab45bd8131019a08140ff89d0820702bc044858f00f6153c1cc8c8f04a22dea044c07b015e117c0168089029e2a1c6274089801e00b468280888083369402040eb822218dc2428fdf020502760168d0515f501ee0168d0515f630e403d802d015e117c1a0809d0b1e18d407581111dd6053c2428d6107a610440b7865b1ad903ae03d809d01d604d6057858f005a12d40f581bb044d03ae126831a813b01ec018802d015e117c1a0809d022218dc775848519d605bc7b3853e80f703ac03d8bb302a22dba03dc0af026a163c0758363040204c4066808700f62d8a09ac0eb005a02bc22f83411a0a04f4007809d022218dc775814f090a0f441c3841114be040c08dcda7061205b42018cf11fcd040e17d81f50d420a5c17f40eb815e117c016813d18fa03ac07f858f013a129207fcc7d02060d0431a860b096a07ac18e81bb1fda0bfc099812f207d03ae01680af08be31f4252802d015e117c63e854f09c202760078061011312b418d402d805a1d7c04e80eb01120b52047cf2b09a6172c1b082851b990226075808f015e117c242809d0b1e18cc7ef802d0ebe190c0878089000e2c3c5dd840d1e5d0226075808f015e0274016875f0c86043c2a780ff01122be207fc00701d730e4622808f015e117c242809d0b1e18cc7ef802d0ebe043c57d8c4f019a008c0e7907518b90276057802d011e117c087803100e2017409e800f1d6633ac6b08539023e04d41c684071236008404e81b901d630d41828aa914b6076c3a740eb811e043c007802d1d66358408f805d015e00c46758539071a101c0dc80eb0ebe04f42a7873708f639e40dc807102f228c2075cc45145a2a9c7738a62813b358409a807f1d5212140ba894d0b460d846618337033a05ba047c02d0ebe02bc2a7808f0c86027407580ff048a30d207fcc79217231aa075c75f006202bc2c783510c8631c45d78c6918ea102422d83dd1c3a1c543a18457023e020429e8878813b00b43af8031015e023c2c783510c86153c04e806d00de338406b84c5062a145c07580ff01fa311a07fc245097103f622e8409053903ae6228c4f07ba3174260822d130d0276016875f015e023c321809d01fa03ac69e836481fb153c044809f01fa09fa075cb1321722c3a04fc007162d02766228afb039e0c6a047c0af08be00b43af854f001e023c04e8c35096611b46388b07147e11d204ec02d001e02bc22f808f03ee3acc23d84db02361faa047cd61006233ac03684511f5605740af81b900e7176429f402d805a027c01680af00e60e642c74073815e00b415380730a9e003c0478f3d01d6027457a40eb81c6368a04ecc35013a2dc463b844b1769027677489fd00ce1ad47f4408f801e00b41bb82a700e630d4057854f18e231cc5838621140203fc01182d91a821aec35c83831a1633742888aa1085500b6016810f013a01cc057854f08be163c24286331fbe30e40478b6d160a091c5d8408f80e6023a016c09d00e602bc2a7858f18720e3c016806d19c2035c28b800718d611bc14e840b058500b60398c39071e02bc2a78007160a00b41cf8638813b0274087800f00e602bc075848901d60e3c2a7800709422c12075c00f186a2dbc6348c73160e00ac50084ea813b003c0398c35015e153c04e806d0202035c075838f046231dc7638bb6846333840758c3b038e13a2075cb6f18e231a465f8bb2813b003c03984b3015e153c04e80af00e6153c236409d986a31c46398b0708b6280404e407380e6027c03980eb0732163c057419f86ee00dc836828f1f2503ae039800f054e3cf423d81f706ee368c07184db023623aa071c377006e0db43e7805f12aa3f2a04fc37706ba3e4c84a8f9307a20f4c5438037015e04f422f8d530786121429a84c70a7620bc2d9801b003a189430882411efe1a8204ecd4b07060272039c0af0a9e117c039858f013e038c0878633090a3f7c0cf8231015e153c039858f013e038c087845f090a18cc7ef819f01d62e0456280230975067e003819f161e2eec123cfe30f3a3b6a0cfc247035d02260e7808881c7027c05780730b1e038c0cf8231800e2dd20cfc0af00e6163c04f80e30a9e03ac5be8b81136a0e4c3908ec70d6a2cec7ac8101158903ae003809e81c7153c1ca800701c631fc763837d1776040458740e3800e153c071810100de338418a85170a3208640cf83611062210c1a782c7056a20ca071c1af000e073c21d837d1929027e05780730b1e117c622809f021e18cc2428fdf16c62bec62781cf0046033403486b30d7e1dc462e409f96c6311405780730b1e153c07180eb020201bc67083150a2e14641b0834f056a313c04f8c5d029a07fc18f89d481d72c543cb8b2281c710cc62281cf01fe019c35986bf073a3172039c0af08be153c00780730462038c075810f087e001c5148b0f16323f3439086d50dce13b457884ef128e2b5a075c0e3046202bc2a7800f00e603ac27a810107f209945bb8ec716710fe65c48ec71681099667081c700da035c13284e916f9099667081c700da035c08084e9167e021c31884e916b6099401381b704be13b41838d450dd61c8436683f9074913d6057854f001e) (q (ReplayFast.packedGroup 6 0xb424d8cb9018a12a457840c5874600b424d907315e22c140e68e2880d7016c72d83ba80230034210806b0936043c0088b190ab63c4c39086b5018a309c0758c4901f23902062c10f01890046210806b0936003400880eb01fa04dc5b085550247310c0ed8db281fb1084035849b001a043c57c40eb837e04dc00683a302220cf403290490b1612148508c7d0631030e19e8111200a1cb454082688023043c0088f9880d710846298421001a01ac386809b99722be2035c137197201ac72d8ce1038e155478987210e5217b4372820516ae05745cc406b958a3f6c008c0c30e410036003842118a2001c2108c55000e00441c984210746003409b802d0936156c04d806b15f1026e04d800d026e156c1c9806d01ae0e8c0168ce108d2145c07e409b8842003409b855b074600b477183a3026e163c0d64011800e10840068011026e156c1c983a3005a3b8c78d40118842004457c8f49182500460088fc3003f108457c4011884200342ad8393074604dc0168ee315f233840e383a50e4217b41028c52801b108425c81b9000e156c0088393001a108442883a301d600b2008c00d0842004400f844680d70e7c7dc401f89360e4c2ad8f4b003e3b8c078871f0d7e02dc1e7809b085a000403540ff986e310c0ff8f5e813703c438f86bf0e421b2405b83cf152a10b4004806b99a630d200fcee309360e4c00f80070ab61c4c5b68ac51ed22f5c390891d1675007e24d83930ab6048c24d8393000e156c7a5871f0d7e1c8436483a317ae01ac00f40118842003424d8de1072606bc2ad8712801b10840038c55000e108462980070842004424d83a3005a003403681011a0a1c3460980d70097310c5d1862104be102c0138087079e026a006c0070842003407f8ac4801b11bc210801109360e8c0168f170e421c7c061800d000e310c0258af8801b1afc02b855509e601940fd8eed001a0e12061c6b5000e031460940118842001c62a8007036611dc210801118da2dfc7b487210e3e1b2435f806b9bd6334a008c393000e06cc23b84211e2e13cc2aa87210e4e1c7c6bc85ed0daa1d142e981e31cce01ac5b68b7503522d5c7a3890701ae004459d406b8aaa11dc78b87210bda35e47338393000e030c03582019886241c5d1406b88ee3c5c39085ed0726030c0038c13040a071c100806a840b13cc65d42018652041c5d141e3836615541c98007084206bc7e08fb8836706cc0dcc421065906ce0d9855508420b020d9c4210366001c67081e3038e1c34629839308ee0eac39085ed1af2001c73382cb095230820d9c4210726048e23b8f1b035d03166298e9915f101ee237847d15cd01662c7810880230e4c2798059018a01ec0918010835b0bac08441a9839a32ea0d2c34f07aa140c19d419d8432163c41f418f810e0c1a0bcc83b1082135c41e416f9eb60f120b4c2210746153c2ba801882c7003c0f28a8882bf41e46d5415d8242284a0adc1db05b105560908baa82a315941d740bb867a15fc05d4139800e2c6209ac1e50c7604446b441318bbe0dc2055cfd9055a0f4c1e8826904ee397463240918826017c6e9403d807a1d8c7518ebf101604e406381ac80930174036807f1e923ccc010809101560122096c3a30a9e15a4084411b8d6a29fa072c4b101c90436158860d047503fe2aa8ba681d7378457c40e59c1a0552071c1db157d02be06f86d11c5902765c0800f16fd02260788d29036501ee279840b07263c5c48487210e3e0d541a98d790e3210a4154861f0c2a1652039c1d7148901562b283ac809713cc2aa8d4a808300c435e8163009500b60168d05015e153c22f805500f6010431b8eeb029e12147ef813107a20e24039800f09ce039457a8391000e2b1456b8af1083207fc09681b706e639da039c041015e117c0168d050b1e01cc044404180f601540168d05015e04f42a7809d006e1d7c1bb83991e7a163c020836d07ae2bf41c8845d1dba1c7c37d824f01c63b1c55d40e3825a2b4204ec02d1a0a01ec0d7805480f7015401680af08be153c03d858f013a389c0988023019a190c2318d2a813b02bc04e807b0b1e01542a78399000e0df4635409d815e117c016807b0b1e0154682854f000e027477583171c4e053c098864307a20e2420c80e3021a03960188ceb1016089c143824281c740d4609409d815e01ec2c7839900aa001c057807b0b1e117c016813d0a9e190c04e80ff07521c8435a8fe31745027623180071e360dfc612407b80aa02bc22f802d0a9e01ec039809d06fa30ea039c341027a044431b8eeb029e12141c3841101c600c40dc807319d5038e1e884851fbe297c08d409d80aa01ec057802d027a153c04e80410722118c0b4404186ee00dc1b687cf01c6010204ec055000e01ec04e8a8b037102760578055001e001c2a781a5013a2144649409d831e015203dc02d1a0a02bc22f800f01123cf403d8055000e129c6364089868203aa03dc055000e003c80780af005a34142a7807b00623acc0fa8ceb1ac203943f581fb02b635cc793407b80aa02bc2a781a508c6001c1bf8c1280ab027403d802d015e117c1a08d05011201743af803118d22ab40a8813518460154088814f090a41544058ceb123605bc05e81a880ab072c02a415180f602243af8c69005a34140078eb3095a358457b8bc08113022401680af08be) (ReplayFast.packedGroup 6 0xf920a8cadf00da3ea409cc6d9087204b2054cf2d1f963f3c24a80a9208904d669181028263120c096c6d906f63e34434886707e60fc43ef8f6710dd040e075810301c5048e01b805b1f960ddc06184af0322255465b816f20d9040e087809c81ff016c01b837902020eea07ed03108f103ae0028c5881c700145f440c180da1b641bd84391535027e36c837b1f923e344dc409d800a2bea03dc69b08bd01560908ba2801b00b45f1400b879e081a003c1dd037e04dc139827106722a22002c3a3001a003c04f8055000a05a41be4005800e00141144007800a001c03d800b074600b400685270926027204fc09f0ebe03f40608477013e0e8c006800f000a002c03d800701c605a40758b188183027c1d18005005a1d7c24d409f800e030404f40e398da1d7c5b940498092046202ac055000a03f400380e3001a01ec1d1800f18da34447a240fd800e03f4060875f01fa038c03d8005074600340078c6d1632324c23e82dc818301ec00583a3000a00b4060800d001e149c564804b013903f603d83a3001a003c04f875f1632080c649409f80f6002c00685270746027c04e40e380f6002c1d18005005a0304006800f169e126c60480dd806e0ddc0988d351e7901ee02a83a3000a00b424d807b01c611f42b68f3480f701ec0d783a3000a00b424d856d01ba11f4075ce7f1add0376005844680f70e8c002802d093611f4005807b000e2db40368d5f01ae047c6fc815080f7001411e400b80aa002a025c03706ee0db402d835d06b605cc6818f630311002e00583a3000e00340078c528017002c747804a8017002c02ac3a3000a00b4249400b8096001c1ca800508fa015415c800b035e241c7ae807b1d8a1c846bc82010eae3142005c04b08fa0e541d1800d001e001409683ab0e3e1afc39086e7000e03746098e2b0016000413040e3800e03760028c3680ab0e547e680050e521b940258055074e012a03dc0070735015661a812901b9012e1d18005005a124c24d4005801a0e8c00781350582012c071856500aa001410b800d01d601ec7a2849a80f707740df813700ca01ec1068209089e0704523904a81d7038c0028137000e29445ab40e381c6126c1ca8ed50009038e0038055042e003407181bf00ca03f41068209089e0704545904a81c700141d1800d001e001c84b83950369015602a804b8096003204fc00d0746040a044c03706ee332c79e4055800e04dc02a8b6080f715fc74340558aca00140038122800b0034002804b9aa6131c01b83770746003c6658a56805f0f3c0be4005800a1d1c0d74005800a1c340df800d009603ac1d18137001e01ec0178b27159204e41bb803706da41141eb80b500aa3eda017c04b000a1c34075807b037e04dc57e81af06ee00dc1b6904507ae02d40178ac315c23f6c02ac7230e363ce2017c13701d6012c002870d15fa01ec56f862101ee00bc0718054805f012c002870d01d62bf456f81af06ee01ec1ca80f70c423e440c28721079635e42f6835f094615944454005809603ac002806d01ae33841d1800d001e079c24d8089189200bc07f8007184e3edc04f872081ff04dc1d1800d001e2d9a04fc6c91b91022667081e709723b8c112862119c2071c03680d700a900161d1800d001e2bfc075804b0746003400780ff000901ce1e7825f016e0222002c1370936027c0028007158a2bc41ca856500e500165778005161d012e1d1800d001e012c09ac2f701ff354c2638a568097001c1d1800d001e314c00381af01d60404386806d01ae31440258c1281d703ac17b80eb0e1a06ba05dc1bf00ca02ec106820914b2070482540fd8afe092a049c5e31456024c3e840eb874600340078f3d01d63ae40d740eb826e0e8c006800f01d6126c0038af91cb6314c2b28b6108fa0e541d587290dca05745d140eb801a0044003810f0746003c58c8af1161e075c254856504be118c76f80eb0e422c742f6906881d715fc242898a818b10bc1c6400d801a06e2061cfcb208a12bc054400d800e0032055c36109f6148a04dc1e50c760cf408882ff013609dc2cb82688137079431d833d12b6044417f80ab026e04d41e980c28023382c13583d306c100360088421018a156c00680fd013601bc1d1802d09360e4c23e83af0e421ca435a86e501d63b548138b0e813700340088421018a026c07e8315074600b424d855b08fa03fc0368ce10082058c28b851b0472310a0b1c421001a0d8421e84391092221442e82d1188503fe1d1802d093611f42ad83a3005a126c1d787270e5234fc372816301fe304a0b1c39716d903f6169809a818b00446f0813708420e4c00680c5042a365c0df827705060a1c5148e3b043e3b54133806509350316008800d084203142ad80fc818b031409b83a30c7607940cf849b02220cf480282911a12064c1398162833f0e4c2ad847d1bc204dc1d787230e521c6c3728ed5158a067c0ae8fd915ad067e1e58de10a0a096c51484fb016e0edc74b8b1c818b156c06280fd9bc2096419286b50ee62be2062c3610a0a096c31d81e50a462a2c27d40a986ee25f47c180a904e6133c0cf4011801a031407e8f5d0746004401684210936156c78987290dca0a8461b40fd8022108404dc3a3005a026c24d40eb874600b424d8d3916090316008800d04f600442108393018a074463640c58746)))) (q (q (ReplayFast.packedGroup 6 0x1947f2819703f6087c2a7825d0626369406680030d9e342c0c284f30a12184c4ad8d1518a105ee1338197038e05ec0c2c1a118a505ee829815182a2154c0d08c4282a3082c62b4133826600b209ac1d3049504ce099801305ee075a099c22104aa007c0098527026612d40f0860b079606fc70181bb1c7635345ff821f04ba34b414180b503323cfc38886c901d603ec0014133803e004c79f87110d6a092c68a81fb00ca056c1434123999612dc2578057802a0692009c01300ae03047a08bea8183015c56f407785861d4a02bc01300ee007c02b852713320dec7e486d90ea6053c7c6873d0182072c7a085271e5604d42f181230a2e20aa02bc01300ee015c61d852713320dec3a9814f188211c43258c37081204ca0a7c583209902ce293899906f63f2436c81a7016631aa07ccf2b1c35015e03b8013044209540a785270ea626641bd86d90b0e414c39e831d069e3e343b383330a4e195402b80f918ad015e1d0805700560f743ae89bb0a5626fa0a7c5270ea626641bd86d90b0e414c39e84c5063a0d3c7c687670caa0ccc07c81359c36325a099c3a11e7e0f7411b41238ab23f7207cc559045501de009809d00ee03ac1cc81d701cf03ec0d1409b8ab2178c0bd407782fa01dc07d808ba132092a03bc52d0471009623282da8027004c04580990836040c01283a101363f242518be303fe15740db863f00ed02e670d8bf28137149c114879708420f32045c08b0133348c016408b8a4e06140548bdd0f2e2f7a009c09901ce004c11082550136106c081822104aa02e479e852701f20dec7e486d9133e128c7958f8d0932054404581d91a6e00a41058be681f309140c783cc81733cf420985270266053c09a8a590b160cf429384130266196405c81d909523e2c069c7510e1e3cfc0eb40b98686091a009c0e70132106c08180130836040c05c852701c6104c02f837b1f921b6405485871e560ee42408f9f0872250c0e181bd129a022c40e8dbd01a502e600884130a4e041470884211a46296414381050826384409780f904be240c2f180b9033d004e0098f3d0a4e048c1bd8fc90db2267c2518f2b1f1a12640458d3700520544692909901f2082c5fb41519c362fea091c29721320912009cf3d0022017c0828d23050e009402b852701f2097c84c87a3049e00ac79f84c10e2223fc79588d709a606c42e588fd11c2021400940e78132106c08180e704420954091809b81360b0c07141239e7a048c0a8418f805607646dc41519722033484c86d717f5048e79e80cd2132348c10a8183049d039e04c841b0206054408a812306f61b6400880e70b0e0aa41dc84811f3e03345f2825f12022fc2073cb91019a426462480e711f105466918123850e149c21080cd03ae07540128ded1e7d026604c8122826b0dec4cf85a30ecd048e0c2852706f63f2436c80a9034e2f7c059cf8d1c350266691817c809f040c00f803382a2149c3868123026a02cc7ae806d19c20dec36c8fc905423e340c8804f00a600cc7b389530132149c16a832316bd04d629381350aba0a74037819c8273119c4fd41238a4e0524091818f05a6048c09c418f9eba1c3461a814900b6078c0368ce11cb60dec36c8fc9032a10f40c8818b009e014c019881d12a609c41864151847e09ec293815102920b542ae81b7039a01b472d80a90db23f2406b81130796128c26c8b75031e2cea16ac149026a01b472d80a901ae2cdc01d8b6c82a305240a8806d1cb602a406b8b3300762d5a13dc23f00d503063cb8c1280d709ec060852705aa00dc1bb806a85ab078c169c79703ad0b460908204827304e403642cb83261e5c0da423f9bc208fc0e6852702b908fe72d8eb90a4e0b2c0aecce11cb63ae4036837b0db23f2400882a1087a16641dc82b50b1208fc674815c8597149c143842102fa075c1128f3f016e021c704871085870dec7ca403f86ea0d741b58f07095e0ef41f28285099e00fa160c2cf15f10afe2408f52855b230c72a88ae813f0b3c582401f803e027c04e401f8a4e007a04fc4c106c6149c1ee809e85530dec36c843707710a9e0a48287064603bc3f688350892254a150c4d506b5001600282be81970014065424d800a093214ec00515a90a5e0029066852300147bd428f800a298a143c005188909fe0028b2284e700145904269800a3012132c00515c909860028ad884b7001455a4259800a2aca128c005185d093e0028c8c8497001462d4247800a329a122c0051805090e0028c728483001463a423d800a31c211dc005163d08e60028c9e84630014650422d800a32a2114c00517e9089e0028a8e844b00145d24215800a2f32109c005179d08360028b9a841300145e54207800a2f42102c005178108060028bb283c7001461c41d7800a313a0e8c00518bd07360028b628383001462e41b9800a323a0dac005184506ce0028b14835f001464541ad800a31a20d4c0051559067e0028c908327001460f4189800a30ca0c2c00517c105f60028c1482e70014616416f800a30c20b4c005160d05460028b58826b00145b74103826a2fac0818151026a01b406b852701fe04040b28163005213045e18daf16f9058e7e4837b1e5621aa0a8c1030a4e266409a81030a4e2c5c260837b098a21aa09ac103026a05420aec655042502ce02d836b06ea3c1c79883d10166) (q (ReplayFast.packedGroup 6 0xc5868a250f022a0c7e486d900fa12bc0b5809e80870114021807300061c340ae81c0808b010c026804481830b3c58d4045800604a403880b704fe1b641bd89991f1a2c6c1ee82ad09a224d2021c07301823e1c12a8eb919c2396c036870d00b601c40f38011027e04a405b80c5203a034c072836106b6010c4a6804501d103962bf8439087a10d42718d6481a704a4038813f091e29640e8847f0bc624e2062ceb9050e034c45480fd06c2166402182b507c622ac07280c505761a4c45640fd8afe10e421e833119f60392074ceef1b61039645488b9058e22aa069c48f08ce22d2062c8b711620fb445940c19f0e0302039c00300e6000411e804f18f1012e0258f3c809f0dec1da804f1a3d02e6300845480e7013403980eb000600d47c38b2880e701340018073049600d47c38b2c80e7013405c80c50e8e0a1c386847300e605f2062c04d01720302017c7651cc600ba061ce331ce10306026809c817302e401ac70d006902e60018f871f920dec1da858919d22cc430c85e3139e1efc30087c280d70004630404f8afa123200fc41b0ea500666898066802702dc11a40078382000e001801900e2013c081806100260b1406040038006001c00c8071009e040c03080c30a4e3f2425180a9003e1d643cb8bfa809f01ac060841b0006013c6708fa90a4e001c038821900323f2436c837b0a2e3cac25883d5077a02e40ff8be70aba0a32027c41b0a4e01ac02780c180320302035c019000601c4009806b058a038a035c0190006038c00f806b15bd030e1328229089a0912035cbed1b861d6200fc0030032001c5f14019803e00640358ce11f920dec28b83b480030f3c07880b71c6a0004015406b8032007c29380710066013e36c8fc90b92016c81881a48033007c0308019018a013c037801f000e01ac07283cf0f2e030a062c01f00c2001c02782cf0359013e038804f0731006600380030a4e01c406281ff033a163c00c865d08fe123c0cd40c3835e030c0da40c5800e000c29382430b1e04242a8865d091e034a061c0f1004e00aa045c6d9079601de01180ed005702dc4a8401f8056007c09486ff01da107a015c01f00ee001c2938999016e03b461b802b1c6d01de003852700e201dc0ff80c30842031400f80e5004602dc07682190fb61fb4153810b01161b0435a8069149e093425a8d970466089c18040e58f2e06ba062c0c3000e01c4001852700ee07fc210841b08e6031426284b5043220e424880e50c6a07ac292869902f1039620d80f1023a1fb206fd01d043a0a0469740c3800e01dc293807103fe030a062c0070f2e0b2c81b81b28187163c2ae82cc81171dc41688e6a809f106c0274077800e078a026c0ed1a7204a411786b8800f013400385271fc206fc7e4837b096e014c46980c4800f06fc00185270186075c03b80071ca63cfa026c08b0586013204dc0eb044a11cc0748cdf01bd022e026808b0a4e1082045c0770046022c0eb8077000e3cfc38886b51d1a03aa045c0770046088412a852702fa05441ad835d07a23cac045809b0352039204dc22104aa01dc2608f3f0e221c5c35a86ad01fa0794085896504da026c0e8415182fa01dc011808b03ae088412a80771e7e1c4435a80fd03ca18ec7ec822706ae02aa07ec287052e23a2045c1d7000e0b5c112404d811605ac04580030a4e3f2436c837b0ea642d46db8f8d093201347b380c503861e1c40e40c586f6203c7708162809b0dec36c804d00a6005475380c507f9022e03b800701da022c0be402986ea3c1c07e835c800f030403b806100e2004c16280c100ee018403880130006149c0df8fe11f920dec02989af1996128c80e80150052207414d80070f8a071c84682490b12000c0a88bec830b382c13585cd06c103fe6d3835c8183000c071407780ee1c3400f4077818203fc20d807681ff030407f8de1013903fe001809d0e8e0a1c071817d08e601cc12540c180e2007c02780eb006b37843a94003829201c40c28035000601bc0cc400380e2000c0a480c1006a040429380ff19c201b40d0841b1f921b641bd85170a26146c1a78a9b029e16ec32a81670cc22eb465f8c56800700b40a48071036e1c3400141b7806a05240388de1018106c626f880e834301c40a48103030b018400141658eaa337400540d38a4e0e0201ac1a10332149c06980ff19c2043c7e4816506f61d4c0c88035030a014a0d0c07102920664030810319c201b408784f3038e035c0698fc90db20dec3a984a303220f2c02383b90a9e142c3aa8cdd1b7506762a7855f003106660a480710005034e0a48071000601c40a48061020600b46f08eb7050e149c2108ce1038e092c27985510c42034c2864197a03e0cd2020c2ed0081037680580dc805f11cc017404b9d5e012a00cc2210031065647b800e831f1054781417b8762003a099c9f9001d04c6663800e824715e400740fb80be033455e805b01b201740948aba816b350c18840b38ba20c0a03ec3d3141500fe13e807c8007004c00f813300060b1429382190a4e00fc1bd86d9079604c4059881901f6385461b40b39f92128c05987590f2e324a001c133003e000c00940658c0218f2001c0030836149c1bd8fc90db20b140914003837e0dec02980b5199600d401486d90796149c4cc8fc9096e128c41689af140e0b140bd81dd067a) (ReplayFast.packedGroup 6 0x14c43887350e361b641e58a4115f1014e1bd80011a8e37bc58e404f805e106c04e801b9f2e04f400d402f813a00bc00040459f3e33a41ac402f86f61b646a3873d08a62cac51785e300362c5c7c689bc804b00947a0802e804b3e1c075802f009e0004044822104aa014c0358287008a02ec0128465031201c41034045851e1b5c0d440258002088412a806b050e02ec03983dd05b608340ec8025008901ce0da820500e3076470f406b83b6056c70f86b320a20812029c0010112104c082812f07d2296402981a904b60f7467185e30e2a248c395806a80a7014c01181d719c61c4438a86b50e560a4403481d100d70f740a340538002088412a80bb050e056c359870f19c6075a027c0010afe0224070828703b6056c359870f0086011670f8ce30409010e242857f068a1a941108255020a05b485090551b2202f40af402f9f0e0272014ce4709fe01f2012c11b0e2100662328d8a800300040018bef004a0064027401b8052424a00cc00300022fbc00c805500490066001800117de006c021802506f61b64038813f003213e40bd842f087200ba00cc071027e0dec36c8f8700022e4400c8f8d008a06047df404597e618fc70f401986f63b2c7c386d91f9200045c88f3d006e424c1eb8d03093e0064028863f00d5010e00080250db2391c27f805f00e2022c537807c804b0004071401b8002099450b8a151f920dec36c85c91d960f447cf8aeb0ef6178c7238001142a285c038813f030211943d785c1127100660128c40802f005400d87f68003014c0218017000200647e181188033014c0008de10032011400080170032010c06b8053022601cc0018071027e055423380d080e7000c12c8213050e02dc09080870646054c36f86c9216203540b74053802e006403986d9079601dc07e404380da01cc00c801700060dec0728019002e000c038813f02aa237a00cc017000213e400781230032016c1c6806d00a6046402181ef16220d8478380751d39010e1df804280a713e402d838d086204ca00cc01700a6045c000800f024613e41cc80191f0e3f241bd82c50db216a4443806302f60efc348868b071a3a740f882b7002a0a4c17c40798de20e3203ac88700c63a6a029c00109f2003c00b807106f61b640bd8439085e04fc017c38d00571e9407d87aa802f02a4000807517ae00ac02f80711bc20e6401782c51f921b641bd8ce1003212c428b851b069e2a6c1e0848d043201e400b818700a60714468820f04e21c1a00bd01d19a20fd400b4079800631e42308c6e805f000c54c8231050e09040dc80b701e20f3c2398323005e030c0ac842707c20f6c09386dd0dc2185c35f870f0e3633241b4840503fa01e2054ce5b00e9022e13e8279028a299203cc4bf016501d601580750116000c1678421037101d6015800304fe266406040439e02105c1ea402b800213e402f838d08261054000800f00333f2436c84b107a9000600080430056031403c80191cb601b406b8fa900ea0c8c110800300e204fc0aa880307ea0fea03ac003177e060c641401988ce01e4021807509ca02dc00c407580f20314015804300062c4c077807501522c6a00cc0ed02520062068c221100a12046c28210819f03d400c407980f2000601580030002318a03ccb9301a2033c18f802b000602dc03c86d317a901e6001802b01a2039405b80cf063e010c03c8acf0d721b8c0a981210259034606780c50056010c11080030826042c15f890502fe2d1c05b89050216104c20d82b900e2409418780d10c8e0aac17082e505be0d3414c90170b7e22f445388bf118216d409385f4819f031401580430006034c5968023019e2f5466280a91931033e59680ed057e033c1958cae81a7034c074841b01bd04b60018baa81bf000c01580e5016e010c190832b00e204fc0aa80de81fb000c07280b702722b7206fc2b9044201c43ea87e701be1ff411187fb05de0b9c17987ff100216e440440e981a600ac0218003016e03a203cc00301ca02dc56e812102a61b7c36e86d50d7e348403c40e981ca05540a986df0dba1ad4567876d15b9039607680d915b9034e062802b0086000c03880b701a60cac15f8b3101da042c11087d3202a037c05f87ed053e0d22069c02b008602dc06780ed044201c43ee80df093a20d2067c10b0fdd027e07b8473016e0f3c04f406b83221ec202ac7b9009d01360e9809c8057015403580550056013c0258001059e06ba015c055016e010c038804d1f921b642e483d5077e0ef401580cf0f92045c09f81291139033e8498fc90946017c1c684f1058203b4069402b8086015402686d91f9217241ea83bd21260f2c06787c90582008c01540cf80e2134436c8fc90b920f541de9093077e0f042d89031063a128c02f80cf071a035c27880d381d20b02026c001009a08ea02ac0c50f720b3c03880c5016e034c7e4837b0db20f2c1e880fd027e03944cf85af0b4604b402a87aa825b1b642e0812c81cb0f441e584af01ca16842d5878700f903f602f8413071a140424b82cf01c903a60e985670eb5039603b8a271452369a069cf2d21260de42ee84c70de61b6403e8d030f350316039804b059e075a039c493059e01ca04fc323205101ce02681b2808b000c120806d1cb6035c5dc8fa9007631ba021c073008a1ee402181e2808b01cc021804d02d2))) (q (q (ReplayFast.packedGroup 6 0x355203ac65d021101ce3af805680a7014c02b405980020014001404980920d6a028cea70b7a234c02840498002001400180730022015c0188377009204ec03a40498002015c09b8005005a00440398003001e01242df81f506ee00c402e807f00b201ac08b88ef11da0fbc1f6889f054623c2024c03100da36a402440758002000c0078057026e00b424583e9028236a40fa85bf03ae038c233896a80b302b426483e68023015c008828504ea04dc0e28057014a33ba008c001000a000c02b860b05120a1413a8005201604dc016805d1f260d8468684b7091617bc00883871c7e025402c865d021201d434b868f0a9a01e403d818b1dde0faa03dc057026e00b4224827506c212dc2f780050916338408b80570062017417e818d01460faa03cc60f1eed01d67c9836100ae402c30584b7000a04dc016848b04ea17bc008838700b201d429f808680eb402c1448e3f070e0d8430582810062017430080b900f20adc1e38021031a062c17a8ce1022d016602b813700ba117c012401180ae0a241408275026e00b4018805d071a1dec04683c90162020c29c8543021219741a680a6800b015c09b802d00ba0d847c9807504ea0a04002845f14b20d3402c860b0021016613a8057026e00b4140834d14b2117c251805900ae04dc22f802d0cb2123c053819f1882062403d822c80b309d402b8137005a0a041a6805d001e0046084848f0cae029a002c059001e197403a828906c2015c8058137005a00c400286371f8a04240ab8289050a0a0413a805d1b2e12bc6c3838d0a7214043bd8083011a3e0405a400580ea0a0402b8059021a003c32e8137010e001429c8108800b015c09b807504ea00b41408347001e0a24805805d071a391c208840f1c7a080c0fc8011022a0012043cd7b00ad016632e8075050a0d8402b813700ba016430584ab010e05d46e38080810f04dc734407580ae01d4018880a80ef0914127803b042901d602b813700ea021c32e845f14b201dc02b8137005a19741a580cb135a268404483f71349022602b8137005a1974247408780ea0a1c7c9836100ae402c09b802d00ba074403983e90282104c0c780870112182c31984ab0962004422280c9011601040a6408b857a2f1c6fe408980ae00c42098e5b026e0a1c1b0805d0212249434a810d03ee111415e80c7031a0042043c0570062104c1b0900b00ba108c22086250c5e031c4a782270b6501ee2ae84ca80eb015c09b802d00e601d40e886371f8a050203ac057026e197403b85e300e901de129800f00e101d632e8a5900ae04dc32e845f112101ce6b0805680e315c42b1824280d701ac066826480d703640668260801b015c09b81690402003406d8057026e0804006803b0359018e3358e64804f11cc05b8027079e02ba02bc0010399014e09b81e2809f0004007800280970584023c00116b900f6000852700060584017c00116c9006e0e3823903a6338411d40198066040a005c1cf03c5000e0e6813701d6078c0168003001637647a0809c8017000c00580e308e600640368ce105e6163c0ce848b07fe042200cc0e3044a11cc2058ec90139002e0018f411f860272001c2871e82006c001824102d208a412184730c4213cc00587391a1633840e385510a19000e00d8f41050e000c2398323003201b4670858f0082067424589a4803309cc13f81651b3d000e12280030031006e0f18f41050e01740718473064600c400d8ce100da3ad403780411a86122c0178185098a260c4d1825f02de13040da402f80ba400401e401b850e0c8c07b847304fe04741e780b7005e40c41cc84cd03661574260801a805f228c1fa890a803724bc487807b124d00661348d9f0489001e04d80e280071d5466e802e8003014c001801b0032001c02582c5000226641bd814f0db23e3439e8047009e039c63780a11851014e00382c30095013e64a8fd71959006600c841b0006000400d8007009626647e4837b0db2053c7c68f9f069e19540278d0500da04046708a9b1b9e059c28b8661193a32fc5ec404f80a62c6a00cc0030002006c025800708420064594806d0202035c02740198906043c1bd86d9029e3e7c00c405387ba3f54598404f8036000c64a818317a5012e003804b00020dec02784870765013e1bd801b0b1a0ed2025c047000e006c1bd86d91f921724818875300ae332a023c075000d006600c8b30800f001c00dc01b0262006c1bd800e804b221c03186568037000400d80250087043c3a98ce100da3f241bd8d1f0322011a017c3cf0849009600d8001021e0404025806d01ae00940d181d6804b06bc0c18208803700940178f870002006c027804307ba0dec5cb86d8808700046918f411925006e7e4837b0db2006c6a38ce91f1a2c647eb8b2e805f00940008273005a02241278ce30e2a1cac01780430dae0852021c02d0112093c2098105025e0fa402183dd048e2964049402f804a00040168089049e09cc0738238804b00940358001005e348c3a9402f80e20094017805300d6074c0398a591f920dec0d3881f10de21ac0c881b080eb348c0004073804a01ac6a3800080e3014c012806b0002351c620837b0db2348c39e83cb1f1a01c443887350e36290461b407184ae26f4635406b805a0002029c025009f000400dc02d1fa2006a017c04f005e027436c83cb1f1a) (ReplayFast.packedGroup 6 0x547e480511f0e0264009805f003a033400b843d08720ff400c877d0285000602b8fc90016015c00d848119d21b6402b80070042120424183d107a63e341ab8437085e0e3428084ff000200442e0802507ba02dc461401184de09e409e8011042e0d34011402189061b6483e85c104fa09bc05f401b9a3e015a005c05706ea001c098801b0016004a00dc05706ea3c1c00380370041002e02b800b1e0e0f441ba835d095e001c7658045146a00541b6836f0de632d46ed81e9050202c400d8483087200aa00cc05f00f6024c04a80188037017c1e8800700ae3b2c1dc85810a76006c21e862b0f8e3ba406687a080370e2c1c4805f0886184400d8cfb02961ef4088807a804328d41b6836f0de6131c03e400b82d6015a003c057133200a40038065016e119c02b86d906f601d4005807901da00b421c80211ece2312010c057000e00a4032837b00ea1b64233800b00f203b47c68fc91e56009c016843907720f641ef8089010e00841e883fd203a134401885e3138224dc02c84c3097a137c0958589128202cc66885f301fd00c60328467138900b648b805709023e7c02c85e30c961e9c19789328053015c36c8f8d06f63f2407c8074804f26dc21c8914800f015c7e88071000e01d4260836300ae120c36c8fc91f1a3cac70c89c107e60fc44638f671391008e330821b0cad0026004801f9e8201e2004c07500120034024401b86160b8c0864019824a018a007c00f00590036006819500e900366f0800c8027016c02e8078801f04dc02b400d99c2011c006814900c2040c0f6807f00ae00344d981ef011600e4026400d80ae01cc1bd81ed00fe015c0f681ef12e600342c183b4801b07bc1a58327108e097c045400b8836018400c400980c2338400481df0016040c02b8ce103be141400f400980ae012c02b837b06ba128c67081c7001233343aa8cdd06b60f2c03680d71b75002603080090205002e00484f300ae0dec006835b06ba128c1e5800a801b015c20d803506f633840e3808308e6143c61a8dd9004e0232005c06d01ae33840e38ccd0eaa33746ea4009806600f2003c37b00ad00160e980468007015c02e80050026000c80580070012089c014400981d6003c02980ed00121ae466e800507963fd2003c053000e0524030806b00ae003c00283cb006202dc01180090d6e1b2c71682150412074c2398e45019d00260338eab0035001e02b800f01ba0524030806b000a0f2c00580670d661adc38786cb016e008c04b8e2d001237fc1024003802603b401d801300a6000c0068007000a0f2c05b8023007e1adc35c86cb0dc6025c0428647023e3d0a01fc023026a01a201dc01301da070402b80b7000e052401d85dd051209dc02080bf0982229201dc00d000600140038bfd012100360a4801300c201ac05b800d00760d7402b81370026001c05b814900c201ac0188de3169a014479584dd11424074668403b80ae004c003814900c201ac02e803106ee023c3f981d7098200ec1094007800a00fc1ab801301ae001c14380030216001402b900b087a0f2c05b8023009e01bc71686cd0d7201a40e38227015501be0858224809f02dc006c023000a0f2c02b8137001a01a435b86cb1c5a089201fc35d0026035c001803f000a0f4402b900b0b9210d402e80a3071900fe1ae84a300ae04dc00681e3049607042798e568027001c143801300062e4c04e4013800e0a1c0a48013013a015c805800500da080c083831d02ad004e00382871e920272006c13503c5002e030807703a60032003c013001605f4029803f013a03cc0034041a00206a201fc0570292402c22c400b8026020400582b9029200fc050811d00ae04dc15c804f0ed100fe02b900b006204dc00282b9029201b4037811919c20104001834f063a122c6bd813b19f20ac401f8e4d052a119c1b3400b80ae04dc0e38ce100160272040c17300ae04dc0c98003001e027c1284013857205240bb80130006015c00281370062003c1a78a6119f207cc4058ce10562028408e82c88027052402b8005026e004c72d806d087a338402082b902ee00145308057029a0abc7b680808027015c09b809b057205dc0f882b902ee004a051c2271c19028607980f70475026e15c89ab039205a2000c001211102560008f78812700045a1408d80022cda045c00116bd02260008a4a810f0004526408380022d5203fc00116a501ee0008b5080f3000455f407580022da2039c001168901c60008b6080cb00045a4405980022e0a026c00116d501260008b66804b0004521402180022922008c00114a9001e0e7846a80070004001400580ae04dc016803100ba0014024800700da0d846708d5f1e92062c01080c70231001e6b8800501d60124305800500ae04dc016824b00a60134008809d00460f3c00340118092182c02c8025044e015c09b845f06b601cc0088005201600b4018805d027638fc80d848b07d2063c03880650d1a14ec344864f127a10747b9819680cb38fc0c780712036182c0328ef11bf6345c0fb82f105d21a82038c4b7105d01960c7901b1c7e008482081ab02e20a2c03285e7105d01964c690410c16369c05a893d04c607dc3138196804b0094024860b00ae04dc03a402580e6015c02c80490c16001409b802d00ba124408482a500e227ac25b8ce900ca009415984010a02)) (q (ReplayFast.packedGroup 1 0x58400040038006038a000c001005e0024002800d003d001602b8f87000e01e46d080050091001e02180548003001c02b837b1d96002c36c8f8d0002) (ReplayFast.packedGroup 0 0x30002003a001c0030003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23896 : (runProg 6 (evenMask 217) (s23896,get4 s23896 0) p23896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h47 h52 h68 h72 h74 h85 h98 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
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
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4772 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1169 u21 21),Z5863,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7462,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4885 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1388 91),Z6378,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2475,Z7702,Z2475,Z2475⟩,Z3283⟩,⟨⟨Z699,Z5123,Z699,Z699⟩,⟨(R u27 Z1554 27),(R (R Z6969 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2740 101),Z3596⟩,⟨⟨Z906,Z5596,Z906,Z906⟩,⟨(R u37 Z1881 37),Z7143,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2895,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4804 u8 8) u72 72),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1201,Z6053,Z1201,Z1201⟩,⟨Z2345,Z7513,Z2345,Z2345⟩,Z3178⟩,⟨⟨(R u27 Z531 27),(R Z4911 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),(R (R Z6448 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2537 u97 97),Z7806,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3313⟩,⟨⟨Z726,Z5168,Z726,Z726⟩,⟨Z1614,Z7013,Z1614,Z1614⟩,(R Z2803 u102 102),Z3690⟩,⟨⟨(R u91 Z964 91),Z5721,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1974 37),(R (R Z7321 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2935 121),Z4130⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4823 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1245,Z6110,Z1245,Z1245⟩,⟨(R Z2377 u102 102),(R (R Z7577 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3207⟩,⟨⟨Z618,Z4965,Z618,Z618⟩,⟨Z1504,Z6889,Z1504,Z1504⟩,(R u52 Z2600 52),Z3384⟩,⟨⟨(R Z773 u111 111),(R Z5375 u36 36),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1648,Z7065,Z1648,Z1648⟩,Z2845,Z3753⟩,⟨⟨(R u68 Z1029 68),(R Z5769 u36 36),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u121 Z2100 121),Z7362,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2976 121),Z4606⟩⟩,⟨⟨⟨Z247,(R (R Z4856 u8 8) u72 72),Z247,Z247⟩,⟨Z1344,Z6260,Z1344,Z1344⟩,⟨(R u47 Z2439 47),(R (R Z7620 u21 21) u85 85),(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3266⟩,⟨⟨(R u10 Z676 10),Z5075,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1528,Z6935,Z1528,Z1528⟩,(R u52 Z2658 52),Z3471⟩,⟨⟨Z810,Z5457,Z810,Z810⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R Z7098 u21 21) u85 85),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,Z2869,Z3833⟩,⟨⟨Z1134,Z5820,Z1134,Z1134⟩,⟨(R u44 Z2179 44),Z7403,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u52 (R u44 Z3066 44) 52),(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4782 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1181,Z6029,Z1181,Z1181⟩,⟨(R u47 (R u37 Z2278 37) 47),Z7476,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4889 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1392 91),(R (R Z6414 u21 21) u85 85),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2482 u108 108) u111 111),Z7721,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3292⟩,⟨⟨Z706,Z5136,Z706,Z706⟩,⟨(R u27 Z1572 27),Z6976,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2774 u38 38),Z3617⟩,⟨⟨Z913,Z5628,Z913,Z913⟩,⟨(R u101 Z1902 101),Z7160,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2905,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4809 u8 8) u72 72),Z88,Z88⟩,⟨Z1210,Z6068,Z1210,Z1210⟩,⟨(R Z2353 u38 38),Z7537,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3192⟩,⟨⟨(R u91 Z548 91),Z4924,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1469 u21 21),Z6484,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u52 Z2554 52),Z7817,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3317⟩,⟨⟨(R u47 Z733 47),Z5174,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1624,Z7025,Z1624,Z1624⟩,Z2807,Z3696⟩,⟨⟨(R u91 Z973 91),Z5736,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7329 u21 21) u85 85),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2940 121),Z4210⟩⟩,⟨⟨⟨(R u68 Z187 68),(R (R Z4831 u8 8) u72 72),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1252 u72 72),Z6133,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u47 Z2387 47),(R (R Z7585 u21 21) u85 85),(R u47 Z2387 47),(R u47 Z2387 47)⟩,Z3211⟩,⟨⟨Z647,(R Z5018 u36 36),Z647,Z647⟩,⟨Z1508,Z6898,Z1508,Z1508⟩,Z2633,Z3413⟩,⟨⟨Z777,Z5393,Z777,Z777⟩,⟨Z1654,Z7073,Z1654,Z1654⟩,(R Z2856 u103 103),Z3767⟩,⟨⟨Z1106,(R Z5780 u36 36),Z1106,Z1106⟩,⟨(R Z2112 u97 97),Z7369,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2980 121),Z4670⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1357 u74 74),Z6292,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u47 Z2443 47),Z7652,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3271⟩,⟨⟨Z680,Z5091,Z680,Z680⟩,⟨Z1537,Z6944,Z1537,Z1537⟩,(R u52 (R Z2668 u36 36) 52),Z3491⟩,⟨⟨(R Z824 u72 72),Z5477,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1788 u36 36),(R (R Z7105 u21 21) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2873,Z3861⟩,⟨⟨Z1138,Z5833,Z1138,Z1138⟩,⟨(R (R Z2221 u108 108) u111 111),(R (R Z7415 u21 21) u85 85),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,(R (R Z3099 u108 108) u116 116),(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4791 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1193,Z6038,Z1193,Z1193⟩,⟨(R u101 Z2310 101),(R (R Z7489 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3155⟩,⟨⟨(R Z455 u74 74),(R (R Z4898 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1421 91),(R (R Z6426 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2487 u108 108),Z7775,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3300⟩,⟨⟨Z713,Z5144,Z713,Z713⟩,⟨(R u91 Z1586 91),Z6986,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2779 u38 38),Z3644⟩,⟨⟨Z922,Z5647,Z922,Z922⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z7294 u21 21) u85 85),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R Z2910 u116 116),(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4813 u8 8) u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1226 u8 8),Z6092,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2359,Z7544,Z2359,Z2359⟩,Z3197⟩,⟨⟨(R u91 Z557 91),Z4928,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1495 u85 85),Z6622,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u98 Z2584 98),Z3341⟩,⟨⟨Z752,Z5187,Z752,Z752⟩,⟨Z1635,Z7036,Z1635,Z1635⟩,Z2829,Z3742⟩,⟨⟨(R u91 Z982 91),Z5749,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2058 u102 102) u103 103),Z7334,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2944 121),(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),(R (R Z4838 u8 8) u72 72),(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6158,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 Z2394 47),(R (R Z7599 u21 21) u85 85),(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3246⟩,⟨⟨Z668,Z5026,Z668,Z668⟩,⟨Z1513,(R (R Z6919 u21 21) u85 85),Z1513,Z1513⟩,(R Z2644 u116 116),Z3420⟩,⟨⟨Z796,Z5408,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7081,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u52 Z2860 52),Z3810⟩,⟨⟨Z1110,Z5789,Z1110,Z1110⟩,⟨(R u98 Z2148 98),Z7376,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3003 27) 57),Z4726⟩⟩,⟨⟨⟨Z300,(R (R (R Z4866 u8 8) u36 36) u72 72),Z300,Z300⟩,⟨(R u91 Z1379 91),Z6314,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2447 44),Z7661,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3275⟩,⟨⟨(R u10 Z684 10),Z5099,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1544,Z6950,Z1544,Z1544⟩,Z2700,Z3540⟩,⟨⟨(R u65 Z859 65),Z5491,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1815 u97 97),Z7112,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u52 Z2877 52),Z3874⟩,⟨⟨(R Z1142 u85 85),Z5847,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2229 44),(R (R Z7422 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R Z3103 u108 108) u116 116),(R (R Z4760 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4796 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1197 u85 85),Z6046,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2325 u111 111),(R (R Z7498 u21 21) u85 85),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3172⟩,⟨⟨(R u10 Z482 10),(R (R Z4902 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1425 91),(R (R Z6441 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2523 121),Z7794,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3307⟩,⟨⟨(R Z720 u74 74),(R Z5152 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1596 91),Z7006,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2794,Z3651⟩,⟨⟨(R Z932 u66 66),(R Z5709 u36 36),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 Z1970 37),Z7311,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2931 121),Z4078⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4819 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1236,Z6096,Z1236,Z1236⟩,⟨Z2368,(R (R Z7570 u21 21) u85 85),Z2368,Z2368⟩,Z3203⟩,⟨⟨(R u44 Z584 44),Z4935,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1500,Z6664,Z1500,Z1500⟩,(R Z2589 u116 116),Z3376⟩,⟨⟨Z761,Z5295,Z761,Z761⟩,⟨Z1643,Z7057,Z1643,Z1643⟩,Z2836,Z3747⟩,⟨⟨(R u52 Z1004 52),(R Z5763 u36 36),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R Z2063 u72 72) u102 102),Z7341,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R u57 Z2953 57),Z4542⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6242 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2435,(R (R Z7606 u21 21) u85 85),Z2435,Z2435⟩,(R Z3262 u111 111)⟩,⟨⟨(R u10 Z672 10),Z5038,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1518,Z6924,Z1518,Z1518⟩,(R u52 Z2651 52),Z3446⟩,⟨⟨(R Z803 u8 8),Z5432,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7087,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u52 Z2864 52),Z3817⟩,⟨⟨Z1114,Z5798,Z1114,Z1114⟩,⟨(R u47 (R u44 Z2171 44) 47),Z7397,(R u47 (R u44 Z2171 44) 47),(R u47 (R u44 Z2171 44) 47)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z4878 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1383 91),(R (R Z6350 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2451,Z7676,Z2451,Z2451⟩,Z3279⟩,⟨⟨(R u10 Z688 10),(R Z5117 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1549,(R (R Z6962 u21 21) u85 85),Z1549,Z1549⟩,(R u101 Z2729 101),Z3574⟩,⟨⟨Z887,Z5568,Z887,Z887⟩,⟨(R u68 Z1851 68),Z7126,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2888,Z3883⟩,⟨⟨Z1147,Z5851,Z1147,Z1147⟩,⟨(R u44 Z2236 44),Z7453,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3116 57),(R (R Z4767 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4773 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1170 u21 21),Z5869,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7465,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z352 u103 103),(R (R Z4886 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1389 91),(R (R Z6402 u21 21) u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2476,Z7703,Z2476,Z2476⟩,Z3284⟩,⟨⟨Z700,Z5124,Z700,Z700⟩,⟨(R u27 Z1558 27),(R (R Z6970 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2748 u85 85),Z3604⟩,⟨⟨Z908,Z5601,Z908,Z908⟩,⟨(R u37 Z1885 37),Z7144,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2899,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4806 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1203,Z6055,Z1203,Z1203⟩,⟨Z2348,Z7531,Z2348,Z2348⟩,Z3181⟩,⟨⟨(R u91 Z541 91),Z4912,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),Z6460,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,Z7807,Z2541,Z2541⟩,Z3314⟩,⟨⟨Z727,Z5169,Z727,Z727⟩,⟨Z1620,Z7014,Z1620,Z1620⟩,(R Z2804 u102 102),Z3691⟩,⟨⟨(R u91 Z967 91),Z5733,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2011,(R (R Z7323 u21 21) u85 85),Z2011,Z2011⟩,(R u121 Z2936 121),Z4139⟩⟩,⟨⟨⟨(R u68 Z175 68),(R (R Z4824 u8 8) u72 72),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1248 u72 72),Z6112,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2379 u102 102),(R (R Z7579 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3208⟩,⟨⟨Z640,(R Z5013 u36 36),Z640,Z640⟩,⟨Z1505,Z6890,Z1505,Z1505⟩,(R u52 Z2601 52),Z3385⟩,⟨⟨(R Z774 u111 111),(R Z5377 u36 36),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1651,Z7067,Z1651,Z1651⟩,Z2847,Z3754⟩,⟨⟨(R u68 Z1032 68),(R Z5770 u36 36),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u121 Z2102 121),Z7364,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2977 121),Z4658⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4857 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1348,Z6264,Z1348,Z1348⟩,⟨(R u47 (R u44 Z2440 44) 47),(R (R Z7621 u21 21) u85 85),(R u47 (R u44 Z2440 44) 47),(R u47 (R u44 Z2440 44) 47)⟩,Z3268⟩,⟨⟨(R u10 Z677 10),(R Z5078 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1529,Z6937,Z1529,Z1529⟩,(R u52 Z2660 52),Z3472⟩,⟨⟨Z815,Z5462,Z815,Z815⟩,⟨Z1765,(R (R Z7099 u21 21) u85 85),Z1765,Z1765⟩,(R u52 Z2870 52),Z3835⟩,⟨⟨Z1135,Z5824,Z1135,Z1135⟩,⟨(R (R Z2217 u108 108) u111 111),(R (R Z7411 u21 21) u85 85),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,(R u52 (R u44 Z3069 44) 52),(R (R Z4747 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4785 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1182,Z6030,Z1182,Z1182⟩,⟨(R u37 Z2285 37),Z7478,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4891 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),(R (R Z6416 u21 21) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2483 u108 108) u111 111),Z7770,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3293⟩,⟨⟨Z707,Z5139,Z707,Z707⟩,⟨(R u91 Z1580 91),Z6979,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2776 u38 38),Z3619⟩,⟨⟨Z916,Z5634,Z916,Z916⟩,⟨(R u101 Z1903 101),Z7161,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2906 u116 116),(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4810 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1219,Z6070,Z1219,Z1219⟩,⟨(R Z2354 u38 38),Z7538,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3194⟩,⟨⟨(R u91 Z550 91),Z4925,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1476,Z6570,Z1476,Z1476⟩,⟨(R u98 Z2573 98),Z7840,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3319⟩,⟨⟨(R u47 Z734 47),Z5175,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1626,Z7026,Z1626,Z1626⟩,Z2808,Z3699⟩,⟨⟨(R u91 Z977 91),Z5737,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7330 u21 21) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2941 121),(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R Z4834 u8 8) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1253 u72 72),Z6134,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u47 Z2388 47),(R (R Z7586 u21 21) u85 85),(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R u47 Z3219 47)⟩,⟨⟨Z648,Z5021,Z648,Z648⟩,⟨Z1509,Z6899,Z1509,Z1509⟩,Z2639,Z3415⟩,⟨⟨Z783,Z5403,Z783,Z783⟩,⟨Z1656,Z7074,Z1656,Z1656⟩,(R Z2857 u103 103),Z3795⟩,⟨⟨Z1107,(R Z5783 u36 36),Z1107,Z1107⟩,⟨Z2117,Z7371,Z2117,Z2117⟩,(R u121 Z2981 121),Z4710⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1358 u74 74),Z6294,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u47 Z2444 47),Z7654,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3272⟩,⟨⟨Z681,(R Z5092 u36 36),Z681,Z681⟩,⟨Z1539,Z6945,Z1539,Z1539⟩,(R u52 (R Z2670 u36 36) 52),Z3493⟩,⟨⟨(R Z825 u72 72),Z5481,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7106 u21 21) u85 85),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2874,Z3866⟩,⟨⟨Z1139,Z5839,Z1139,Z1139⟩,⟨(R u44 Z2224 44),(R (R Z7417 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z3100 u116 116),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4793 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1194,Z6040,Z1194,Z1194⟩,⟨(R u101 Z2311 101),(R (R Z7492 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3158⟩,⟨⟨(R u10 Z472 10),(R (R Z4899 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1422 91),(R (R Z6428 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2511,Z7784,Z2511,Z2511⟩,Z3303⟩,⟨⟨Z717,Z5145,Z717,Z717⟩,⟨(R u91 Z1590 91),Z6990,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2786,Z3645⟩,⟨⟨Z924,Z5656,Z924,Z924⟩,⟨(R u37 Z1961 37),Z7298,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2911 u116 116),(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4814 u8 8) u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1227 u8 8),Z6093,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2361,Z7545,Z2361,Z2361⟩,Z3198⟩,⟨⟨(R u91 Z558 91),Z4929,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1496,Z6624,Z1496,Z1496⟩,Z2585,Z3372⟩,⟨⟨Z753,Z5191,Z753,Z753⟩,⟨Z1640,Z7054,Z1640,Z1640⟩,Z2831,Z3743⟩,⟨⟨Z985,Z5750,Z985,Z985⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7335,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u121 Z2945 121),Z4354⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R Z4842 u8 8) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6164,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u47 Z2402 47),(R (R Z7602 u21 21) u85 85),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3252⟩,⟨⟨Z669,Z5029,Z669,Z669⟩,⟨Z1514,Z6920,Z1514,Z1514⟩,(R Z2645 u116 116),Z3441⟩,⟨⟨(R Z798 u8 8),Z5409,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7082 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2861,Z3811⟩,⟨⟨Z1111,Z5792,Z1111,Z1111⟩,⟨(R u98 Z2160 98),Z7386,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨Z320,(R (R Z4872 u8 8) u72 72),Z320,Z320⟩,⟨(R u91 Z1380 91),Z6316,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2448 44),Z7664,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3276⟩,⟨⟨Z685,Z5100,Z685,Z685⟩,⟨Z1546,Z6951,Z1546,Z1546⟩,(R u37 Z2703 37),Z3545⟩,⟨⟨(R u65 Z866 65),Z5494,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7115,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u52 Z2878 52),Z3875⟩,⟨⟨(R Z1143 u85 85),Z5848,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2230 44),Z7425,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3105,(R (R Z4763 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4800 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1198 u85 85),(R (R Z6049 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2329,(R (R Z7499 u21 21) u85 85),Z2329,Z2329⟩,Z3173⟩,⟨⟨(R u10 Z484 10),(R (R Z4903 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1426 91),(R (R Z6442 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),Z7795,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3310⟩,⟨⟨(R Z722 u74 74),(R Z5154 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1597 91),Z7007,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2797,Z3661⟩,⟨⟨(R Z933 u66 66),(R Z5710 u36 36),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1971 37),Z7312,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2932 121),(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4820 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1238,Z6098,Z1238,Z1238⟩,⟨Z2371,(R (R Z7572 u21 21) u85 85),Z2371,Z2371⟩,Z3204⟩,⟨⟨(R u68 Z596 68),Z4962,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1501,Z6885,Z1501,Z1501⟩,Z2594,Z3378⟩,⟨⟨Z764,Z5303,Z764,Z764⟩,⟨Z1644,Z7059,Z1644,Z1644⟩,Z2837,Z3749⟩,⟨⟨(R u68 Z1018 68),(R Z5764 u36 36),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z2086,Z7344,Z2086,Z2086⟩,(R u121 Z2973 121),Z4546⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4851 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6248,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u47 (R u44 Z2436 44) 47),(R (R Z7609 u21 21) u85 85),(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,(R Z3263 u111 111)⟩,⟨⟨Z673,Z5039,Z673,Z673⟩,⟨Z1520,Z6926,Z1520,Z1520⟩,(R u52 Z2652 52),Z3449⟩,⟨⟨Z804,Z5441,Z804,Z804⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z7089,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,(R u52 Z2865 52),Z3823⟩,⟨⟨Z1115,Z5799,Z1115,Z1115⟩,⟨(R u44 Z2172 44),(R (R Z7398 u21 21) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨Z326,(R (R Z4879 u8 8) u72 72),Z326,Z326⟩,⟨(R u91 Z1384 91),(R (R Z6352 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2452 44),Z7685,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3280⟩,⟨⟨(R u10 Z689 10),Z5119,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1550,(R (R Z6963 u21 21) u85 85),Z1550,Z1550⟩,(R u101 Z2732 101),Z3575⟩,⟨⟨Z896,Z5577,Z896,Z896⟩,⟨(R u98 (R u68 Z1857 68) 98),Z7137,(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,Z2889,Z3888⟩,⟨⟨Z1148,Z5853,Z1148,Z1148⟩,⟨(R u44 Z2239 44),Z7458,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3117 57),(R (R Z4769 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4777 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1174 u21 21),Z5870,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7466,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z406,(R (R Z4887 u8 8) u72 72),Z406,Z406⟩,⟨(R u91 Z1390 91),(R (R Z6404 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2477,Z7704,Z2477,Z2477⟩,Z3288⟩,⟨⟨Z701,Z5125,Z701,Z701⟩,⟨(R u27 Z1570 27),Z6973,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2753,Z3613⟩,⟨⟨Z909,Z5606,Z909,Z909⟩,⟨(R (R u37 Z1888 37) u38 38),Z7146,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2900,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4807 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1206,Z6056,Z1206,Z1206⟩,⟨(R Z2350 u38 38),Z7533,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3187⟩,⟨⟨(R u91 Z544 91),Z4916,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1446,Z6462,Z1446,Z1446⟩,⟨(R u52 Z2542 52),Z7815,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3315⟩,⟨⟨(R u47 Z728 47),Z5172,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1621,Z7015,Z1621,Z1621⟩,(R Z2805 u102 102),Z3692⟩,⟨⟨(R u91 Z970 91),Z5734,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z7324 u21 21) u85 85),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2937 121),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4826 u8 8) u72 72),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R Z1250 u72 72),(R (R Z6118 u21 21) u85 85),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2380 u102 102),(R (R Z7580 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3209⟩,⟨⟨Z643,(R Z5014 u36 36),Z643,Z643⟩,⟨Z1506,Z6892,Z1506,Z1506⟩,(R u52 Z2604 52),Z3386⟩,⟨⟨(R Z775 u111 111),(R Z5378 u36 36),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1652,(R (R Z7069 u21 21) u85 85),Z1652,Z1652⟩,(R Z2853 u103 103),Z3756⟩,⟨⟨(R Z1037 u116 116),(R Z5771 u36 36),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u121 Z2106 121),Z7367,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121),Z4662⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4858 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1354 u74 74),Z6270,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u47 (R u44 Z2441 44) 47),(R (R Z7630 u21 21) u85 85),(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,Z3269⟩,⟨⟨(R u10 Z678 10),Z5089,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1530,Z6938,Z1530,Z1530⟩,(R u52 Z2662 52),Z3475⟩,⟨⟨Z816,(R Z5468 u36 36),Z816,Z816⟩,⟨(R Z1786 u36 36),(R (R Z7101 u21 21) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u52 Z2871 52),Z3841⟩,⟨⟨Z1136,Z5828,Z1136,Z1136⟩,⟨(R (R Z2219 u108 108) u111 111),(R (R Z7412 u21 21) u85 85),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R u52 (R u44 Z3072 44) 52),(R (R Z4748 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4788 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1183,Z6031,Z1183,Z1183⟩,⟨(R u47 (R u37 Z2291 37) 47),Z7486,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4894 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),(R (R Z6418 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2484 u108 108) u111 111),Z7773,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3295⟩,⟨⟨Z711,Z5141,Z711,Z711⟩,⟨(R u91 Z1584 91),Z6980,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2777 u38 38),Z3620⟩,⟨⟨Z918,Z5636,Z918,Z918⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z7170,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,(R Z2907 u116 116),(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4811 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1224 u8 8),Z6072,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2355 u38 38),Z7540,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3195⟩,⟨⟨(R u91 Z554 91),Z4926,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1483,Z6572,Z1483,Z1483⟩,⟨Z2574,Z7842,Z2574,Z2574⟩,Z3326⟩,⟨⟨(R u47 Z739 47),Z5181,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1628,Z7034,Z1628,Z1628⟩,Z2817,Z3727⟩,⟨⟨(R u91 Z979 91),Z5747,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7331 u21 21) u85 85),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2942 121),Z4226⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R Z4835 u8 8) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6136,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 Z2389 47),(R (R Z7587 u21 21) u85 85),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3233⟩,⟨⟨Z665,Z5022,Z665,Z665⟩,⟨Z1511,Z6900,Z1511,Z1511⟩,(R Z2641 u116 116),Z3417⟩,⟨⟨Z784,Z5404,Z784,Z784⟩,⟨Z1657,Z7076,Z1657,Z1657⟩,(R Z2858 u103 103),Z3799⟩,⟨⟨Z1108,(R Z5785 u36 36),Z1108,Z1108⟩,⟨(R u44 (R u10 Z2121 10) 44),Z7374,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u121 Z2982 121),Z4714⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z4864 u8 8) u36 36) u72 72),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u27 Z1377 27),(R (R Z6298 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u47 Z2445 47),Z7657,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3273⟩,⟨⟨(R u10 Z682 10),Z5093,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1540,(R (R Z6946 u21 21) u85 85),Z1540,Z1540⟩,(R u52 (R Z2672 u36 36) 52),Z3495⟩,⟨⟨(R Z827 u72 72),Z5484,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7109,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2875,Z3868⟩,⟨⟨Z1140,Z5841,Z1140,Z1140⟩,⟨(R u44 Z2226 44),(R (R Z7420 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3101 u108 108),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4794 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1195 u85 85),Z6042,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z7493 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3166⟩,⟨⟨(R u10 Z480 10),(R (R Z4900 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1423 91),(R (R Z6438 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2516 121),Z7785,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3304⟩,⟨⟨(R Z718 u74 74),(R Z5149 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1591 91),Z7001,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2790,Z3647⟩,⟨⟨Z927,Z5661,Z927,Z927⟩,⟨(R u37 Z1962 37),Z7301,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2929 57),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4815 u8 8) u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1228,Z6094,Z1228,Z1228⟩,⟨Z2362,(R (R Z7567 u21 21) u85 85),Z2362,Z2362⟩,Z3199⟩,⟨⟨Z565,Z4930,Z565,Z565⟩,⟨(R Z1498 u85 85),Z6628,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u98 Z2586 98),Z3373⟩,⟨⟨Z755,(R Z5269 u36 36),Z755,Z755⟩,⟨Z1641,(R (R Z7055 u21 21) u85 85),Z1641,Z1641⟩,Z2833,Z3745⟩,⟨⟨Z989,Z5751,Z989,Z989⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7337,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u57 Z2947 57),Z4526⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4845 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6166,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u47 Z2403 47),(R (R Z7603 u21 21) u85 85),(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R Z3258 u111 111)⟩,⟨⟨Z670,Z5032,Z670,Z670⟩,⟨Z1515,Z6921,Z1515,Z1515⟩,(R u52 Z2648 52),Z3443⟩,⟨⟨(R Z799 u8 8),Z5412,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7083,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2862,Z3814⟩,⟨⟨Z1112,Z5793,Z1112,Z1112⟩,⟨(R (R Z2166 u74 74) u108 108),Z7395,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4873 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1381 91),Z6318,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2449,Z7665,Z2449,Z2449⟩,Z3277⟩,⟨⟨Z686,Z5115,Z686,Z686⟩,⟨Z1547,(R (R Z6959 u21 21) u85 85),Z1547,Z1547⟩,(R u37 Z2708 37),Z3546⟩,⟨⟨(R Z878 u85 85),Z5496,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u98 Z1845 98),Z7119,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2879,Z3881⟩,⟨⟨(R Z1144 u85 85),Z5849,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2233 44),Z7426,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z3106 57),(R (R Z4765 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4802 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1199,(R (R Z6050 u21 21) u85 85),Z1199,Z1199⟩,⟨Z2341,Z7503,Z2341,Z2341⟩,Z3174⟩,⟨⟨(R u10 Z485 10),Z4904,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1427 91),(R (R Z6444 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),Z7796,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3311⟩,⟨⟨(R Z723 u74 74),Z5159,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1598 91),Z7008,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2800 u102 102),Z3663⟩,⟨⟨(R Z934 u66 66),(R Z5713 u36 36),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z7317,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2933 121),Z4094⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4821 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1240,Z6106,Z1240,Z1240⟩,⟨Z2374,(R (R Z7575 u21 21) u85 85),Z2374,Z2374⟩,Z3205⟩,⟨⟨(R u68 Z608 68),Z4963,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1502,Z6886,Z1502,Z1502⟩,(R u52 Z2595 52),Z3380⟩,⟨⟨Z771,Z5321,Z771,Z771⟩,⟨Z1646,Z7060,Z1646,Z1646⟩,Z2839,Z3750⟩,⟨⟨(R u68 Z1021 68),(R Z5765 u36 36),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u121 Z2093 121),Z7347,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121),Z4550⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4852 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,Z6250,Z1307,Z1307⟩,⟨(R u47 Z2437 47),(R (R Z7610 u21 21) u85 85),(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3264⟩,⟨⟨Z674,Z5043,Z674,Z674⟩,⟨Z1526,Z6930,Z1526,Z1526⟩,(R u52 Z2654 52),Z3469⟩,⟨⟨Z806,Z5443,Z806,Z806⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R Z7095 u21 21) u85 85),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,(R u52 Z2866 52),Z3824⟩,⟨⟨Z1132,Z5805,Z1132,Z1132⟩,⟨(R u47 (R u44 Z2175 44) 47),Z7399,(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4880 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1385 91),Z6368,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2453 44),Z7697,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3281⟩,⟨⟨(R u10 Z690 10),Z5121,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1551,(R (R Z6965 u21 21) u85 85),Z1551,Z1551⟩,(R u101 Z2734 101),Z3589⟩,⟨⟨Z904,Z5587,Z904,Z904⟩,⟨(R u37 Z1879 37),Z7139,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2893,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z1154,Z5854,Z1154,Z1154⟩,⟨(R u44 Z2242 44),Z7459,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3118 57),(R (R Z4770 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4780 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1180,Z5871,Z1180,Z1180⟩,⟨Z2276,Z7467,Z2276,Z2276⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4888 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1391 91),(R (R Z6406 u21 21) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2481,Z7720,Z2481,Z2481⟩,Z3291⟩,⟨⟨Z705,Z5127,Z705,Z705⟩,⟨(R u27 Z1571 27),Z6974,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2771,Z3615⟩,⟨⟨Z910,Z5627,Z910,Z910⟩,⟨(R u101 Z1901 101),Z7151,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2901,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4808 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1208,Z6066,Z1208,Z1208⟩,⟨(R Z2351 u38 38),Z7536,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3188⟩,⟨⟨(R u91 Z546 91),Z4922,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1447,Z6464,Z1447,Z1447⟩,⟨(R u52 Z2552 52),Z7816,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3316⟩,⟨⟨Z732,Z5173,Z732,Z732⟩,⟨Z1622,Z7024,Z1622,Z1622⟩,Z2806,Z3694⟩,⟨⟨(R u91 Z971 91),Z5735,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7326 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2939 121),Z4178⟩⟩,⟨⟨⟨(R u68 Z177 68),(R (R Z4827 u8 8) u72 72),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R Z1251 u72 72),(R (R Z6120 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2381 u102 102),(R (R Z7582 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3210⟩,⟨⟨Z645,(R Z5016 u36 36),Z645,Z645⟩,⟨Z1507,Z6893,Z1507,Z1507⟩,Z2632,Z3390⟩,⟨⟨(R Z776 u111 111),(R Z5379 u36 36),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1653,Z7071,Z1653,Z1653⟩,(R Z2855 u103 103),Z3757⟩,⟨⟨Z1095,(R Z5779 u36 36),Z1095,Z1095⟩,⟨(R u121 Z2109 121),Z7368,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2979 121),Z4666⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z4860 u8 8) u36 36) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1356 u74 74),Z6282,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u47 (R u44 Z2442 44) 47),(R (R Z7631 u21 21) u85 85),(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,Z3270⟩,⟨⟨Z679,Z5090,Z679,Z679⟩,⟨Z1534,Z6940,Z1534,Z1534⟩,(R u52 Z2665 52),Z3489⟩,⟨⟨Z819,(R Z5469 u36 36),Z819,Z819⟩,⟨(R Z1787 u36 36),(R (R Z7104 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u52 Z2872 52),Z3854⟩,⟨⟨Z1137,Z5832,Z1137,Z1137⟩,⟨(R Z2220 u108 108),(R (R Z7414 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3091,(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1184,Z6032,Z1184,Z1184⟩,⟨(R u101 Z2307 101),Z7488,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4895 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1404 27),(R (R Z6420 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2486 u108 108) u111 111),Z7774,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3299⟩,⟨⟨Z712,Z5143,Z712,Z712⟩,⟨(R u91 Z1585 91),Z6983,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2778 u38 38),Z3642⟩,⟨⟨Z920,Z5643,Z920,Z920⟩,⟨(R u37 Z1959 37),Z7172,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2908 u116 116),(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4812 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1225 u8 8),Z6078,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2356,Z7543,Z2356,Z2356⟩,Z3196⟩,⟨⟨(R u91 Z555 91),(R Z4927 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1494 u85 85),Z6618,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u98 Z2577 98),Z7852,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3339⟩,⟨⟨Z751,Z5183,Z751,Z751⟩,⟨Z1629,Z7035,Z1629,Z1629⟩,Z2827,Z3729⟩,⟨⟨(R u91 Z980 91),Z5748,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7332,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2943 121),Z4242⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R Z4836 u8 8) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6146,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u47 Z2392 47),(R (R Z7597 u21 21) u85 85),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3239⟩,⟨⟨Z666,Z5025,Z666,Z666⟩,⟨Z1512,Z6917,Z1512,Z1512⟩,(R Z2642 u116 116),Z3418⟩,⟨⟨Z787,Z5405,Z787,Z787⟩,⟨Z1658,Z7079,Z1658,Z1658⟩,Z2859,Z3803⟩,⟨⟨Z1109,(R Z5786 u36 36),Z1109,Z1109⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7375,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z2998,Z4722⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨(R u91 Z1378 91),(R (R Z6300 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2446 44),Z7658,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3274⟩,⟨⟨(R u10 Z683 10),Z5094,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1543,Z6948,Z1543,Z1543⟩,(R u52 (R Z2673 u36 36) 52),Z3539⟩,⟨⟨(R Z829 u72 72),Z5490,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7110,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u52 Z2876 52),Z3873⟩,⟨⟨Z1141,Z5843,Z1141,Z1141⟩,⟨(R u44 Z2227 44),(R (R Z7421 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R (R Z3102 u108 108) u116 116),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4795 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1196 u85 85),Z6044,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2322 101),(R (R Z7495 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3168⟩,⟨⟨(R u10 Z481 10),(R (R Z4901 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1424 91),(R (R Z6440 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2519 121),Z7786,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3305⟩,⟨⟨(R Z719 u74 74),(R Z5150 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1592 91),Z7003,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2792,Z3649⟩,⟨⟨(R Z930 u66 66),Z5691,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z7307 u21 21) u85 85),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u121 Z2930 121),Z4054⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1231,Z6095,Z1231,Z1231⟩,⟨Z2367,(R (R Z7569 u21 21) u85 85),Z2367,Z2367⟩,Z3200⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4934,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1499 u85 85),Z6662,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u98 Z2587 98),Z3375⟩,⟨⟨Z758,(R Z5270 u36 36),Z758,Z758⟩,⟨Z1642,Z7056,Z1642,Z1642⟩,Z2834,Z3746⟩,⟨⟨(R u52 Z1002 52),(R Z5761 u36 36),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7340,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u57 Z2950 57),Z4538⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4847 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6238,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u47 Z2404 47),(R (R Z7604 u21 21) u85 85),(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R Z3260 u111 111)⟩,⟨⟨Z671,Z5033,Z671,Z671⟩,⟨Z1517,Z6923,Z1517,Z1517⟩,(R u52 Z2649 52),Z3445⟩,⟨⟨(R Z801 u8 8),Z5431,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u98 Z1752 98),Z7086,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2863,Z3816⟩,⟨⟨Z1113,Z5796,Z1113,Z1113⟩,⟨Z2170,Z7396,Z2170,Z2170⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4876 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1382 91),Z6320,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2450,Z7675,Z2450,Z2450⟩,Z3278⟩,⟨⟨Z687,Z5116,Z687,Z687⟩,⟨Z1548,(R (R Z6960 u21 21) u85 85),Z1548,Z1548⟩,(R Z2722 u21 21),Z3550⟩,⟨⟨Z883,Z5503,Z883,Z883⟩,⟨(R u98 (R u68 Z1848 68) 98),Z7122,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,Z2887,Z3882⟩,⟨⟨(R Z1145 u85 85),Z5850,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2235 44),Z7435,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3112 57),(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1200 u85 85),(R (R Z6052 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2342,Z7504,Z2342,Z2342⟩,Z3175⟩,⟨⟨(R u27 Z518 27),Z4906,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),(R (R Z6446 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2532 121),Z7805,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3312⟩,⟨⟨Z724,Z5165,Z724,Z724⟩,⟨Z1606,Z7010,Z1606,Z1606⟩,(R Z2802 u102 102),Z3689⟩,⟨⟨(R Z935 u66 66),(R Z5714 u36 36),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z7320 u21 21) u85 85),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z2934 121),Z4106⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4822 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,Z6108,Z1242,Z1242⟩,⟨(R Z2376 u102 102),(R (R Z7576 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3206⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4964,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1503,(R (R Z6888 u21 21) u85 85),Z1503,Z1503⟩,(R u52 Z2597 52),Z3382⟩,⟨⟨(R Z772 u111 111),Z5323,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1647,Z7062,Z1647,Z1647⟩,Z2841,Z3752⟩,⟨⟨(R u68 Z1027 68),(R Z5767 u36 36),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u121 Z2096 121),Z7351,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2975 121),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4855 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u10 Z1324 10),Z6252,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u47 Z2438 47),(R (R Z7611 u21 21) u85 85),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3265⟩,⟨⟨Z675,(R Z5063 u36 36),Z675,Z675⟩,⟨Z1527,(R (R Z6933 u21 21) u85 85),Z1527,Z1527⟩,(R u52 Z2656 52),Z3470⟩,⟨⟨Z807,Z5452,Z807,Z807⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z7096 u21 21) u85 85),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2868,Z3830⟩,⟨⟨Z1133,Z5819,Z1133,Z1133⟩,⟨(R u47 (R u44 Z2177 44) 47),Z7402,(R u47 (R u44 Z2177 44) 47),(R u47 (R u44 Z2177 44) 47)⟩,(R u121 (R u91 Z3041 91) 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4884 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1387 91),Z6370,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2454 44),Z7699,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3282⟩,⟨⟨Z691,Z5122,Z691,Z691⟩,⟨Z1552,(R (R Z6968 u21 21) u85 85),Z1552,Z1552⟩,(R u101 Z2738 101),Z3591⟩,⟨⟨Z905,Z5591,Z905,Z905⟩,⟨(R u37 Z1880 37),Z7142,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2894,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z1158,Z5857,Z1158,Z1158⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7460,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z3132 121),(R (R Z4771 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23896 ok23896)
