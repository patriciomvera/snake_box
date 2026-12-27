import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 806229004821676040) (lf 57727112224777) (lf 57727112224777)) (node (lf 15034097868) (lf 8191345238716696985614) (lf 15034097868) (lf 15034097868)) (lf 8389599349)) (node (node (lf 1171471) (lf 123156980039726) (lf 1171471) (lf 1171471)) (node (lf 1369129474180087848) (lf 1112510067527876678) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12839492374438441861148) (lf 990906277968969808) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224719069)) (node (node (lf 102814874558611) (lf 6420178592157042720796) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227824150620029082) (lf 130851011411976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345375905) (lf 130855843250256) (lf 141302345375905) (lf 141302345375905)) (lf 3318163)) (node (node (lf 123705863954589) (lf 138549740404776) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362575929) (lf 7674737324360576057356) (lf 4362575929) (lf 4362575929)) (lf 16712016041) (lf 3195197))) (node (node (node (lf 73733) (lf 92369177608216) (lf 73733) (lf 73733)) (node (lf 1342130966160048162) (lf 936847138179645452) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1761367) (lf 122056126218266) (lf 1761367) (lf 1761367)) (lf 9298276040562678857908)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 6936606350433440595976) (lf 134702859460773) (lf 134702859460773)) (node (lf 9298154428528259072156) (lf 103365099356196) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 115457138711704186634747966)) (node (node (lf 51131384569883) (lf 9371720694350722990108) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221912093) (lf 9445777875628221857800) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162520101) (lf 8117504250012521594950) (lf 59930162520101) (lf 59930162520101)) (lf 3211535)) (node (node (lf 319523) (lf 9150593961442522431532) (lf 319523) (lf 319523)) (node (lf 1468229559387799623) (lf 9445723834631716569100) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1639378441399517228) (lf 3293515))) (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (node (lf 7315234853) (lf 2023584) (lf 7315234853) (lf 7315234853)) (node (lf 6510256153) (lf 8191345245313766752282) (lf 6510256153) (lf 6510256153)) (lf 9445854497302812360888)) (node (node (lf 10268893331) (lf 125359358771296) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 6936669400828223897608) (lf 1564823) (lf 1564823)) (node (lf 123710025195679) (lf 8707800041680603316260) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841377)) (node (node (lf 846764701413228684) (lf 9371954881531346681884) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139101174472885) (lf 8117261023746805940236) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008067021611172) (lf 8781641085360360095824) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3490077)) (node (node (lf 125906229436579) (lf 9150539925943575281722) (lf 125906229436579) (lf 125906229436579)) (node (lf 876623) (lf 891800696679612430) (lf 876623) (lf 876623)) (lf 69826438324327) (lf 3293533))) (node (node (node (lf 1188972293469052932) (lf 1376296) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 16577593424) (lf 1433647) (lf 1433647)) (node (lf 14832853147) (lf 1044938478381236284) (lf 14832853147) (lf 14832853147)) (lf 9372081034554964132026)) (node (node (lf 101715631349897) (lf 7822176175558769311768) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 1153009474664923144) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 8707755018878469062716) (lf 6510338129) (lf 6510338129)) (lf 141304358969537)) (node (node (lf 122606352326807) (lf 9150359772062875484200) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 8191093036038052151308) (lf 8523358271) (lf 8523358271)) (lf 9076870068535266164902) (lf 3211569)) (node (node (lf 2751782947) (lf 138552693194836) (lf 2751782947) (lf 2751782947)) (node (lf 7449747535) (lf 120955809267726) (lf 7449747535) (lf 7449747535)) (lf 2023669) (lf 3195245)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 128104447402149) (lf 16577003528) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295916691) (lf 891800697484918810) (lf 14295916691) (lf 14295916691)) (lf 8389566517)) (node (node (lf 1216014783430770703) (lf 116560312827956) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 167130062749736) (lf 1112519963132674118) (lf 167130062749736) (lf 167130062749736)) (node (lf 139103322218715) (lf 1071971071261786192) (lf 139103322218715) (lf 139103322218715)) (lf 141304224522429)) (node (node (lf 120409073901723) (lf 8412471988117571960860) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026805) (lf 8191246156226359771144) (lf 35738222026805) (lf 35738222026805)) (node (lf 9445746397716005126304) (lf 129757136912476) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178761)) (node (node (lf 106113677893785) (lf 7084360466799689891884) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 8781541968785162420236) (lf 141300197744801) (lf 141300197744801)) (lf 893035) (lf 3350935))) (node (node (node (lf 303109) (lf 123155503644696) (lf 303109) (lf 303109)) (node (lf 368677) (lf 1112519959240359948) (lf 368677) (lf 368677)) (node (lf 122609976533143) (lf 140747824168986) (lf 122609976533143) (lf 122609976533143)) (lf 2040055)) (node (node (lf 3557007385) (lf 139650862661696) (lf 3557007385) (lf 3557007385)) (node (lf 1098979476296319140) (lf 8190984947447971807240) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690001951) (lf 114360215797796) (lf 53332690001951) (lf 53332690001951)) (lf 141304358887615)) (node (node (lf 51131384569869) (lf 7084360458003596869660) (lf 51131384569869) (lf 51131384569869)) (node (lf 95507501207548606221221916) (lf 7305550241306580729868) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13134604255219359170596) (lf 9445669823322025230406) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3326223)) (node (node (lf 15235080355) (lf 105564793733166) (lf 15235080355) (lf 15235080355)) (node (lf 15503777927) (lf 9445732841830971326476) (lf 15503777927) (lf 15503777927)) (lf 139104127639725) (lf 3244369))) (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 16577232932) (lf 33538124849165) (lf 33538124849165)) (node (lf 1549291054145634328) (lf 8707863086577828479002) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8523849851)) (node (node (lf 10671546515) (lf 138553498501216) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 8559982879317617229832) (lf 2023575) (lf 2023575)) (node (lf 140202699612375) (lf 9445795905419894161444) (lf 140202699612375) (lf 140202699612375)) (lf 70927023611969)) (node (node (lf 990895282651873420) (lf 126454307012636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103915996946589) (lf 846764700271607820) (lf 103915996946589) (lf 103915996946589)) (node (lf 108203214782563847118798886) (lf 8781650092559614853200) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227941)) (node (node (lf 125906229469349) (lf 8265105220901695832128) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925325) (lf 1044923084010487822) (lf 1925325) (lf 1925325)) (lf 13503584176538449985582) (lf 3244383))) (node (node (node (lf 756688309476966532) (lf 98967589650476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449468943) (lf 14899142750) (lf 7449468943) (lf 7449468943)) (node (lf 14698569883) (lf 14765260892) (lf 14698569883) (lf 14698569883)) (lf 70926889492541)) (node (node (lf 828750302635278472) (lf 6420241640352802766872) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9150449853405299277976) (lf 8117306057544056471560) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838173) (lf 8781641074365243818044) (lf 8657838173) (lf 8657838173)) (lf 141304224555201)) (node (node (lf 87421577519247) (lf 8265006128515753967656) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 8117414146134136815628) (lf 12953575599) (lf 12953575599)) (lf 57731273498665) (lf 3375413)) (node (node (lf 11745435815) (lf 139652339056726) (lf 11745435815) (lf 11745435815)) (node (lf 5302181903) (lf 130851414065166) (lf 5302181903) (lf 5302181903)) (lf 2007219) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 1153019920025387016) (lf 128104447385737) (lf 128104447385737)) (node (lf 981902380739747986) (lf 90170288537626) (lf 981902380739747986) (lf 981902380739747986)) (lf 16712114389)) (node (node (lf 11678113926) (lf 105565599039546) (lf 11678113926) (lf 11678113926)) (node (lf 1532083) (lf 1062963873282097232) (lf 1532083) (lf 1532083)) (node (lf 139103322218701) (lf 1062970469076795484) (lf 139103322218701) (lf 139103322218701)) (lf 139104127525053)) (node (node (lf 981886983818403986) (lf 6420241642551826022428) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504365) (lf 8117504215927661133832) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 129757271130206) (lf 15504023779) (lf 15504023779)) (lf 3326217)) (node (node (lf 864779649745649816) (lf 8264979109117012951084) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695649) (lf 8560226075896518934540) (lf 141300197695649) (lf 141300197695649)) (lf 15906726115) (lf 3227975))) (node (node (node (lf 90169349832837) (lf 95667980976156) (lf 90169349832837) (lf 90169349832837)) (node (lf 4094009381) (lf 12013748250) (lf 4094009381) (lf 4094009381)) (node (lf 1108007568553853078) (lf 8781541976481743814682) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2039929)) (node (node (lf 10182836931263069306884) (lf 136353669906516) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564857) (lf 9445363544462503018504) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 129753378816036) (lf 69825364418591) (lf 69825364418591)) (lf 140203773386943)) (node (node (lf 121506840682651) (lf 102265050841116) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187765) (lf 8559928838321111941132) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081112293) (lf 9445723866517553774662) (lf 134706081112293) (lf 134706081112293)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 139649654702126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15637995657) (lf 720660612304289806) (lf 15637995657) (lf 15637995657)) (lf 139104127393965) (lf 3342675))) (node (node (node (lf 13355835527) (lf 139648580960286) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 1112503468176310308) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241869907) (lf 11007164452) (lf 6241869907) (lf 6241869907)) (lf 16980599019)) (node (node (lf 14429642887) (lf 1884262) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 10738532360) (lf 3825541145) (lf 3825541145)) (node (lf 1008928926708973726) (lf 122058407919676) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926620958785)) (node (node (lf 52228882915343) (lf 7822176178857304195102) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 990879888347725836) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108608643271) (lf 9445795929609149972560) (lf 128108608643271) (lf 128108608643271)) (lf 3408169)) (node (node (lf 125905692565637) (lf 138551351017536) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906513101) (lf 90169483231246) (lf 15906513101) (lf 15906513101)) (lf 140203773485231) (lf 3375461))) (node (node (node (lf 147337511141389) (lf 123156845821996) (lf 147337511141389) (lf 147337511141389)) (node (lf 104465350049934) (lf 15839158380) (lf 104465350049934) (lf 104465350049934)) (node (lf 68725987057755) (lf 15973220462) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658419772)) (node (node (lf 10404224882845128286226) (lf 7896161310237346398232) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8254873627) (lf 8117414143935113560072) (lf 8254873627) (lf 8254873627)) (node (lf 141302345490653) (lf 127556637229126) (lf 141302345490653) (lf 141302345490653)) (lf 9482770506747171569856)) (node (node (lf 122608365592719) (lf 8412670153098246389800) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 108861046964236) (lf 12819325087) (lf 12819325087)) (lf 1621361843598295080) (lf 3408183)) (node (node (lf 15503515811) (lf 139653010145376) (lf 15503515811) (lf 15503515811)) (node (lf 1712209) (lf 8707754993589701623822) (lf 1712209) (lf 1712209)) (lf 2056419) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3211649) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 9396215820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14765695186) (lf 8117414153830718210074) (lf 14765695186) (lf 14765695186)) (lf 16980549813)) (node (node (lf 188435) (lf 136351925076026) (lf 188435) (lf 188435)) (node (lf 4094074917) (lf 1153057309192093790) (lf 4094074917) (lf 4094074917)) (node (lf 9298167940976811344076) (lf 1153043561135997022) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513899808129212)) (node (node (lf 4093878299) (lf 7822194192156302082076) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860061) (lf 9445669789237164769288) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772442787) (lf 140753058660456) (lf 15772442787) (lf 15772442787)) (lf 3260685)) (node (node (lf 1008911880453079192) (lf 8265096202707324796972) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231151776) (lf 8191345237617185357836) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1126030764565946594) (lf 3162443))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (node (lf 7315365933) (lf 1112511164086730778) (lf 7315365933) (lf 7315365933)) (node (lf 8120967255) (lf 8560226083593100328986) (lf 8120967255) (lf 8120967255)) (lf 141303956283577)) (node (node (lf 10182981059645553180676) (lf 125358687682646) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564851) (lf 8190993954647226564616) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664121374) (lf 8117459195324550135844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881518900173848766)) (node (node (lf 103914654638221) (lf 7896161312436369653788) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399599773) (lf 6936669403027247153164) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008067021611234) (lf 8781713137456840015942) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3244315)) (node (node (lf 95119098552483) (lf 8265006135112823734324) (lf 95119098552483) (lf 95119098552483)) (node (lf 127557309087880) (lf 7674539167076483022862) (lf 127557309087880) (lf 127557309087880)) (lf 1135037413930401964) (lf 3178845))) (node (node (node (lf 9740061028098481635332) (lf 105564391079976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129754989961380) (lf 16577511494) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376087579) (lf 12617777212) (lf 6376087579) (lf 6376087579)) (lf 17114816731)) (node (node (lf 1677910025) (lf 138555109113976) (lf 1677910025) (lf 1677910025)) (node (lf 12416622745) (lf 999887087334047752) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 140750105870396) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 88521357615247) (lf 8412724190796216795166) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298010295745849426076) (lf 1153009474933358604) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407143297191) (lf 9445804943405474496604) (lf 131407143297191) (lf 131407143297191)) (lf 3260715)) (node (node (lf 8412490009117514285188) (lf 123159530176596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906480269) (lf 7305757407988951777294) (lf 15906480269) (lf 15906480269)) (lf 139654017663150) (lf 3539303))) (node (node (node (lf 112160656171140) (lf 136350985551916) (lf 112160656171140) (lf 112160656171140)) (node (lf 1071961176664227982) (lf 16577839214) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057693) (lf 999907979665588294) (lf 68725987057693) (lf 68725987057693)) (lf 139105067180253)) (node (node (lf 10404369013426501148690) (lf 9150548914451132366872) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 138001394393243) (lf 120955406614536) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490593) (lf 120960238452816) (lf 141302345490593) (lf 141302345490593)) (lf 3162371)) (node (node (lf 8191210140627843072142) (lf 125355600674856) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 127552744914956) (lf 17114325151) (lf 17114325151)) (lf 16712016103) (lf 3440955)) (node (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (node (lf 184724396580942) (lf 8191291195521168441358) (lf 184724396580942) (lf 184724396580942)) (lf 1859763) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 7046766601) (lf 846775145363636232) (lf 7046766601) (lf 7046766601)) (node (lf 12470404365078758055954) (lf 8560280120191559106574) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 8121131109)) (node (node (lf 1215997190170861574) (lf 1425454) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369129474180087848) (lf 1062958375723958342) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12839492372788973043740) (lf 999913477223727184) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224719037)) (node (node (lf 120407060603027) (lf 9297870667660967264284) (lf 120407060603027) (lf 120407060603027)) (node (lf 1126003273486450842) (lf 140746616209416) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564942032) (lf 140751448047696) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326211)) (node (node (lf 106113677910169) (lf 139649252048936) (lf 106113677910169) (lf 106113677910169)) (node (lf 8657575997) (lf 8117459182130410602508) (lf 8657575997) (lf 8657575997)) (lf 1117020816129425576) (lf 3277117))) (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966965370924) (lf 1112503466565697548) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6376054855) (lf 127553684439066) (lf 6376054855) (lf 6376054855)) (lf 991351)) (node (node (lf 14161240211) (lf 1572928) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571364) (lf 76974940848136) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9298167940976408625308) (lf 7305757420083579682852) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 115457138711704186634616894)) (node (node (lf 4093878285) (lf 7822203199355556839452) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311917) (lf 720654015100207116) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930430971941) (lf 8191291226307494019142) (lf 59930430971941) (lf 59930430971941)) (lf 3244303)) (node (node (lf 811043) (lf 125355869110316) (lf 811043) (lf 811043)) (node (lf 1468220762757849094) (lf 8560289126291302236172) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1639378441399468076) (lf 3342667))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (node (lf 4094009357) (lf 114359947362355) (lf 4094009357) (lf 4094009357)) (node (lf 8120868889) (lf 8560280126788628873242) (lf 8120868889) (lf 8120868889)) (lf 1153058410315284664)) (node (node (lf 10671562903) (lf 126458870415456) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 84671522357256) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 8781587017975575740452) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841345)) (node (node (lf 990879889489084556) (lf 8486529180390187106332) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557073053) (lf 8191048000041778364428) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 9445723872015111913552) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 99517413531813) (lf 123157785346106) (lf 99517413531813) (lf 99517413531813)) (node (lf 876635) (lf 936836692953399310) (lf 876635) (lf 876635)) (lf 13503584176538450182222) (lf 3342685))) (node (node (node (lf 10268778631) (lf 136350717116456) (lf 10268778631) (lf 10268778631)) (node (lf 516143) (lf 14765416540) (lf 516143) (lf 516143)) (node (lf 14967070931) (lf 1071960076145508412) (lf 14967070931) (lf 14967070931)) (lf 2072701)) (node (node (lf 87971199107208) (lf 7895963151853741735960) (lf 87971199107208) (lf 87971199107208)) (node (lf 12416524441) (lf 6936714436824497684488) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 8781541995173441486908) (lf 8657838175) (lf 8657838175)) (lf 141304358772929)) (node (node (lf 105014166282383) (lf 8264952085320225423400) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 8707601870102859120652) (lf 4228341791) (lf 4228341791)) (lf 9076870067985174806694) (lf 3244337)) (node (node (lf 2751782919) (lf 139652204838996) (lf 2751782919) (lf 2751782919)) (node (lf 5436465167) (lf 122055320911886) (lf 5436465167) (lf 5436465167)) (lf 2056437) (lf 3244397)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 1112497968739041288) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698602707) (lf 936836693758705690) (lf 14698602707) (lf 14698602707)) (lf 7852564565)) (node (node (lf 9961593105864873598982) (lf 123157382692916) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 434227) (lf 999913478498795600) (lf 434227) (lf 434227)) (node (lf 123709890977949) (lf 1153035864554602576) (lf 123709890977949) (lf 123709890977949)) (lf 139104664527069)) (node (node (lf 837756402579759250) (lf 8486258964412544385052) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026797) (lf 8707754990291166740488) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564843680) (lf 130856648556636) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211529)) (node (node (lf 123705863938201) (lf 8264952087519248678956) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171361) (lf 9445624755439914237964) (lf 106115557171361) (lf 106115557171361)) (lf 909419) (lf 3547567))) (node (node (node (lf 9463472261) (lf 1245208) (lf 9463472261) (lf 9463472261)) (node (lf 499757) (lf 12013649934) (lf 499757) (lf 499757)) (node (lf 1108007568553951430) (lf 7674737332057157451802) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089207)) (node (node (lf 5704491033) (lf 123159530176596) (lf 5704491033) (lf 5704491033)) (node (lf 1098981675319574692) (lf 8559919828922833928200) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825498701855) (lf 120957285662756) (lf 69825498701855) (lf 69825498701855)) (lf 141304358756543)) (node (node (lf 10478164998020038606860) (lf 98966515908636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 95509714830349899919687724) (lf 7674485122781442850828) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 130307766132963) (lf 8191345269503022563398) (lf 130307766132963) (lf 130307766132963)) (lf 3178773)) (node (node (lf 1017911383462019235) (lf 116559910174766) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 126458200121478) (lf 8707908114877520871436) (lf 126458200121478) (lf 126458200121478)) (lf 139104127590605) (lf 3260753))) (node (node (node (lf 13355786375) (lf 1294366) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 936838887815667748) (lf 59926403915789) (lf 59926403915789)) (node (lf 1549304248956272664) (lf 8781650062872800903194) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8389615675)) (node (node (lf 14429642899) (lf 139653010145376) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 8781343808202534502408) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122610245099679) (lf 108864268189756) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590881)) (node (node (lf 990895282853224588) (lf 9150620974244193681436) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139100905971885) (lf 10738565132) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214755541699262988326) (lf 9445732879214366670928) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260709)) (node (node (lf 125905424130181) (lf 123158187999296) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925339) (lf 1062937482520002574) (lf 1925339) (lf 1925339)) (lf 13503584176538181550126) (lf 3277151))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 16577708126) (lf 7449468943) (lf 7449468943)) (node (lf 16846119067) (lf 14899478622) (lf 16846119067) (lf 16846119067)) (lf 70926889361469)) (node (node (lf 101165808427144) (lf 7822194189957278826520) (lf 101165808427144) (lf 101165808427144)) (node (lf 1531963) (lf 8191093033839028895752) (lf 1531963) (lf 1531963)) (node (lf 70925010313297) (lf 114362497499206) (lf 70925010313297) (lf 70925010313297)) (lf 141303956119745)) (node (node (lf 105014032031887) (lf 105564391079976) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 8560136003903971360780) (lf 12953575583) (lf 12953575583)) (lf 66527500754985) (lf 3424565)) (node (node (lf 11342766215) (lf 125359358771296) (lf 11342766215) (lf 11342766215)) (node (lf 7449862223) (lf 140747018862606) (lf 7449862223) (lf 7449862223)) (lf 2056439) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 846775145632071692) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 7674584209669826576410) (lf 1744981) (lf 1744981)) (lf 16712114357)) (node (node (lf 11678236815) (lf 116560715481146) (lf 11678236815) (lf 11678236815)) (node (lf 1466531) (lf 1062963869255565392) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 1071977668331552860) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513900345131228)) (node (node (lf 981886983952621714) (lf 6641602571436743295004) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504349) (lf 8191291192222633558024) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772459235) (lf 130856782774366) (lf 15772459235) (lf 15772459235)) (lf 3178765)) (node (node (lf 1008894837821505688) (lf 9297996777246626889772) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 869299194305118368) (lf 8707800028486463782924) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846266603) (lf 3260743))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 16577151002) (lf 3020201997) (lf 3020201997)) (node (lf 6510272597) (lf 9445624763136495632410) (lf 6510272597) (lf 6510272597)) (lf 8658034793)) (node (node (lf 10182981046451145162756) (lf 138552693194836) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1515687) (lf 6936615357632695353352) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664186958) (lf 130852890460196) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881521099734106334)) (node (node (lf 103914386186381) (lf 9297996768450533867548) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 8707502790911056789516) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307766132901) (lf 8707863110767084290118) (lf 130307766132901) (lf 130307766132901)) (lf 3326229)) (node (node (lf 88255274414894044227608610) (lf 7084387492795500675124) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15638077577) (lf 6051225688587089690638) (lf 15638077577) (lf 15638077577)) (lf 1135037413930598604) (lf 3211609))) (node (node (node (lf 13355901063) (lf 94569274638376) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 12617932860) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241869851) (lf 936838893184614436) (lf 6241869851) (lf 6241869851)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 2031736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 891800696276959240) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479582) (lf 127555966140476) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 14167680482238421467232)) (node (node (lf 10551816850382935736334) (lf 8264898036627138740254) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9298023808194401697964) (lf 999887087602483212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407277777095) (lf 9445732885811436437596) (lf 131407277777095) (lf 131407277777095)) (lf 3162411)) (node (node (lf 125906229436549) (lf 139650862661696) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027432077) (lf 7674584203072756809742) (lf 14027432077) (lf 14027432077)) (lf 140203773452463) (lf 3391845))) (node (node (node (lf 1206988891270258692) (lf 125355869110316) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130854635823270) (lf 15838666860) (lf 130854635823270) (lf 130854635823270)) (node (lf 68725718605853) (lf 17181180032) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658288700)) (node (node (lf 10404368998033204142098) (lf 8265096191712208519192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 94905178124558541550665754) (lf 8560136001704948105224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212065) (lf 129755660517446) (lf 123710025212065) (lf 123710025212065)) (lf 1157564759124213952)) (node (node (lf 8191075032088930599054) (lf 116559507521576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 114358605185036) (lf 17114325179) (lf 17114325179)) (lf 136904835916005) (lf 3424567)) (node (node (lf 11745419399) (lf 126459138850916) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 8781541969884674048014) (lf 184724396580942) (lf 184724396580942)) (lf 2056403) (lf 3309935)))) (node (node (node (node (lf 89070240841860) (lf 3277185) (lf 89070240841860) (lf 89070240841860)) (node (lf 1044936279962468488) (lf 16577036300) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134155184283858) (lf 108861986488346) (lf 134155184283858) (lf 134155184283858)) (lf 16443547861)) (node (node (lf 221203) (lf 138550948364346) (lf 221203) (lf 221203)) (node (lf 93091568025198314593337380) (lf 5239505895649074839560) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8265136760400524181660) (lf 1071986464424575084) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872510601273245884)) (node (node (lf 6241361947) (lf 7895981168451274506268) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977645) (lf 8191345235418162102280) (lf 35738221977645) (lf 35738221977645)) (node (lf 1053968771944571042) (lf 130857722298476) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3293453)) (node (node (lf 1008911880453062808) (lf 9150539918246993887276) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1153027620231119008) (lf 8560280119092047478796) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1941613) (lf 3195211))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (node (lf 7315234829) (lf 1310771) (lf 7315234829) (lf 7315234829)) (node (lf 6510272537) (lf 8707800036183045177370) (lf 6510272537) (lf 6510272537)) (lf 136905641238713)) (node (node (lf 1237015) (lf 1753174) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 8559928836122088685576) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424395685918) (lf 8707755005684329529380) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9408965512754617893054)) (node (node (lf 121506840682637) (lf 116558702215196) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021037) (lf 84671790792716) (lf 139100906021037) (lf 139100906021037)) (node (lf 1062977070778040484) (lf 9445795924111591833670) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277083)) (node (node (lf 125905424130211) (lf 9298167918430513791028) (lf 125905424130211) (lf 125905424130211)) (node (lf 15570878600) (lf 8117261024846317568014) (lf 15570878600) (lf 15570878600)) (lf 9298226494919463764140) (lf 3195229))) (node (node (node (lf 1188963496369373188) (lf 116559507521576) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129753983254668) (lf 13959299123) (lf 129753983254668) (lf 129753983254668)) (node (lf 14967087323) (lf 891816091050360892) (lf 14967087323) (lf 14967087323)) (lf 17114816699)) (node (node (lf 204809) (lf 139654620758136) (lf 204809) (lf 204809)) (node (lf 16711622837) (lf 1044923083607834632) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 7674737350748855124028) (lf 6510338141) (lf 6510338141)) (lf 141304359002337)) (node (node (lf 105014166282395) (lf 6420241649148895789096) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 90169349013516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266394310) (lf 9445777922907221852254) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309867)) (node (node (lf 8412526037914533249156) (lf 9150593983432754987092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062970472298815628) (lf 8117414147233648443406) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 139654017630382) (lf 3211625))) (node (node (node (lf 112161729912964) (lf 138550008840236) (lf 112161729912964) (lf 112161729912964)) (node (lf 3154485289) (lf 17181892736) (lf 3154485289) (lf 3154485289)) (node (lf 68725718556701) (lf 1062958374448889926) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180221)) (node (node (lf 87421711769747) (lf 123155503644696) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528610971) (lf 122054918258696) (lf 138001528610971) (lf 138001528610971)) (node (lf 141302345474257) (lf 122059750096976) (lf 141302345474257) (lf 141302345474257)) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 9298185926231953539112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 129751768203276) (lf 1581121) (lf 1581121)) (lf 15638257833) (lf 3506491)) (node (node (lf 2751782921) (lf 138555109113976) (lf 2751782921) (lf 2751782921)) (node (lf 184724396580942) (lf 8707800029585975410702) (lf 184724396580942) (lf 184724396580942)) (lf 1728691) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 89464347826474012186542088) (lf 9127223304) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14430150867) (lf 8781650056275731136526) (lf 14430150867) (lf 14430150867)) (lf 8389566565)) (node (node (lf 1216014782356905990) (lf 102266661453876) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 167128854790184) (lf 1112518863621029958) (lf 167128854790184) (lf 167128854790184)) (node (lf 12839492374438441811996) (lf 1044949473497514064) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224653533)) (node (node (lf 102815008776339) (lf 6346436651858344083484) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004372998078618) (lf 7674737322161552801800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714698912) (lf 122060555403356) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3547567)) (node (node (lf 123705863954585) (lf 95669054717996) (lf 123705863954585) (lf 123705863954585)) (node (lf 8657575993) (lf 8191246158425383026700) (lf 8657575993) (lf 8657575993)) (lf 1925227) (lf 3309885))) (node (node (node (lf 106501) (lf 116558433779736) (lf 106501) (lf 106501)) (node (lf 1342130966965354530) (lf 990890333708189708) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 122609976631495) (lf 129752707727386) (lf 122609976631495) (lf 122609976631495)) (lf 1040503)) (node (node (lf 945853788618670227) (lf 136352327729216) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9002857885867424759972) (lf 7674476113383164837896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 8117414159328276348964) (lf 1826911) (lf 1826911)) (lf 141304358985967)) (node (node (lf 6241361933) (lf 95667980976156) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311901) (lf 6936615359831718608908) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328745918501) (lf 8707800060372300988486) (lf 64328745918501) (lf 64328745918501)) (lf 3260687)) (node (node (lf 11208532131) (lf 138550008840236) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850871302) (lf 8707863078881247084556) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 139104127639781) (lf 3178833))) (node (node (node (lf 9597689991) (lf 139648446742556) (lf 9597689991) (lf 9597689991)) (node (lf 7315365933) (lf 114359947681872) (lf 7315365933) (lf 7315365933)) (node (lf 8120967193) (lf 8707854079378573721626) (lf 8120967193) (lf 8120967193)) (lf 1121531563521933496)) (node (node (lf 10268893319) (lf 1835104) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 7674539163777948139528) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 8707854084876131860516) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808609)) (node (node (lf 990895282853224602) (lf 125354795368476) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472877) (lf 8559982881516640485388) (lf 139101174472877) (lf 139101174472877)) (node (lf 61029942616135) (lf 8560289163674697580624) (lf 61029942616135) (lf 61029942616135)) (lf 3178789)) (node (node (lf 95119098552453) (lf 9298167921729048674362) (lf 95119098552453) (lf 95119098552453)) (node (lf 181426532859982) (lf 990879888481943566) (lf 181426532859982) (lf 181426532859982)) (lf 13503584176538450182190) (lf 3162463))) (node (node (node (lf 10268778629) (lf 138549740404776) (lf 10268778629) (lf 10268778629)) (node (lf 385039) (lf 16577691740) (lf 385039) (lf 385039)) (node (lf 16846151899) (lf 13288865862) (lf 16846151899) (lf 16846151899)) (lf 68727732019293)) (node (node (lf 101165808427158) (lf 8264898033328603856920) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622825) (lf 90169080578056) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329681) (lf 9445624781828193304636) (lf 70925010329681) (lf 70925010329681)) (lf 141304224751841)) (node (node (lf 122606352326799) (lf 98967321215016) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341883) (lf 103363488743436) (lf 8523341883) (lf 8523341883)) (lf 1908841) (lf 3309873)) (node (node (lf 6912598055) (lf 123159664394326) (lf 6912598055) (lf 6912598055)) (node (lf 6375989319) (lf 127552879132686) (lf 6375989319) (lf 6375989319)) (lf 2007267) (lf 3260781)))) (node (node (node (node (lf 1161947396767268868) (lf 3416479) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 101716168319113) (lf 936847137911209992) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430134419) (lf 990879889287249946) (lf 14430134419) (lf 14430134419)) (lf 16980582645)) (node (node (lf 96217938911367) (lf 1474612) (lf 96217938911367) (lf 96217938911367)) (node (lf 483379) (lf 1112511167710609488) (lf 483379) (lf 483379)) (node (lf 139103053766813) (lf 999920074293493852) (lf 139103053766813) (lf 139103053766813)) (lf 139104664527037)) (node (node (lf 981871590655615122) (lf 92369446043676) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026781) (lf 8781541966586139164680) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214430625952) (lf 140752253354076) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3227913)) (node (node (lf 123708011454621) (lf 9297969755648862617644) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728441) (lf 8117504218126684389388) (lf 141300197728441) (lf 141300197728441)) (lf 1007723) (lf 3162439))) (node (node (node (lf 11074084997) (lf 92369446043676) (lf 11074084997) (lf 11074084997)) (node (lf 368653) (lf 9530433550) (lf 368653) (lf 368653)) (node (lf 1108007568553951382) (lf 8191246166121964421146) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023655)) (node (node (lf 5704687641) (lf 125358553464916) (lf 5704687641) (lf 5704687641)) (node (lf 93696104730989123072213014) (lf 8707493781512778776584) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364451415) (lf 122056797306916) (lf 69825364451415) (lf 69825364451415)) (lf 140204578824415)) (node (node (lf 88521223397517) (lf 9297969746852769595420) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714830349899919622172) (lf 8117206980551277395980) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108474425509) (lf 8707854103567829532742) (lf 128108474425509) (lf 128108474425509)) (lf 3195157)) (node (node (lf 1351717) (lf 123156980039726) (lf 1351717) (lf 1351717)) (node (lf 15638077639) (lf 8781695091172493295628) (lf 15638077639) (lf 15638077639)) (lf 139104127590573) (lf 3293521))) (node (node (node (lf 10134610055) (lf 136350046027806) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723149) (lf 936847139790258212) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 9445732849527552720922) (lf 1794139) (lf 1794139)) (lf 8523833435)) (node (node (lf 10671546503) (lf 126459138850916) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 738678308946083848) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 114361826410556) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849)) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 891800696545394700) (lf 139100905971869) (lf 139100905971869)) (node (lf 108203214782563847118569510) (lf 9445777915210640457808) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3309861)) (node (node (lf 99517413499013) (lf 9298167925027583557696) (lf 99517413499013) (lf 99517413499013)) (node (lf 15705260236) (lf 1071944681774759950) (lf 15705260236) (lf 15705260236)) (lf 140203773485287) (lf 3318163))) (node (node (node (lf 147336437276676) (lf 105564659515436) (lf 147336437276676) (lf 147336437276676)) (node (lf 131403384938639) (lf 15570722920) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 15570567272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366109)) (node (node (lf 1269787) (lf 8264916047727113371672) (lf 1269787) (lf 1269787)) (node (lf 4094124059) (lf 103363220307976) (lf 4094124059) (lf 4094124059)) (node (lf 8657838161) (lf 120959567364166) (lf 8657838161) (lf 8657838161)) (lf 1157564759124410592)) (node (node (lf 122606218076303) (lf 7896161319033439420456) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 8707709956493916209164) (lf 17114341567) (lf 17114341567)) (lf 66527500738601) (lf 3522869)) (node (node (lf 15503532199) (lf 136354475212896) (lf 15503532199) (lf 15503532199)) (node (lf 6375989263) (lf 8117459183229922230286) (lf 6375989263) (lf 6375989263)) (lf 2023651) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 9395658764) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 761941) (lf 103364428267546) (lf 761941) (lf 761941)) (lf 16980549861)) (node (node (lf 95668115988614) (lf 123157785346106) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466515) (lf 1112518864292118608) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 1153042461624369244) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345131196)) (node (node (lf 1286173) (lf 6862963500321660567580) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 8707800026287440527368) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 140752387571806) (lf 15772475619) (lf 15772475619)) (lf 3195149)) (node (node (lf 8265006124671624773784) (lf 8265006130714777223212) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231151800) (lf 8781587004781436207116) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943843) (lf 3293511))) (node (node (node (lf 1006706695) (lf 102265050841116) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 936847139119169562) (lf 7315234853) (lf 7315234853)) (node (lf 8120885333) (lf 8117504225823265783834) (lf 8120885333) (lf 8120885333)) (lf 113643749955258445950943288)) (node (node (lf 10182981059645553180690) (lf 139652204838996) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1515671) (lf 78074452492296) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 140748495257636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099734106302)) (node (node (lf 121506572230797) (lf 105563585773596) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472891) (lf 8781289767206029213708) (lf 139101174472891) (lf 139101174472891)) (node (lf 134705812644005) (lf 8781650087062056714310) (lf 134705812644005) (lf 134705812644005)) (lf 3162395)) (node (node (lf 88255274378863047984037892) (lf 8264979113515059462196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15570960582) (lf 84671925010446) (lf 15570960582) (lf 15570960582)) (lf 1135037413930598572) (lf 3227993))) (node (node (node (lf 13356032135) (lf 98967321215016) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 1112497972228702268) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376087635) (lf 990882088713158692) (lf 6376087635) (lf 6376087635)) (lf 16980598971)) (node (node (lf 1253401) (lf 2064508) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 936836692550746120) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621446814) (lf 129754989428796) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 14167680482238421467200)) (node (node (lf 10551960982613777367054) (lf 95668115193886) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808194401697948) (lf 1062937482385784844) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407277777063) (lf 8781695135152958406748) (lf 131407277777063) (lf 131407277777063)) (lf 3195179)) (node (node (lf 6641602578041397330052) (lf 8265105231896812109908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906611405) (lf 8191093037137563779086) (lf 15906611405) (lf 15906611405)) (lf 139654017663206) (lf 3424613))) (node (node (node (lf 112711552835717) (lf 126455380754476) (lf 112711552835717) (lf 112711552835717)) (node (lf 130853629116558) (lf 16577822828) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725987057749) (lf 936857584882286662) (lf 68725987057749) (lf 68725987057749)) (lf 141304224768237)) (node (node (lf 10404369013426501156891) (lf 9150539907251877609496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105016045559963) (lf 108860778528776) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490641) (lf 130855172161606) (lf 141302345490641) (lf 141302345490641)) (lf 1157564758855778496)) (node (node (lf 8191210140627843104918) (lf 8265105207707556298792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 120955675049996) (lf 12819226783) (lf 12819226783)) (lf 15638257893) (lf 3522871)) (node (node (lf 15503581351) (lf 136354743648356) (lf 15503581351) (lf 15503581351)) (node (lf 184724396580942) (lf 9445624756539425865742) (lf 184724396580942) (lf 184724396580942)) (lf 2056371) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 3309953) (lf 1089541) (lf 1089541)) (node (lf 1044936279962452104) (lf 891811141905858572) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16376307922) (lf 114359544709146) (lf 16376307922) (lf 16376307922)) (lf 16443547829)) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 5682227753418909384712) (lf 103916265447589) (lf 103916265447589)) (node (lf 9298167940976811344028) (lf 1153051257717391468) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2089087)) (node (node (lf 33537051025421) (lf 8264916049926136627228) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977629) (lf 8560280116893024223240) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 140753327095916) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 1335331) (lf 117659287601196) (lf 1335331) (lf 1335331)) (node (lf 1153027620096901280) (lf 8707854071681992327180) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 68726792478765) (lf 3244363))) (node (node (node (lf 1543626759) (lf 123155772080156) (lf 1543626759) (lf 1543626759)) (node (lf 4094009381) (lf 1466528) (lf 4094009381) (lf 4094009381)) (node (lf 8120885273) (lf 8781587012478017601562) (lf 8120885273) (lf 8120885273)) (lf 141303956185273)) (node (node (lf 2080579607) (lf 136353804124246) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 8781289765007005958152) (lf 1466519) (lf 1466519)) (node (lf 123710025195735) (lf 8117504231320823922724) (lf 123710025195735) (lf 123710025195735)) (lf 2105473)) (node (node (lf 121508719763613) (lf 117658213859356) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138605) (lf 7305604284502109274124) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099005867797004452) (lf 8191345275000580702288) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3293467)) (node (node (lf 99517413499043) (lf 8265006138411358617658) (lf 99517413499043) (lf 99517413499043)) (node (lf 15570960520) (lf 846764700405825550) (lf 15570960520) (lf 15570960520)) (lf 1135037413527748780) (lf 3244381))) (node (node (node (lf 1188972292462395396) (lf 117659019165736) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129754989961356) (lf 13960110160) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832853203) (lf 990895282852692028) (lf 14832853203) (lf 14832853203)) (lf 16846250171)) (node (node (lf 3825410057) (lf 139654889193596) (lf 3825410057) (lf 3825410057)) (node (lf 12953526441) (lf 1062937482117349384) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051153) (lf 8117459208518689669180) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002305)) (node (node (lf 122606352326811) (lf 7822194198753371848744) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 7674584201973245181964) (lf 4362592315) (lf 4362592315)) (lf 9076870068535266394278) (lf 3326251)) (node (node (lf 8412526040113556504708) (lf 9298167936022699835476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 108861181181966) (lf 5436465223) (lf 5436465223)) (lf 1144045712696983726) (lf 3228009))) (node (node (node (lf 112161730035853) (lf 102266258800686) (lf 112161730035853) (lf 112161730035853)) (node (lf 4362461225) (lf 936857586157355078) (lf 4362461225) (lf 4362461225)) (node (lf 12839492374438441861204) (lf 1071965573703647302) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067049149)) (node (node (lf 102815008792731) (lf 9150593950447406153752) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 127552476479496) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890896033) (lf 127557308317776) (lf 123709890896033) (lf 123709890896033)) (lf 3227907)) (node (node (lf 88521357631641) (lf 126455112319016) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592317) (lf 130851279847436) (lf 4362592317) (lf 4362592317)) (lf 16712016101) (lf 3522875)) (node (node (lf 2751766537) (lf 139654620758136) (lf 2751766537) (lf 2751766537)) (node (lf 22549364817) (lf 8781587005880947834894) (lf 22549364817) (lf 22549364817)) (lf 9224480056518695862450) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 12013600776) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698586323) (lf 10738679834) (lf 14698586323) (lf 14698586323)) (lf 8389566549)) (node (node (lf 1216014783430647814) (lf 105565196386356) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 167130062766124) (lf 1071965574978715718) (lf 167130062766124) (lf 167130062766124)) (node (lf 123709890978005) (lf 1062963872007028816) (lf 123709890978005) (lf 123709890978005)) (lf 141304224653501)) (node (node (lf 120407194820755) (lf 7822176177757792567324) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548349) (lf 8117459179931387346952) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 127558113624156) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3383707)) (node (node (lf 123708011454623) (lf 6862999537914772619308) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 8707754992490189996044) (lf 106115691421857) (lf 106115691421857)) (lf 7449976939) (lf 3326269))) (node (node (node (lf 2483134469) (lf 117657945423896) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1112510063635562508) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 130852219371546) (lf 118211661586583) (lf 118211661586583)) (lf 974951)) (node (node (lf 3556974611) (lf 138551351017536) (lf 3556974611) (lf 3556974611)) (node (lf 1098981675520925874) (lf 8117197971152999383048) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701911) (lf 108862657576996) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647)) (node (node (lf 6241624093) (lf 6862999529118679597084) (lf 6241624093) (lf 6241624093)) (node (lf 33538661785629) (lf 78074720927756) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280612) (lf 8781587036667273412678) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293455)) (node (node (lf 15235063971) (lf 102266258800686) (lf 15235063971) (lf 15235063971)) (node (lf 15503909063) (lf 8781650055176219508748) (lf 15503909063) (lf 15503909063)) (lf 130307900350637) (lf 3211601))) (node (node (node (lf 10134560903) (lf 117658348077086) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 12013830180) (lf 7315234829) (lf 7315234829)) (node (lf 1549304248956272724) (lf 9445723842328297963546) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1153058410315186360)) (node (node (lf 14429659287) (lf 136354475212896) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 8191047997842755108872) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 8781650068370359042084) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808577)) (node (node (lf 8117414157133615939724) (lf 9150611967044938924060) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 9445426597056309575692) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029808365639) (lf 8707863116264642429008) (lf 61029808365639) (lf 61029808365639)) (lf 3195173)) (node (node (lf 125905692598437) (lf 116561118134336) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794253) (lf 999887087736700942) (lf 1794253) (lf 1794253)) (lf 13503516619794991923246) (lf 3211615))) (node (node (node (lf 11342651529) (lf 139649252048936) (lf 11342651529) (lf 11342651529)) (node (lf 909359) (lf 14899634270) (lf 909359) (lf 909359)) (node (lf 14967070875) (lf 13959954512) (lf 14967070875) (lf 14967070875)) (lf 70926889492573)) (node (node (lf 101165338640520) (lf 8412471985918548705304) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622809) (lf 7674584199774221926408) (lf 16711622809) (lf 16711622809)) (node (lf 6510321745) (lf 8560280145480326545468) (lf 6510321745) (lf 6510321745)) (lf 141304224751809)) (node (node (lf 122608365609119) (lf 7822257249148155150376) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 7305757406889440149516) (lf 12953575611) (lf 12953575611)) (lf 66527500755045) (lf 3326257)) (node (node (lf 11342766243) (lf 9150593984532266614870) (lf 11342766243) (lf 11342766243)) (node (lf 7449731143) (lf 129751902421006) (lf 7449731143) (lf 7449731143)) (lf 2007251) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 1112503466297262088) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698569875) (lf 1071944682580066330) (lf 14698569875) (lf 14698569875)) (lf 16712114405)) (node (node (lf 10604372102) (lf 138550545711156) (lf 10604372102) (lf 10604372102)) (node (lf 1482931) (lf 1062963868517138483) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 1044956070567280732) (lf 139103322218709) (lf 139103322218709)) (lf 139104664395965)) (node (node (lf 981886983952629915) (lf 9150341751067296202780) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311931) (lf 9445624753240890982408) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 127558247841886) (lf 6913040483) (lf 6913040483)) (lf 3260681)) (node (node (lf 123708011454617) (lf 7084387488397454164012) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 8191291194421656813580) (lf 141300197728417) (lf 141300197728417)) (lf 16040960235) (lf 3211591))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (node (lf 892973) (lf 1112497969141694478) (lf 892973) (lf 892973)) (node (lf 1108003719927611542) (lf 8707755000186771390490) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023639)) (node (node (lf 5704687645) (lf 1736788) (lf 5704687645) (lf 5704687645)) (node (lf 1515699) (lf 8781280757807751200776) (lf 1515699) (lf 1515699)) (node (lf 69825364451359) (lf 127554355527716) (lf 69825364451359) (lf 69825364451359)) (lf 140204578824383)) (node (node (lf 103914654638235) (lf 7084387479601361141788) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899516968988) (lf 8190993956846249820172) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307497681061) (lf 8781641079862801956934) (lf 130307497681061) (lf 130307497681061)) (lf 3227925)) (node (node (lf 55528894308389) (lf 138550143057966) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027382921) (lf 9445777877827245113356) (lf 14027382921) (lf 14027382921)) (lf 130307497500845) (lf 3342673))) (node (node (node (lf 11208351879) (lf 138549069316126) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 936838890433151012) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376104027) (lf 846766900637040676) (lf 6376104027) (lf 6376104027)) (lf 17114833147)) (node (node (lf 14429708439) (lf 1867876) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 846764700003172360) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479638) (lf 120958896275516) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889394241)) (node (node (lf 52228882915351) (lf 139648446742556) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905906333) (lf 936836692819181580) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777123) (lf 8781713142954398154832) (lf 131407277777123) (lf 131407277777123)) (lf 3326245)) (node (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832771277) (lf 6936714440123032567822) (lf 14832771277) (lf 14832771277)) (lf 131407411994799) (lf 3514795))) (node (node (node (lf 147337511018500) (lf 116559775957036) (lf 147337511018500) (lf 147337511018500)) (node (lf 131404458745999) (lf 15838576691) (lf 131404458745999) (lf 131404458745999)) (node (lf 1810525) (lf 15839002732) (lf 1810525) (lf 1810525)) (lf 68726792364093)) (node (node (lf 32437673631771) (lf 9150359763266782461976) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341787) (lf 7305757404690416893960) (lf 4228341787) (lf 4228341787)) (node (lf 123710025212113) (lf 122059079008326) (lf 123710025212113) (lf 123710025212113)) (lf 1157564759124410560)) (node (node (lf 122606218043535) (lf 8265096200508301541416) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 9445579719443640451084) (lf 12819325103) (lf 12819325103)) (lf 1621353597059760168) (lf 3359031)) (node (node (lf 11745419427) (lf 138553498501216) (lf 11745419427) (lf 11745419427)) (node (lf 7449731087) (lf 8191246159524894654478) (lf 7449731087) (lf 7449731087)) (lf 2023635) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468516) (lf 12013633548) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134155184283858) (lf 7305757414586021543962) (lf 134155184283858) (lf 134155184283858)) (lf 16980549845)) (node (node (lf 1204243) (lf 1523770) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1071971072536854608) (lf 1482805) (lf 1482805)) (node (lf 139103053652125) (lf 1062971568588423262) (lf 139103053652125) (lf 139103053652125)) (lf 9445872513900345000124)) (node (node (lf 1946378253) (lf 7084324429206577840156) (lf 1946378253) (lf 1946378253)) (node (lf 33539064438813) (lf 8781587002582412951560) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504007331) (lf 129757942218856) (lf 15504007331) (lf 15504007331)) (lf 3244301)) (node (node (lf 1008911880453079196) (lf 9298023798844391161900) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545760) (lf 9445669791436188024844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16846282987) (lf 3342663))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (node (lf 4094009357) (lf 1112503467505221658) (lf 4094009357) (lf 4094009357)) (node (lf 5839167513) (lf 8191291202118238208026) (lf 5839167513) (lf 5839167513)) (lf 141303956283625)) (node (node (lf 10182981059645553131524) (lf 123159664394326) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 2023609) (lf 7674485120582419595272) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664186910) (lf 7674737337554715590692) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 9445881521099733975230)) (node (node (lf 121508719730843) (lf 9298023790048298139676) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 720660612170072076) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 9445732873716808532038) (lf 134706081079461) (lf 134706081079461)) (lf 3195163)) (node (node (lf 88255274414894044227608580) (lf 9297996781644673400884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13960265864) (lf 7305604285601620901902) (lf 13960265864) (lf 13960265864)) (lf 1067481769849749676) (lf 3277145))) (node (node (node (lf 1122313) (lf 102265856147496) (lf 1122313) (lf 1122313)) (node (lf 103365704188044) (lf 13289021510) (lf 103365704188044) (lf 103365704188044)) (node (lf 8255168603) (lf 999889287967916068) (lf 8255168603) (lf 8255168603)) (lf 17114816747)) (node (node (lf 204823) (lf 2080894) (lf 204823) (lf 204823)) (node (lf 12416622761) (lf 990879888079290376) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530088606) (lf 130854501072956) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 14167680482238421270592)) (node (node (lf 88521357615255) (lf 9150539910550412492830) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 1071944681640542220) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143526599) (lf 9445777921807710224476) (lf 131407143526599) (lf 131407143526599)) (lf 3244331)) (node (node (lf 8412526040113757855906) (lf 9150548947436481200212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832738445) (lf 103363622961166) (lf 14832738445) (lf 14832738445)) (lf 131407344877742) (lf 3408231))) (node (node (node (lf 94568470126724) (lf 1409068) (lf 94568470126724) (lf 94568470126724)) (node (lf 130854635823246) (lf 15973376110) (lf 130854635823246) (lf 130854635823246)) (node (lf 53332555767837) (lf 990900780410830918) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768189)) (node (node (lf 10404369013426366930962) (lf 8265105198911463276568) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 138001528627387) (lf 114358336749576) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025113761) (lf 140750776959046) (lf 123710025113761) (lf 123710025113761)) (lf 1157563659344150720)) (node (node (lf 8191210140627843104910) (lf 123156577386536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 122055186694156) (lf 17114325167) (lf 17114325167)) (lf 128108608659625) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 138553766936676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 22549241934) (lf 8117504219226196017166) (lf 22549241934) (lf 22549241934)) (lf 1859795) (lf 3359091)))) (node (node (node (node (lf 872488965) (lf 85772107743256) (lf 872488965) (lf 872488965)) (node (lf 1342104577880981538) (lf 1112497969007476748) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16376365269) (lf 120956614574106) (lf 16376365269) (lf 16376365269)) (lf 16443416757)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 720652915320127496) (lf 134702591025317) (lf 134702591025317)) (node (lf 9298167940976811278492) (lf 1153052357229019246) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023726687)) (node (node (lf 51129237069837) (lf 94568469331996) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 8560289124092278980616) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430972003) (lf 140753461313646) (lf 59930430972003) (lf 59930430972003)) (lf 3162383)) (node (node (lf 303139) (lf 123156845821996) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8781641047976964751372) (lf 1630279) (lf 1630279)) (lf 1639370194860933164) (lf 3260747))) (node (node (node (lf 2617368583) (lf 1277980) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 1310839) (lf 3020201997) (lf 3020201997)) (node (lf 8120967253) (lf 9445669799132769419290) (lf 8120967253) (lf 8120967253)) (lf 1153058410315284712)) (node (node (lf 2080563219) (lf 139652339056726) (lf 2080563219) (lf 2080563219)) (node (lf 1564839) (lf 6051225685288554807304) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 8191291207615796346916) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841401)) (node (node (lf 121508719730829) (lf 123155772080156) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 7674539165976971395084) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008066820260004) (lf 8707854109065387671632) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326235)) (node (node (lf 125905692565667) (lf 105565599039546) (lf 125905692565667) (lf 125905692565667)) (node (lf 745551) (lf 10738581518) (lf 745551) (lf 745551)) (lf 1957999) (lf 3277149))) (node (node (node (lf 9740061028098481635332) (lf 123156577386536) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877763625100) (lf 13959618640) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16846135515) (lf 999902482107449404) (lf 16846135515) (lf 16846135515)) (lf 16846119099)) (node (node (lf 88520954929289) (lf 7822122132363240767512) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 1071944681372106760) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 8191246184813662093372) (lf 70925010329693) (lf 70925010329693)) (lf 141304358969569)) (node (node (lf 88521357582479) (lf 94569274638376) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 8117306059743079727116) (lf 4362592287) (lf 4362592287)) (lf 9076843046387410583718) (lf 3178801)) (node (node (lf 8412526040113757855876) (lf 125358553464916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6376005711) (lf 114358739402766) (lf 6376005711) (lf 6376005711)) (lf 111830139851395718072385586) (lf 3178861))) (node (node (node (lf 918828892453707908) (lf 116559910174766) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362444841) (lf 990900781685899334) (lf 4362444841) (lf 4362444841)) (node (lf 12839366271999406669852) (lf 1153030366996463686) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719085)) (node (node (lf 120407194837147) (lf 6346391615862070296604) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004373065261234) (lf 129751499767816) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345474209) (lf 129756331606096) (lf 141302345474209) (lf 141302345474209)) (lf 3260675)) (node (node (lf 106113677910173) (lf 136350717116456) (lf 106113677910173) (lf 106113677910173)) (node (lf 8657575999) (lf 140746884644876) (lf 8657575999) (lf 8657575999)) (lf 136904835899561) (lf 3178813)) (node (node (lf 7046766629) (lf 139654889193596) (lf 7046766629) (lf 7046766629)) (node (lf 15101206733) (lf 9445669792535699652622) (lf 15101206733) (lf 15101206733)) (lf 2007157) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p31460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16845858b871d0f007c0374e8587fa3a0e1448e819ca61eb273fc7a707f939f61e08e609cf718bc31584d69cf318bc31584ce9cef0bb46314e758aa6175a728c06d0e261c5440288070e6a1c2c079800700b90bf62768e5105fa0f7c1f18beb1a2a31cc739c0511cc518ee31d85fc9ca30bf41ee84ed19ed392600f805c87b705940b68c0885fb0f6c17e83dd07c20f8c26c83c717ba33d43538e5109a5391e3f8873a87b70bf472383db1c920f841f183bf09b20f1c7398be917ce2f5c353824d09a62efc0a6815d176a04747384e7380a239cc04740bf81ea03dc05f8b4102a939ce7238e4905fa0f6c1df814d02ca05b46378c0718b204741268e7180e21c4c737c8050e6a39b617680f49c8f0bf41f083e309b20f1c72383d7164e2df435384d302ca2d2a723ce4705f939962738c688d071a9c26943db85fa39241f083e309b20fc40358e6517d239b41ed46778cee1a0c2fe4e6d878e1a9c2678689177e0e3c09e86f11bfa1272735c2710bb9399626c82fd1c920fc41e38e650d4e134c267816502de05c4733862f00a201ac26c83c918da0f6c51e8689074e17741de826104da0b2c1c686f105ca0b9c034802d18a239a60ff8da89ccf0f242a985d49ccb014417e83e118e2398e0b2808e9cc339540374e5f8cde09340948e5d8b42396e6b680709cb30e241c882ca9caf0a54149801a9cab35b42d04e4b89ce32326d3c01f0406369a17ec3dd07be0f8c5f18cef00a2023c1ef83dd19de0f8c5f1805101220f7c72583d707c2344c1f18be31c921364635826d06ea299c53581591c760e4417e8689027a066c17386f685fb30846888b77048e299c12e8cd105fa0bb44354e499c920f542738e4f89da3432724c3d507be393c7244e538f9a1d92727c3d51c8f0f741f184d907920f1c7238e4f0d4e134c2ea83a717ba39460b28c649c9f0f842738d0a9c9b1a9c3764e4b87be39262738d049c8f0f841f184d9078e134426786a717d205946384e4582ca1342721c7af0f860fd41df847e9c83390472184e109ce354a721ce411a86136c6a54e4189c613b42748d3c9c7f004471ec3d900fd38ee0af8163059538e601280731ada167a71bc7cd0fcd38d61e584d09c67032c2164dd38c560dcc6e946b78c561ada718c28f05b20a9a70fc2911c3d38be02d8e2d8e3e38ae40287089c5313cc24f4e2780de1c54403870b00b51e8e3d183c49c4b01bc711c3f51c431c743c487ae9c3f0dc417e4e1d86da0e52321c6290c85107e314841e9c371c5c02e8e198ffa1c32323c6290c8d385e13881f50ba938562d087211c27201c3f04d838c52360a708c2e71b05383e06180e485e70a3407782f29c1b0a341794e0b8c520b943204e0988b205440794e0785820e6a702c18d0731380e40287351c03026c0794dff86ee09c26fec6111b8937ee0798df99ae61c4a20fc581083d37de0678df5880a10ba6f9c02500d9204e3c887fd0e451dae401876a8eef204c3bb4df186ea09c26f6c3691bd937be29585fc9ba318a41728dd09bdb07a41384deb8c5215fc3204de98c5237426f3c36b073537962f986969b630ddc2eb4b41855a36c43a1476d824e2d02382c7050ed9378e315864f0d653786147834105aa18641534801900620026efc6150d2d0aae14782aa9baf0a446eb4ddd8c9e1a520bbc28f05aa0a9a0b9c173058205da6edc11b166d376630c86969baf0d9c17e47f78c52184c16d86408e0f1c1c3fb85de9bab14442af4dd38cb61ada3b7c7070ede0ab26e8c60d0c81373e2fa82ca9b9b18741544d69852235a26e5c2910c56196c2fe42a5851e0a92154c28f055135a632d8d689b9308ec2c485a084ef193c35a427584ea0afc13b48ef8182039a475c8ef087e23aa6e3c0c701cd07de0d281f68e631fc43984dc5880a107234dc46102190a8e14782a28d331a6c2f186989b870a4432a83029b8318bc0638405085923ce314860f11e9150614882fc8a7718a4479439d8c5a07c428b855c81d714ec2f2854081c703ac15a80e287330e74158839893fb273c4fd86c313f936fe30d85389b7b0b8c10d4dbb805e35aa6dcc25307b200bc03d4db785ba086c6dac2bf072936ce17086469b63200c3b94daf8c52107e1728646843b087416086b8883310642f3841e91fb178c2f9841691f30a5406481ec843b18ac21685f30d65086610c82b3043923d6172864491e323c447a88f9086623f247bc2e70c8d23ce173864491e310e447b843511e510e621c843f11e136b6307863e9b57033c2668379085a17cc35b4da9804e08fc6d3c06f1b4b0a146d1c715100e1d826d0c8050ea5367e38c8d9d8fe21efa380c7010eb5366e1e88d998b1e0f323a6c7cd0e99365e23185fc9b2b1a2c2fe4d938b1e16da3aac8070ea936460208d8f84d2021a6c6c0871adf35bc3aa4d8b88ce0f326c4c1fd1b0f00ec02e4d858b16099c1104d838c1a190a6c0c2df07351fe640687f88f1b20143c64d7f8b12167a3b4c2ad0ed2204c3b74d7d8ea620143894d7b8082021a6bcc087078208826bbc8050e3d35d606f82ca9ae7201439a4d718e6e35be40387209adb1f9c3e6871a9ad70f4c03d47498ffa1d220f6c62d03da0b2a6b4c37306090c061b9865b0601359e0dd81cb003535960fa85629ac727e42b4897e9ac307b42ae4d5f818e10b26aec50f0a9107160dc81c50035) (ReplayFast.packedGroup 6 0x3774269408387b6020c113823d048a32ec5c3408381062bbc1df8ed317822f741f68e8d1dd63a2c6198d2a9dd7020c5e08ed31dd30f4c753c4f7080130ce0938c329d1b0f4c604c13b1d4d2f061ed8cea8d0713e43414b4d8d62134a569c6a70bb11c7e12e891e810708ac04146558caa0bfa041cc09022a2d3457783db18ea2f0474683d30fbe1f8440288070e3e1d4c3b0808315a63b360158078981308ac5a68aef07b631d45e08e8d07a61f843f288070fe21d843df8ecd18fe0e0c6044083810630261328286810700d41f68c7907de31f41c18c7f0d4e13d41f68c7904ca2edc0418c09029a119c2694c2d825a30b403c4b07976e2c1c2d04ee78ec21e0640387809c57017c71587529dcb0b7c1c94edf85da2edc1968753100a1dfa755c4df09012ede1e08eaa960f36843ef4aef87b63b7c5838cdb07a62edc5838aef1dbe0f6c66d8ce107823b940a68159182e3adc751873f0b421e243f44ee587820efc759808f19ba003c6b582271d8b1684619c7e50fe21efc7714b0795de3b7c1ed8b07022a3b3c6198159023230aa619c1151d66023c6908015001e048403c8c2b185b0f1c0864b0787b63b7c7628aef07822c1c0a68159185a0f4c61985a1185e3adc39a88050ebe3b947708d3a98672bbc76f83db1d8a2c1c0a68159185a0f4c3f088070ec230cc772c3d30d7a0e0c14382610122003c74780790d3205fc4534c338fbe201439a8eb71dc230ca616c3c1077e34945868c2a960f0f6c76f8ec515de0f041df8e991d66023c049800f0066098461683d300f204b458385a1185e026c756875b05da1f3439e80f6960f0efc3f087e5100e1fc43b087bf050e0e0c58384d90a0212046984b078fc2201c3b0828706f6066406a8b069dc314042004b07877e1f843f288070fe21c2c3df8ee1160e3b8e20a84829dc3008402d4c2d9d663a6476283c1077e34946168b051a4216841bd87df0fc61f9440287fd0fe21cd439787bf090213640cb8199025a0354615809b004203dc18480b09dbf3b546708b671dbb091c0128e7c9db70f3c76b4ed984c20dec1434ed789fa100276acb871da7097443b4ed18cb60bfa577caef18b52ede08a8ea695df2bbc1ed8bb7022a31d4767c3d31d4f01e403e802f04b130b676283c11d4e34925dbc3db15de3b1463a8e8d07a61f7c3f288050fe21cd43a987bf176e05346168c091d9a0e6463f8383106e229c09a86989d9b0efc20084d909f6120463b4bb787a60efc0478093001e3ab403c8c09026a31dc24084d908012bbe1e08b4d19c22d9c1238e891cfa168457780050fbe011440280910ea609841104b4d969a2eda765c3cf08013b26047800f00f1328e11382411b76328a763c3d31d85380e1df8e030fbd3b16113823d048a32ee65d8dbb1a493a9e2d08ea70fc13b0e27a8400969b048c5a64bb7970e2eda760c7e5065a3afe3f88782970f09141218b869cdb0bb41964bb79d1a396c5a64a0b8f121c721edc3c107c63a8c50583db17e22f642d087df100a1cd41f183df17de2f040ae8bb702320f8c1ef8bef02ba2edc0a68c2d877e39b21edca0b029a0f7c1ed816502b2337c7458c2d0fbe201439a8b09877e2c2275ec11901e90f6e1ed8c5a9d6f0efc70043db87be0f6c63c4e6f808a0242586cb0d0b4133963b0828699c709847568287161f1d4c402875e961b39bc3ef47bb900e1eea1edca0b07b63a32585c2ed112d0f6e3ef88050e6a05341df83db16130bb404d80f8950f003c00b8e9c94ab0f8463e4a0b87c60f8475183df07820efc5858a0b17e62fc45f78bf517b23a9435385a117da1f943f887bf178213e42698467176e0484273848094170f847518b0b07be282c66f8ce514aa338c62d84f91d6d282e1f08ea316160f7c6328e99150e2c245868a0b161e13e43538eb789a61354231808f009a10ba543cc651d460f7c1e08eb7150e34cc7458e890fbe1f845c28805100e1d4c3b0809304c20a1c111830d05da30b4096883e9d6f0f841ef8ea316163adc75ac69911a92a1e1f08ea318ca13e475a808f0126013c0268261150e1a9c2698ebb89aa3ae62318c318c5e10ba544c2ed11352a1e1e083bf151234e45438e590b4206640cb87df0fc21f8c06a8115025a201440387fd18621cd43b0872f013600840588287061203da75ac3e11d6a1a9c26983cb08ce3ae45c38c2f003e01bc38d87cd0eb63ab42ec4eb99d122dc275bceb31d6a3adc7528d331d122e1275bcd3b1d122e2a75acd391d122e22759ce8f1d63003c0474e7f8fc2201c73f4eaf8fca36742404ead87820984755c2ed04453aa622d84d29d4f201c3b0828704c2024a752c45b0d4e13c42694ea3845608bc6704ea189e60f5c09d845b09a6126c24f86ad1d3f185c34a4b0b87822c2c2d087e1100e3a563d38e9a9d13007c73e4b0b87c62fc46708383161631ec047800f1d1e34b42758e94961733845c38e89100e1d84143828904c207e404a8015001e005c0228b0b003e07f40378cbb0e361f343c28e9d022a04a408e8d2d0d3630ba74ec32f052e09740ea4e9b89da0ff2744ce891d3301140474e9599c2049c74a4e9788ce043274ac3bf09021efc3f887ab07f93a4e38e87890f5e0ff2748c3d700f1338e67286a719c53a2e1e08d331d16337a747c3d7027601e2746c3c118f6316c745c2450b413a2638a87e10782)) (q (ReplayFast.packedGroup 6 0x8ac1438261012a00540868119167d1cbe0918b968dab3a641c186d5154a2c4c58c81291d4a2c4236ac325070608ac39786d50eca3a240948d3e8ecb2e345cb812119ba119c59f472f971e3a246a346d59d4a2e5c7448d50817f0cac74c808307ba305c11583e5078202fc5528b13162a1b5472f8b108dab3a641e08ea5163217363348e5c817f02fc04183dd065608ac1f286d50b9a34f45c78d470cde3a222e6c083065602fc36a83dd182e08ac2e68a91152a34fc5c980710e361f343b28785050e0a2413081f903fa0254660800f002e013c0268e9d0cd6354472c8edc8b9b020c19580bf0daa0f7460b822b07821cbc2e6475b801e1eca397c3dd04560f041df86690cde2e346a1807119ba1c6c38984670f9a201461a8c0b0eb61cd471446d587ba305c11583e50daa2e3c5458a8d1a8e3a2403886630cd21c6c6a587cd09fe1d94143828904c2080c04a8d45009e013472c86f30d52328a36ac3dd182e3a9467f83dd04560f0436a85cd9d1216843f087e5100e1fc43b08783050e0a2413081f903fa02545438b5c817f0cac74c808307ba305c11583c10e5e02fc5528b111cbe2c5205fc0830656305c1ee822b1d321cbc1f283c10b9a020c1958c1707ba08ac74c872f06fa0e041c1837b07d20f941df8edd1dd62a3c5498b931aa2007c66e807108ce1c4c38a8c3b100a201c17687350e1602fc0fd8d869dd7020c1ee8e8916e53b761ee86631dba19bc76a8d509dbb0f746a18ed589f21a9c379472f87060f941ee872f16263a9458c472f87060dec1f283dd1daa2e3c6a38d4b1d12007c27f80710cc60c3c3898717100a1ff439a872f1dba30dc0988461093a1a6c0ca8413012e03540594edd877e2fc276ac38307ba3a946814c1787ce0f745ca812307820f741f38d4f048a2e541f28d4902ca3a6458b801f00de1c6c3e687e70b3e147438b87fd0e5e1c4c40287350eca3a2472f8d411daa0a1c144826103f207f404a8c1719853b6620285fc9dab0f941f383dd1a9213cc1df837b061e0c7c5f88c3d02621a6c0ca809701aa02c275bc2df00d13abe0a280789c07198c70185a09d473abc2d04e918406361a745c3dd19990cae04183dd199a020c1ee832b190d39b633588a69c5338a407b4df78782098414387610eaa088a697c095002a044a605c2ed18692e1e00b81d88f67005c0ea432b848a0cac04183dd0782320433785a10fca1fc43df808307ba0cac640812701060f741958c81077e3b8a2e6cd3d171e397c6a3432b8b9a34bc2858d2f010617341958b868e7719a44e8432b89b20fa41ee83c1077e321c6458bc3048a19a41c185a10fbe1f843f28805100e1fc439a87530f6620643c186d70d3a1cec196832b1bee05340b68c0b01f238a600582249bef116c26b8421015e02a4224473b88b60bac1768c0b02da1cea697c0830b9a0f941ee84f119052e1e6fb84f11a5d2c26130814d0125173604183e907ba2c242e68bc28e7704d408745cd87ca0f7464185cd0e752b566b9877e8e770f7467f46d587ba19a46814631829a098475b873b176e1fc43ac45cd848a34bc1cc83e707ba0f046458c890cd20e0c2d087e10fca201c3f8876110321e0c2e6816d1816046473645cd88b60f5c74c84d315aa1a7436a863108b6134c14481f9040632141e685cd13a2160c30a8b869a5f0f741e08c8719162d3c12286690b421f9c3e6871b1a492c2604183dd190e020c1f483dd1a5e2f0c1f283dd19060f0412285a10fbe201439a83e707ba3224752814d02da2c246054df787ca0f746414d2f81060fa41ee8bdf0cc60f941ee8cfb07ce0f7464486a71a5d1c3e3f8870e9beb10644574ddd882a11fa69cc47f1a6b1eec3d34d338fc2201c3d34d2f8de61bb4170839302e209bc26983cb0bb134b63798ed90bb1020e0418cca9a4f0a1c3b088070e2a349609180708e5b1c2c403872c8e1b1ff438680608107020c6794d2380660172378c0d50331020e04186f10cde33b2671c2c107251bc6378808319c633cc33484fb19ed338e76586f099b718bc6fb4cbb85c20e4a63dc4cf0c5e033c2174bf58ffa1cba5f8c09b01ed2fb62778eca950b07a41394a8384062a0606d80618042018253fc29105fd1bc60418ed50de232ec63a8a2f87ae3022378c08307c60f841ef8a2f17da2fd45f88cdb0cc60594049808f009e013453f866f150a2a0c69c86f11a7529fe0b28a7f150234bc69886f19cb209bc27c86a70de2066463cc2e705952fd6695866f1a652fc60418a2f18f619bc63b4a2f9daa0f5c6048a2e94ab116c7144a2f87be31e476a83d707c20f8c041866308b629545f88a2f17e619a45fa4a5587c23b54041866314aa05bc671866918f5338e1eb8c7d18fe116c27886a70932133c670c62f1be930be2cb85950bf9295622d8ed514aa04d408680111d2129560418ea314aa19a41c18ce1185d295652a8ea518fd3386671809299bf00cc02d4cdd82ca1a0a66dc6690cd634b265dcd250cde34825f6cbf10cde2fb2651ce59059618f437b4c17801e005c12e81d897eb2fd42788ea50d4e12646fb84ce95df0f6c69383eb1a450f6e1f083df1a69020e1e083bf07b62bbc0418bd919c2336c1f68cdf1dba2d9c1e98c5b1812337420a8c1709061f043e687e71946168260bc115023601e460b80111867057474b4bc1845e16825c3c45b1d4a) (ReplayFast.packedGroup 6 0x1c3e16e83928b9b1c3c3df42ff805a08440ef408381060fa417f85cd17ad2d56233816d16a9173617f80830b9a2d5a5d4c20300c12dbe3858b6d900e1c525abc3e519a1173605f85cd07a63a9c17f8c589687071c10c4b0781c620aa3c1c0211b0d173617f80bf0106173458387830e761a6412e8b4316d22db45b7822f0cce26925a1c22d10ed2c1e17f8b49045a3b4a3f3cccf0cce33623c1c3e719ad0bfe04182ff0fce0f941f48be28ea7049c08c8bba86030a44180473588b6126a195c44109050bfe19580bf01060f9c1f28735022a1d4c5ab8bb71d9e0bfc0ac8783174a0474624478382b21e0c0488045160e04645a14b07848a04745638c4d0cd23a223c1c24502b2098409183c117522d0c3348b0685ff0454049808f04de00543c184fd1646042c086829108d60bfa5dbc11502462e9c1e98079001e0464047815918952d5e08a8ecf1dc20f1c1e78b2302b22d560868b37802a023a591cb23173204845a14b23823a04a4620475389ee059474c8193032e100416f84f7078e371c2684735817e0cac04187e70e6a0f94688473587ca3b6c3a983d31d9e04b477087350da92c3632c86b68e6b091426c818116aa024c6a98c4104c21cd256cc66f0b412a7e00f8e508fcf02fc19584f70daa1f9a4eec4e9082a2772543c41501651f9e12e822b10ed1cee66e83c71d8510be27b8eca865710bc19580bf01060f9439d8115191a04a47678b528e77020c1f2832b085e1cec05f4753848a3b4a39dcc8d192e09145aa84d90daa0f0472f8b52885f02fc217811501060f941958ecf02462d4a217c32b017e020c1f483e5085e2f1c1f284fb07321d4c7678493192e0f9464c83830e751d4e1f28c9707ca13ec12283c116a6326433485a11d121f7c3f38ad9100a1f3402287530e3602440398261150d1cd61c186691dbd10be76580be865702fc04183e707d20cac08a8b0d09de1cd47678115153e2c8c233816d1cf604340878015052a028c04f8095085e09bc26b86ad05fd2c365f68735161a049c5e24b23978a04a45914b0d822a2c347678a9e961b119c0b6810d021e134c5a682951da12a7e54f812902422cda54fcb51023a303239ac1150e6a2a7c5e683d302da3b2254fcc930242303a39acc9302522d5a195cb0d017e0cac39a8a9e96ab0f041df866f1d451cd61e98ec30d320e645aa83d31d861a641cc82450e6a2d5664e8c91070639b239ac4d907820efc39a85a10fca1fc43df8481192a0e0c4e84a9f953e02fa586c0bf09de2a7e36a832a952b22a445086c511490cae04183e9152a0cac5e54a9389ea10041e48ad28657173454a832b017e2d541218b0d16aa090c6488a9f07321a6464e83830cd62a4a3f0c45b0fc12a56122832b017e020c1f485cd176e2a54586c16d16192ede1e08b231cbe2f1254ac2451d322a5454fc4f5176d2a561e08a9515ae397c54f4bb78d4e134c2338b0d828e1c7a54ac24507321a6439a8e8916b20e0c549c25d132d1cd6334866f19290cae04183e70656173439a8c9a951b00ac757473587d20f9c39a4a87800a088239ac245029a0f041df8bcd192605b43378c0f0b421f7c40287351cee03d23f0c141093d0cae05f808307ce0fa42e6832b179a0f9c047800f193635ac11383c1077e1b5426c84f50fc216843f287f10f7e120464947e18cd219bc6ac46d587a61002195c08306560f9c68d432b8b9a020c1f386d5048a0cac5ab46d587ce19bc64945cd97da02fa195c3c11cb902fe0418e8b0656020c1f483e507ba02fc5fc8bfb0b9a05745dc811907ba0fa41f28bf902ba2ee40a6824507820efc36a87e117ed1b561ee83e907ca2fe436a815d1772053412283c107ae04ec7018a548dab05745dc814d048a1b5459545cd81060f9c1f483dd017e2ff41f28bf9065617340918b2b0eca049c5fb45cd81060fa41ee80bf17f609141f38bfd07ca2fe419583c1077e1734595876517ee19bc76247659d4a3a822e6c2450782173472f8bf68b9b0f0475285cd17fd02fe195808307ca0f7405f8a870eca05940ac8c37145e048469e4a87865602fc04183e507ba0f041df8765029a05940ac8d47186e28bc1158d3d0fc319bc5864765865602fc04183e707ca0f741e08eb31d32023c0498015001e09846168a8704561d9454987e1162a2c1c56247658782351c69e8765186d1f8604183dd065602fc1f38a87151a1f82549ca931a7e19ac54a47e181060f7411580bf0656023c0078015185a024c1308eb307820a1c3b088070fc22edc54985a0976f08ac6fb82ed18752a4e334866f1526350a546c0bf0656023c0078015185a024c137808307ba08ac026804f07062a3454a4a93811e013427c86a71d763372546c54104c20f045468a930b412a56047804d152a354427c86a719ba1354231842e95270e0c1bd87df0fc2201440387530ec20a141018bb7146a28dc61f8c39059613e4547c6a70c7a1bd2546c30f112d2a1e047800f002a30b404982611d660f046a78d41187a09143b2c66f160d02fe195808307ca0f7405f814d02ca056461b822b171e047436ac3bf1ce102fe041832b182e0f941ee8e99017e1cbc36a812315491cbe091812717191b5636a872f02462e3a397ca8708b63a943b2872e950f048c5c9476584560f0433485a11d121fa43b287678f121d9a3c1c19703260b7c1ca4765822a))) (q (q (ReplayFast.packedGroup 6 0x1ccc3e14fb784da09bc1654fb582de05c41654fb3881a30c27d8c14d011d3ebe00380b29f5b09840484fab82d63ea61e681110cba29fa7d3c45b09313e963858b6d1c213e8e0e0801a8bbf38343be85de9f430ac40ba4f9f88b203ca7cec58b044139461f38e509f37005c0ed4f99884e10427cbc05505953e562c78d8a9f270dc432a477189be11f2178c265033e35e2177c2ef05e21dc2053c19f045206c405386fc9f230f64129802f00fd3e3e5fa87389f1b08fc0374f598c263d6277ec02d1df93e2e30982a69f130b7410b4f8787da05440444f8582ca3a623dec4231dde1ef47bf4f83979638ec74c4f8189fe127a7bfc3e70a8a0e827bec5931ef716442fe4f4d84ca3d346bd4f798c3a0aaa7bbc09b022e38227bac1d503b214dc1534f73874a09842a185d69ee309947b7cd7b0e423db65b68f6b845a39ea3dec7910f793da621183a29ecf08cc74ec58b033e3a727b2c22d0b163a1c7b1ca0b0f453d8611f81251e4536561ea83cd093e164c6ca4f5f978e17f42c983cc9ea3163c2998f509ebb162c3cc4f5b8b1e39d279ac3ed1e693d6616d86429eaf00640ec4f37847e07f479b87f89eab0b6c1534f53874a204c6bd4f518a5a3cfa7a7c23f03fa2dbe7438b6f1c913d363908f4b96da3d26116806e981f303c7434f479e1e3a1a7a2c15901293d0e23485fc9e831f5c3e685269e7f0f542d98f3d8d162f1c1e64f3b8e2639ea79cc36f0ca9380608b8e00982f00ec00f8125182d3cde5b78e869e6b05440424f338ff61c4a798c7c709693cbe5b680729e5b171c3f687ef0eaa1e446c28f2b80120e92794c67f0bf93c9e1ea8f258d0a16ca3fec71b0e261c046bb87fc9e47009c0cf80731afa3612790c7f10e422db40384f1f83fa036c02f4f1d85ae187c1534f1b8d761bca78cc71300e53c5e1b9865b0d7537be2988dee9e2b14442ae4f1384c20a12788c08f009a0b2a787c7171e1b38645404f0b880a10b2784c02b00f536ce1f78db29e0f11643d1873f01e53c1630f8e309e07114c07b4d7581c235d2069c42901a53bbe2278eee9e03282c0364eff896a1f2c3c94e678d4e399a77ec21100d13a8e34186a71d453bee35384ce9df3026c08d80f29def0b2c066c0c9019a006a77ac13b07ae01f2779c6670b453bc60cf82209ddf136c23f4eed8df21c2402e4eeb8096006a76fc3cb0d053b7633385a08de30dec3784ed184ca3b2439080869d9316243cc47038b12067c38187a29b1b09946c68aee9d8b1bfc3ef4ebb9d760882626cc4d00d13aee3ae87a29d470f2c2ea452d834e14b2750c5f318613a7613582209d17069400d4e8988ce1a0a73dc12500e139de15688149ce3114c37f4e6d882a1212728c545074939161d285c70f2b1fcc3ca4e33806a016a708c01f00d9380e21188049bf711643ea4df7806a02126f5c2471b0d375611d8e868a5b14b42a7851a9b6700d46c74dad80a202526d5cb6d1b0f00940374d5d80de00040434ca384ca0222577c58904ca088a40ec65b06e629fa40dc2691af520360a88e09000e0212405c58704d21722403c4f31d51201602083a29007014404747fd810e002411047fb9aee1fc61328d7a8fd700d43eec265010d1f560128ca28f9f0f741fb478b848e3a2210ec62b043910e622284388c6b189c6ae454b8c4e152a2a6c6270a99152631385488c47188c31a46a38c4a1a8a350c6250d410a6e145829a8cab0a4432a43db95de0f741ed477d8f161df2156c80305591e2640187d48e071e2438147878f121e1a3aec7890eb91d3e3c4874e8e7f1e2439f47338f121cca394c7890e511e6640387988df7201c37d4747900e1d1a3a0c7cf0e811f4e406880a8f9b20343e947c58f9a20723c2c7cd0f091ede3f8881a8f6b1fc43db46fd8ffa1bf23d8c7fd0fb91e863fe87b48f231ff43c846ff900a1bfa37cc8050df11e7e40287ea8f3b20143e245df8ff6177a201c7b108050f163cf83c48f371e741e247998f360f123b9c7a107891bfe3cc83c4855b1dcc156400d8dfe003237dc6fb00191c0e381800c8dfb1bf400646f98df200326bdc3e91af535963148e109ac3103471942778c5609da6afc2e51bd535663168dd49aa718ac6d548f78c5223da6a8c6291b59352e3148db291eb18a447a46b38c561aca182c29106090c0e14883028d7718ac35d46b58c561ad2322c6290c89190631486408c7f18a431f46b98c561ae2052c29501490a9e14782a68abf18b42af4d438c5a35922b1c62d0ac5156e316855a9a7f18b46b0455d8c5a15722b0c62d0ac106ae14981aa91e718bc6af442b8c5e10aa216c62f085910c631784308aff15fc47947cb8fe21f2a651c117013637ec039471581b6007c01a805b0e2a1c2a5e3c45f178d327621183c507461e6c403878e8fe71f343f94c9b8d3e172264bc45b09e6391238ac8070e2a3242626c0471899324611d806e989b01241654c498b0e1722605c021181530fe1eb813b1d9930e606d87af00b61c463c487108e3b1c743c487af07ed305e0368c0f8e2a201c3858c0b81b6016a5ffc3cf09f610025e6c66f09011fe601d8e488ee30ab42ef87f90ee1077e10782ca83af077c00981d69797013c1368090978f11742fe4bbb801603da577caef07ca0f9c6a44bb7985e1752109c21305952d5e11187bf8e021cf23bac2ad0f161dd239bc8070e6d) (ReplayFast.packedGroup 6 0x34d42405121884622da88fc6131c6144762c585c8a2372dec11b8cd4970f003c5c351198e4e1fcc2e447f58b8e02c63ae87f480bf017c39680b09f1b1e9c5b68f8ca22f053406a84d9033144561f1803507ee444e7ff805ca2230fdc7ff8e48a21f009c7c6510d805635aa6d2cda500e10cb6335832ca217114c3ea5109845a2dea883c73d0e020892882c2ed024203da7e4c3d71f91440e04f81570219440616b82a280ef04e403b50ff840e06940ea50fd823e03ca87dc48121f3367c03845cb8a6e14bc2fe44b98f5a1e943f9879d097212cc0a68421012a0eac13085430b9543de0c08802a1eb137484942fd87ee0bf41fe50f387c20f7c689502b878e40aa878c2d901cd152e287854aa1df0d1434c50ed87c20fe2875c58f07aa411458683cc902b205435150e98a660f641298d929ee701046bb878d1ee6021a3b9c58904720bb41e287731c8e1c04873c0f700164172872c3d904aa01f2871c03b08463bfc1d14b099ae6368407a8b09043d4386117858920ff0fe4699859ea067108483f4635a06618d286fc03b074943761238e7ca1b7033c2164f018a6616d23e1c4811e021f0a86cc467084a435e0518410a1ab1a1c2da4ffd88b613c47fe50d387a63b327cbc0531f2d409e09a9026a1a305b4089498f85da263a867c0c309a1244e14c823d12250fee27683fa9343047440649999342110c4cc50cd8f560fd2865ce2300d9432601a8c0a872f0b7c1cb483b908220e421a883aa18f00d41f19021a042016a7cdc00f1f35431601a8e27803e389a861c841087e20f2860c01903b542fe1858886900b0fa440240ad903e20cc0568838a17b0f8c1fa470d8e1a1c5a85dc1511bed42e612480728d27123c30b8692a16f131c85ac3790d7142b65e88be70a462f924d9c3d7027e01fa193c42d08710c8644688a30612225a18bc321064e0c5c4d94915922a26244898309122d262648a830d0626262284cc09b004a426407b49878aa6175c1388051085a0eaa48ac915130e0c744c7499785220a3c8564993827a0d5a4c6d0b5132e26341848992a16b42d44c78315131142d6187831f130d42ce06280c1003542c61f180869c5f00d47178086a15f04f4344849ca15b04f41c7868906a942ae0ff8978a153148c5bc480d9ae635dc1f6880ca14f07fc14c81b6a14b14ac5e350a39f0e275439080031e5d4286020904aa13f032c00d509d8796153c2eb509b8aae0eaa84cce470e3201ca84bc61f0551022e02083e901154256270909387be0fea848c3e307ed423e1e583c70b651c163828810929315ac4a4508d8eee2022845c3cb211318b431585d49af700d402e49e7806a412a4edc1191999275e6bb8d7a93ab3e1c478cd711c1110e6478843913aa10ec21b89da93ab275c22089e68873110c21c843d13a9421e2ba8d58a10b105483d50838b0e0f8437f44bb829a108425d5007a00e0fe2840c2470b4141fe0a684d0a0fb047c22980f2a0f704947b58d9f08fd41e63d383f6a0ef113c1ef8798894701041d2449d893a0f1c251507586ea09ca839c3d300f141c627383f4a0df108c26d89d4a0db1c04111506b802201e2834ca0b0fe9395672a8072a0cf04c434d506587d6162c64d4ef988a63be2831c4151ddd1e1e3c387c28f470bb43d1875d0445250634f8940a0c30564047505f82b23a6282ec5890449416e1fa8f6d9eda1e9a47ac03b074516f62c088f48b6b16d41e485bca0b3119c08750578036395c0f782ca8ca3194432983cca0ab003c00b81dca0a709bc0b18092a0a3099c111449b87ae04ec24d4d6d804e148c6b6504f80a20242350c6490d414136634866718dd412e1f183f72012021a824c58f0b71411e32786b69d57113c755504588b60f32821c3e107ed410635385daa07f00ec81ece511ff21f3a81dc3790d7540e627583f2a06f10447bd50358dfe1f7c2d04e359c6a133c1bc86b4a06706840f28220a063163c2d9502f82ca0662816c45b09a140ae1e585b6a05304c4813c46109351d463e68750a04b0f2c24d502389e23bea721ca0b1c8540867ff83f4a03f0bac80ec4610221406e70c8c0aa03300ec60550179b3a11f280ac6290b053dee2de85b70ca23dea809c2b10ca9404634284ff093e0f2c2d9500f8bee1662806c19f0df530e60108c38a017036c05950098e521eba803c6ff0f491c0e04d84530e05401611a85890a46167c7fd874f8e9e1fa2801ce510b0e1e6a800c7a507e53ffe38887ae9ffb1a1424c4ffb833e06d27fcc7910f5135b62cf8d6d00dd3fde3e78e219c4201ba7fac4530f313c1e04d8f069fe705942694dab87ee36ac3d34ff1850a02247f7cd770ebd3fb60048fda9fd70b640724fe98b1e17627f3c2671fab16243d1873f0eba3f527aec3e71eb905be0b7808e9fab3f540794fe58b1208bc762859e9fc701041f480848f371e443cd4fe19d320dd47374fdf82e23a627eec26901113f6e2c4822f04413f661328fd78b1208827c9c1111f2604327e4c02b1f913f5600582209b1f0fbc6c74fd387ae3f227e8c2c504e53eae7d5869a9f9b3f340594fcf893e126c30b86510bf93f36003805a9f97196c1b986b49f9304d403c4fc782da3a627e2c7b50f253f0e04d8a869e631cdc7984fc183e2145c0d54fbf819e10c2109c5870b3d082e10582129f7b1ccc23f4fbb88b23ee61f586fe8e67)) (q (ReplayFast.packedGroup 6 0xc0a930c3ab0aa60ef22acc559075548c61ef9230a4bf0a640d8525d8c7a160a5e0c5891781496e27383fc9d830e0c76052598d1e30ba92bc55307554956122866f24a7161c2d052518d5a1982927c26704560a1a7a0c5d3075515262878f410a91493634e85dca49706940ed524981ca01a2923c45321053f461608fd0a48b099c44152438bee14e25abcb5701e1027e04f801aa4830a3c14981daa47f00ac1eb8ecd00f604fc12c523d87ee48ee7408284a4730b1415980e4a46f151490a5235857e05d2919c20d040e0b2a918c58723e548be0048f68a45b030c165410581920412915c589046a3bc23b9c45302421dca914c0cf02e9489e1b78272a42b162c90a522580320752911c17104de36b256cc24515b12cde0b68b37022535fe1178d7ea4430984827521f84ce172281ac58720693b0612286691d8216828abc3d722ad487613781710129486e84187a483bf08240ef4555813e044a0fbc55503ed486612791dea42f11840875075900641d4827521584ce171a082c371020a05d2909c13302e94846022802d1cad483e02280510775303608b812518193e8e0e98fa29eaf00447ab520d851e0a4c0ee520ba3e204440518f7c9b3f367c039416f809a05ba904c453023e1202697c16d1a5d481e1e383cb0b714816316862f00a20eaa901c159021d4806092812318b947fe1f083fa9c4338841fb4c7d87c20f7463e4c9989ba13ac64c51fd8c5a0eaa7cec19f1f393d7e1ea8f5ea3f70f542d983cb093147e61f388f4a3ef163c56951f587be47ce22c86fe9f73113c2c58fb8a3e30a541488110a3df05b404751ed8262056459b869aa3d708340344f4388d63d0a8f3cb6d23cd47a61e585baa3cf1e9c87a51e58c320a9a3d7c75d0f5d478e03783e10e3947860b28092a3bf0a740eb42a58c3a0a928eec5e30be214f2788ce3b1e21476e1d583baa3b318bc06782caa3af0d4c07e835aa3ab1a1c82350158c5a40528e9c3d50d2204f452a4c9b87d6326a8e8c69f11ad44162818196a14f00a48534d8d845e3632178c22905e135761f18d5ca1fb08ac88250e3823e43f24c4c3e521c50c5e18b8988a133045c84c501187aa40426b6c24b1ad9473e1f090389e4708b47914e0387a63b82355c4f90d55034e1f48e0280a7014c0694aef845e2bba6c8c3d91b210e5e1b58396a1ff00b487f44a387d2128a857c4ff215d47361e9807c9d130574744515987ae456284bc2d9212d14b62ca852c9ac318bc6b04d5f8c1e357a8e5c58b044922a646d88a911bb1b3446e516987aa45a28e4c4610799471e27b8706a38b1184098849e84f30da413c51c38d2246e28e0c44f096946fe37e87229b6336c42ea51bd8a2215dc69f400d8e6200328ddc3dd21bd46e62308137094146de09782f502b6042a8dac15d08ce04bc0864d9184aa01ea409c04107d2204c6c851b39d3241d473751b18f4e46be1f19070a35b151446847fb8ff61e927f6c7a51aee1e9c3aa82651fda1f728d5c7490ead46a676487a68e0f0f44200467389120f3222ac4550e0e202433951a79fa205d27d8c0331f61469609a846107a641cc7d5c0111f5540160119004a347008c0fe9112887b20a421e88b6a343113c1f286fea00b0804802519f9c321ea4838519d8d3a17528cdc03b1ed1433601d87130f1a3da223fc47f07be367486651999ffe2a02721c4e71ed6049420a8e42a32f08048cac0232229409e1eb9026a32707f4114803500460bc402e408587da0212178c7091aee1c2c3aa82f09af309946bc501b806a406c6c75191880a10aa8c7c44f1f71463611f8072a2cf026c8b3439783060e5a758ceb120e53a2e02a8e8a9ed30f947b445d18ba20f328c5c64b0ce54626301856d0c470b4c3115187819e05ea8c2c36f04e12ef630c82a48dcf1b9c1708d8297632ef41768bb0a30704f48b851818c1a18fa8bfc64b1c1945f61bb86b8a2f70dbc182517986de1762381c0290e052eee6d08d730446087c1e18bbaa2330fbc88c5177a0123e1a8bac377208d43f622990fd1bf201c28b8c689093d3e9600f80351f4a01726e2c61f1b893cbe00f8f2e807f184c8b8403d807a00fc1565173813602da8b8c2db0c8945be16d861305493dce1f48f72a2db009c8b5c2331c4945a634885b89e4308b47904e1d85c21b8470e4da3850e368c0394e518c2214ea355c6ab02ce134a409c8131ca1459e0a88e091ae2022a882c45305da44143df9050a2cb0d0c1cc51638f7612028b0c3830cd61b5a8afc2651f0d45760158076859f0a141678286a2b700947a45159827e44e28abc13500fd45560cf8d84a2a73d2c3d3511187c600d41019110a2a31a3c2fe514388b6450a8a7c1fd047e0a228a6c1650129452e38b8e191505452623184ce813b027405e80f2a28f014400d51458a76066a8a1c4ef09a544f66d982692279406e80d8722a1770fb485d514184ca44fe3ee913d9fde0a1289cc02f227144ee017824f00f530b60ac808f002a30b2584c45305da44140058b08a273093c03f432d87060cb2828c58b20a144de0198faca26b3ffc1fe51138076444a899c2e301ce0b1410a5113a2261f3a898cd091df23092897c1651d6544b6132828485470b64151512b83fa32c225cc0510f5a12e43f983c30b85446688c8086a253010472851278b1639c2892c41510fd448e22991049a6b) (ReplayFast.packedGroup 6 0x291c10a81fd10aa4e449b447f9845a29c401287f925a228aa3fcca77148e361c38b8e1900d64e0c503803105261fe452b5383947a01147c2906114ce28c46fd936f829a3a6253bd3a114ee163c51e936f07aa47c4518938314a60bb484c844d07994e861f0939fa0861e9c7108755273b00146c2539b883a12629ccc6430b054e5e1019114a70709449c15395a0121f729c9d043201236ca9c8c13921c9451e0fe8da885270a4c14a9146a3e304c48f8538f8b1e4e361ea90449d3b410c3d3875504523a729c5c21700d14dce9b98086a7132254445831511914e1e0968ecca70b026c806538385220a3c348813d06b14e066c28267161f2c3c142536b85220a3c9b547f983fa1fe2386c0db0e1935763d387a516da35dc6ae537f84ca220a9bec6bb0dd93fbe7f78280942708b41158a1285ff094429982fea6f700ac6c853799c8e3be2889c0210406444a443c88711220c5445350a184ca42829bbc3c309054dd60158eeaa6e735dc3d29070a6e319bc459536f9c86298a9b6c3d51b314dae14c82ed11094da614c8a52a6cf00948654eeb85260a54775536588b2262259bc467166d24de49b8315125d4d8e41a8833061220da71ec2551c794d863d68e9aa3e311848f851239ae6448a7bdc3d51ef61a2c2da535f8a623d7a98bcd7304724c5c893535d8be6403a9adc0b300163f5a785cf0b0941145628a855c950f18742fe453580162a1a14fc29f0a6a075a9acce370f5a41c28f1c01f23c54d5e0008072a14b14c485247b78f6e1eaa9aac7ad21e94d4e0b68092a5030b64940535182da0252713c03b01b6389a9a7c46702da13429a6c68523f545461ea91509fff302c7ff9042a39708c48e5534b88ce05b408651cb85da472a801c3e720051e6e227879b23353eae1eb8fd308c204d47d54f2b8c320aaa3f7c58707ce171c3f687ef0eaa1e447958fd6a693056405253478fbe084a7c6c0271f1a425283fc23520fd3cc622c8f311c0141fe2c4852320fd4d1675d82611cdd4d0e0928e7b26674ccc38c5341823a42e601390b8a67f1efc5f853379bf6308a7ced33724551fd62c587f51f394cf60138e20a67708d411d8b5a9347148c4d14945a216308a495c945121a06bc4955339818e10c299bc7af2129472e0cf91caa20f116408c82ed033e162c118910717e14cd611b8233194134ce69982129ff708d47fd53339b3a418a4fcc5450c6627e23a5c7310e954cc61708438a65f0f841ef8ba69833045c60c51d786b6475c0a1532d82be49f2978c15925e137962f38de4a5a70194969532b88460e82994c0c302e94c9e089810d025e29fa8a8c691258135f66be922a8cfb19f48a84dcf8bd6373a992c5e50b31317e62f8ccc9237247447f84a91235089616f80e481eb13d438340f181e203d400583c304494c8e04b91b4866f075c7ab8336a643028c20e531fa0ae07cc165531d8d0a13fc8fd531b846e336298bc2ed262d4c666b286e70335317e66c84e518bd4c5e1df83c11c514c563a381b0a62719ac755531187961282987c3e118094c361308ef0890b19ac242473589de1cd2985c1f50b054c2623184d6a06f40ac81b45bb8d220f542dd45ef8bde105a983c36d0bb14c1616482b701c90756147829303a94c0e0a68fe2a603044497fc0a30bf94bf61008ffaa5f7360c321861109414a9e14792a6a5f31c4471952f7833e41728fcd1f90f1a1c4a0fbc04f03ed4bd63728f58a5e71a7454a86c70d92231a978c12f03213eee7dd87a4a5df04a408e8c34a5db11b41e6529ba5364bae3f987ad20854ba609e8354a5cf367424152e59f2e10a41d552a989e64aa2971c12319cd4b860918ccca5bf05340784337866e044296ec3e32122402404452db878611f296cc5870cd2398296bc75504414b562f9841c8deb18a431586f4a5a7395c6ba52d187c63882967c19b0186065a966c31f10d14b2e33192c98d3a1bca3fec7fd00dd4b1e7a18112a54701bc38d87130e0235dc95152c58e461e4406952a3a546021a961c2ed1e3304745dd8f188c4f0acc07346258c4a189c2e152c188c204dc24f4fa7879e13bc7d352bf822e01b295ecd6125054aee08b8fbb1e3149f60229279005a3e14902921124f91c360fe870d221d4ae62088c2e9d47059475152b785da2eea95ac04524f23e0a697c4671a5d485e09892168cab0e3c0978194866b0d9c19a8654a56704c42309202a56304943338e54a55f0f948f9420b949a294410552ad83ea158294dc3e125354aae1c686f4a55304f424e52a785aa0b2a03bc02f00ed4a5e82781f520e930b694b8c2ca54b198c5e052a380123f5a950c0db023602ca94fc4f308b62d3231dc5350c754a7617690508ba7174c2c1529b8b0e171a94cc7a521e94a5e0079060a52b30c426b529389ce491c1f09000a5234254947cff91ed101de1278076a51b18bc31584d4a5172f2c829828f05aa3c422d1c2450cde168a944c2670b16067c75d528782ca3a92942c667178118ee16581df0c76160a941c15920cd4a0678282a70c32127293fc4e1118949f6827880302c638ec82b81f524f735841d55279805a03848f5527786d20e5293ac36904e549ce1c18c8aa4e33614587924ea4df15d41d5526d8b0e0f9c37f526b8b0e0f9c3cc52699ca6493a81ac2450cde40d2933c36d0d71499621088f49613048458452638cba)))) (q (q (q (ReplayFast.packedGroup 6 0x49c6664847887e2362258c3c709a512a625884a910a2129c4234b239646334245fccd919a2139466644a9895212ac45f4d6385b2358aa09c2d906d2358e6b192a6a823023c13852c3846e4b0aa07c36b02e9252e16c894aa81b0b6460c455980aa156260cc18f01c92ce60d281d88edb1db459c812518312ce63b68b3896d72dac0928ce6a6230f2498844b1919622dc2588848929b18a431586ec8fcf25343f38cd4929b19ac3348d08929325344a4890ca81718ac1b692a69ac71784153476d824604643b6494b854e179c052490f929615a4487497d92fa358c4fa540988f611e44555407809e023aa02c2d906ce0a9c2f18a7ea80711dc41e8475107111de42188b308ee232288dc3a7186107ae88d8245048e2d920f3c1eb03cd4a8601084152541500601790729be704546f95347a48e4d1a9ffc59707990cae229832b24114ff63338eaa9a6734cc82153fb87d220149e4842107963bea9fccdb1208d3d4e02083e91ea54fde31f8d510c1a16ca7f6c3e31fda0fe20f3c1e700354fd62478418a7e7195c35953f18846138c22353ef89fe1a1424e502587924092579c803011e013421841b7804601620d9c1b7000a06ca574d3ed15e62ba29f6c1ff03fa2c729f5c5231a0d022e0458d6f043d4fa676487c6a7c732841768c10939b4f8c63649bb93760c244e653e78bee17c423653e585c2191297ec02325f94bb697387e493e70bb4603479b8b1214661f2879a835706ac2fb85f10a324bb24bec9f312f2159c4be49f38ada15ac4f953e398de148c62840e980ae03a29f0c1af195d4f7e15f82b104294f7639f87e8a7b705840b39232a7b317642ea81f50abd3dde1b583949ae33ddc6b890baa79b026c22980212799448e891872aa04300ec81053d784de02527e6c7171c322fd47e653d58c9619c4846d08d1c1926de14782d705950c8e363897e86170c2c191831b136d3bb601d8eec9b13008c6c44ae395c64f4e0fe8af3840632ba571caf303fe2b8a7c0c3d51f0107de10481f690170fbc405449b89e6126a8aac22922a9069e29781a6a7430f649d0429f841e0a7a94fc167253d3ece0078fd28197032c7d94a918ff22a42177c28d05dd12e61f584b880bf008402f4fcd80423f327e7c3cb1f9d4f4632b83cca16f42dc8be8092a79f04b483949d58136046c4ea4faf8e2e38645fa8faf00b14f3620a8ddd0e664a826eec4e71bb9431e01084e701b6431a9e5c81d09a9126e22d849aa79301043538f538bb2175413085431ea54a3e1f2803b09c24a3a9e3cbcb20a63c42458c63311614f1627a8cd0a78705340a884d319a14f062c383eb0b8d4efe5b687a724b546c65b691b09af300040028d78a77b0f849b4c22d1c413c7e0118f1ea6bf14ac9af41a7834e155c9b453bb8d0a481c7c0504b84d2412a9dcc01f1c41208e06d8822a0430f7481053ab84a616da944cdb104e143ee2a98d99217317546d88b0ca103161c8404fdd87de3f724f1c1932512065a4e3c9e1138e1b0c4f149d7824a43ea341c3ff0d051e5612393428d070ebc34183cf1ede33b2341c7950d060f3c4eb8f8520be3a640a690b91a0a4ee460f50b9829a3e141238e7b26861c4c6108d73275540ce09490b893af0f3c4eb8be11edf1064798c415115d275e13089d70f2a1a0c3898dea8f2b0f3c1e88d09075e33cc341879517ce3e1482f8e991a2230940a684db07ca108c79847959a1209847b74683879e0f4c3418b748da730c42fb855e8d070ecc1d783d107a62dc43418f851d322ddc7df84db22411a0e5bc8b7b078e098459383e90f2a2df4369878f0f261e5c70987cb0e52022c0a690330cc6199c3378b7f16ca1a0c1c78b770de6136c227842322531a74259503397822dea369c79516fa0f241e380d3094620145bb8543084240cc2ea8efb0e4e1a745bf87c50cce18cc27486d28f2b44a43ca93baa0670f1c045903310094eee2a2858707ce171a2fdc1510bf542a68548b5aa773091c6fd4cc5847e091c66249fd94ee09ca46ec41516e922a61b483750331229e45489fd114e1b1c46e53b796e2010459353b587b24e1a7f7c2651fde1f72999c1511df235c47f152bf9ed604949994ca38e42328a388c03b23361e5c3888c0a8b9f173c0fa8514a51f4a3c1fa4df9804a38046fc92bea76700948a9d15307f13e063428f80a763448c3dc53af85d64142951c24704ca4a8a4d9c25513654eb67298286a757026c83e53a982662d528f7d1ef02da2cdc02792270125419e0ae9066a74f184432253a582da134a9d1cfed07ed4e8612a93838d0e4122944c2df01cd3d062648f409ffb0f848384eff803e01ca5b4c3d51ff9145e022809483e307c428b855e929f08a494445fb87da108c77f8804882f17ec2f48416925f10546674915929e2534362893e862f245418b892f124e0c2c494492f86360c4449740c5818603140474b3996d2046c59c48a78d7e229a9b5d2f311954da62c8851a8c4f0b143134e29a642419a66dc45b1df6336c7524d6d9b1e40241fe4a7781220dd40474a71897e0f3252bc3d50d0a4122523c11f00d928c620680cb0149021601a80848ebb1844321473f8e7e1d747144855804e4b42125c027049635b41e08e2081e71cdc07947f994e228f43fc8a1707b221545038ecd1b724e440968a4714a64dac518485580ae0aec157828f1b72) (ReplayFast.packedGroup 6 0x5022711c4e11c45324627f8c25182a32445b687a7212a0bf489d8c20a81330946148c911d2b2db474a540587be13947115403848e3882711ce2319214fc61c78ed4a023429480853d5822e048c60a8117180e4a3401291d318423d245b687a721294f0e2c386fea77b42942d953a38c664fc26d4c2651b514e7694681171db6301a9b3c1171839232e012820311962a02953c23f1c414a3608b8125183d490601293bca45b0f442db5209856a0ac40bc51e98b4a16ac1e648118d2220423b8c44f0cce1dc245ec8bd05093a7e3288e9ea1b70afc158821a80ff0f5c03f44cb8996436a8c5c36b02f146261c1823d050d460e1828354a27b163c1e893f6a277116c8c1511f89ba113c803447f89ba113c23f511789ba416a85dc1fd227906de88b81b68993102c264846c91e323c485d40f3a176054422c809b01e61c82878c1372039434621283aaa167118c1e6509f8816172a846c3d91e11420e53b8174a02f0f446c94eef9a720fca3fac54504ce1fd23f7c54504ce1fba23ec44f1dde0c9423e4ff9816236127f5c40708353e2e1ee842309c212d2587cb0f22a93bce01a8d7b1c5a363a3f4c7a70f3f1d548aa4767889e3bcc33384df202e1f9201ec2690fbe1fa471b803d0f3e1d9c3d6880b050e1b248764f558e361c048aa4f4b89ce3892782d0b301c93aa609193669cfb162456c4e4b8fe6326a6edc4eb07f9358e116939d1e911676229811f09ce0fd43d38b6d0f761e64038859d2411331633d85fc8ed3163c2828ad30a1919ce017807885170a2c1af876905351246248867296df1b648234b5f85c21902375c2e10dd61d7259cc3751ded2a661ba922c8537182418f829a95130d346ec4153817a054a309c6131ea903f607e8e1e81a3034484f47ab827e43922e0c42307860f0427087ab0f9612cc2e090951ff20e823d5c7ab212928e62c3851893bf036c41245c78b12150c1f085c693b70a4414a846721a1270622784dd0f85259e00f8959948e255e38b895397ea254604d92a0928f113c8d44879806a21e24a1c0ff02e9205627981651d511936238926c8c4b09cc049408987a644ea01ec3e10b0e1f7c3cf86250fd21d9c6bb82691016363c0448287059e0d8484184af007a193440a490f805a49023ebc50f0f9b1f5c3e6852892170e0c14349098cde2a22479c0251cfa4a8a465cf4b0e1522f63b0889b8eaa3bc244ac59b11271fe452e488f84062dba43ccd77216121c61f193a290df0f8c00f92a2909f223c184889a895313ac633447b89922c32198c8c711920a3e35f88ca830743c4a06828f08f60cfc1a082d91b9a060c031849d0c3a10742048fa28307106423d828f095250347f582d91b9a07040e98183067e0cc403188af118a10cc21f88bd003628c4206905911e5213633389ee906320c46b1882e90930ecc07548478d7e219a408d31122d1188e1168622901f0db435b477d8ffe2d2a30fcc0d1bb62d422f7c6591b2d11de59d811b16e90a3e878847b067a11dc84b861f0efa0b6414787d301ca0e1c2f78d748fa700b43e94809845e2e72400cfed17c91ffe0928c688bff0dac1b485168953184c23d82d9095111de23d82d908ee184c254c8090c8511de16c80e708f63fac1c38183031e203c19e833f06620d04033806508ee3d5c59c810b281612a4953447788f60cf47f5915d031e1df42ff833f06821ffc23b8cc51001203e23d82d910130e3c0724801973a09045af47ff90e221e421f886e8efb5034878847b067e0d0424e9097067a00b43be87d3840e2ce23bec47b067e0d04198828f28163fac0c183871aea0e3c90b84a9a51a18a431784a914722a643e9877c88ef11dca0147d38fa61ffc077883d0d96210a3ffc89b0d9622523e9c8490d96213a3bec841113203bc426436586ca4f52311c22916bd180625891e909a517fe23d8341067a16d223dc2d913b611ec151820701cd11ee6f082d91f1617fc23d940511320b644ed82bf0726063ca02843f112911ee2ff82d913b60afc1c9818f12120e5435e81830c0211ec30383190c96243c407880910021ddc153861d05e6188c21f895323122562311c2d913b60afc1c9818310990bce1b182f28c030b644ed82bf0726063c46488470bff3c1445982d913b60afc1c9818f1e0a22ac48482d913b60afc1ca86bd0726060ca028f0508f218044ab89c106c603bc18c864b1c1a1df440882a70bfe243a300c90908f20b644ed82bf072a1af41c98183280a3c14300890b0c4615b4153861d13bd188e35e84790c02188c3ff87d31126243e18c918a921725444b3836301de0c64325908d2315242688f89db05b20afc1c98189031e3c14725883c8ad715ac48789468ad715ac4848567121515ae2b5856d12854a0629985829c97392c41c50c39086211435f88409ac709ec41649db93b63c146b18399031e062441c8f592185392e21f88409ac70b641478d63058639640724c1987b216ca4edc2d91832276a622c4e11c9531060908c0693b73fac08a8d6306d6504ca0594051e0a0b641c482a71bc24a042f3847713b6042c087905900220f1c03c88f3095233440918b9893b7045494082a30eda3e44a00802f00f2024c4ed4477822a502423b49db93b631043a98bda93b7276c61a4c4189624f0c6228c41188e13947f653c389620f1c08c8cd919a24f0c272884890a3)) (q (ReplayFast.packedGroup 6 0x3aec628819d1dfa084490c8f04959b31f49b48adf159a31541eb8ecd027e3f246038bbb18e1315e3ac808f1c8e4b7a5ddc7af22aa45c4627478185da067c3d387a50e8e1e045dd81b1065309f41944adf98fa4da46328acd15be31566dc8c6e95bf31c456f858b2086447c3d387551eba45542298c571f8e301a56fcc5515bb45543d7c7af07ed2b3656f8add1b720fdc3f48acca7f3103c2e54ed98b1e0f646cc938f1db242942a78c191e4e4fe4938544f86da1b748235023825231623e6d11f18d518d622d90228a1f143c3e68634a89b08bc637544b8cd22f02a24c2572055511e1c18288a88b0e0c4b55415a33631aa3dfcbf10f7e45c29b4cc3918c9408601084e72041467e00f8b4aa2ff4da45a5502181b6408279fd19f1b1130e601d8c390f9d2f360948bcc9db3163c1ea94151e7d3a0e0a6816d1df2301a6edcddb07063a0a587c26703fa08a45874bbd8e222a921a5c34b177911fe30d8ed88173105423f40b58172000c05a4313862a0c4c4214741912e20fc189888c854b0b5c0e482a485e736d413c4117822e1ddc8bf412b81de04ac3a082f2a8872c349e886b68adb233c2b688d2a88300946488072993b113c64e45c780a2413c13085c70755386e1c786f699c7007c70d8efe8e0b3ee45ba467183d2175a304c2b519c50a6e304829b0e0a19c26f6cded0bb150fe1228c6ea87b0adc16183929b03063c6c0543b8c5218ac37753cd9862033c269531780ae0eea972c121262d38d61e58e34a53b0af4972517184564a7289dc13d22e10d7e278913a82a70d7c0a945ef8c5617ba9e4c11b27994b6635e943a9297009496c40c18182252a39ac3cf0e6907de13681f68997102c26540a78e92029a969c3e92791018e03192d2a577009495d4b099ae62c2298bcda1262d4ac601292b0a5cb0ad4972420b8422082a7e7c3c91f9d4eee1ea93baa8770fc47204cdb89e2336a96cc24d25b1482e1e5920aa14f08f4853543982a2301aa1bc339103950d66488b6502322ceaa19c58103b544261179108a60f0da49834477a51a11daa18d2690f5950be02b83b6a85b33341768c1ca7ff2bb40fe8ca0a74b09945f0539d870631626dac2b31b690a6e166829aa66b08b45b8498f84ce263a97cd33516ca08c45ad44a9895231a26cfcd9f090148061f48004a3b7114c9364e2f803e38ba735c62d05860b1c3158e6aa13f3dcc3d25009801606c27e2c67d094139160cf81fd1dd9381e09c90728a73185429c41cd88ca4ffa0dec1bd039a006a6eec2b51c0d2f1e7e28448926f2cfc08d8b8c926724dc184831f126529b615e82af01cd284e230936c9423114c08d8ddc9407105406d84e70891275620c8410929304bc0ae9058890b13ac24247c387a23b82329c81b2012410a2aac2950146172a148c1570aa9072e299802d077a0a440e58687005e16ac2008501097b027c0a5883e84ef14cc5bc41cb8b56072c20089d4839700b429983bd0b5a16ac2d2853304ee280c31683cd0ca2172c23481cb273a25220e5c949052216ac32885ad097a1694299852f039609dc5018a110a0e35441e6862d0b9611a42038653089a1364016801d0cc620ec3e190f71a0a307c57c8d7117c12846500855a940700b400785330b4a16ac1e6865323b527560168533077912f6016800f0a6616942d585ad04ee27541e683bb097a0eaa500d4191ab217524eac62d0b4a16ac1e6865108c6172a4e0c4650b95263e1328be88db312242498f92852318542d685ab0b4a14cc017802d0522003c29783cd0ca62f1c31691da85231a143488291055e0ae48e48a6d14260e545018a1114020e0c4c741cb8a6616b40e58277805a29b450341cb8c9e18ac0e981cb005e0074007852f0a6616942d585ad0c2a172c9008277079a11a436c8b0d178e0de49eb81cb005a14cc4a489c1156a2bec56189d515f127064e0820310c127065f28d0f1ae2308a4a4c02d005e14cc5bc909f15451b6633186870d0a1b6c36e81490eda0c0418b8cd1199e2d944e08401199909de327862b005e004413b8de320761aec78b86870d0a1b749638e4502921db418b894919a509de36c8de9056209da96dc2bf0abe36c2900c62b0bde0f3284fc20303962182536cdb9142e0aec02b82af043629b4116820310a5194e3178653213d446e1ce8f1503b5391615f86a90ab9031e063911a96a30fb42278ed09693466c97c87969337384c3dd84eb0cce4b6c76e48eb87ce391204fd201013e049c5a8444591d61104222899a813f48045a44047808e027a7f5c4672749121e30d84871fd550ae1b58369012550a616681af053522f62c488bca84f070c880542585ba0e52a11c1891dc9508600f87c28ef7116c24f471d8e3a01c23a0c7410ef5507e7cb83aaa28307f401a83e3228150766488b4a867b0b5419e8394a83718b40fa82caa83317540fa85d8a7d7477481d4f638b123d8a951c1f1003549c62c785d49adf34249f58caa84430e0c1159270800b091c13292a30b12001400082211ade1f724eac26513a946ce73781e923652d8e117822d04522d8a8bbd17721e9505e2c783d521122f1c6cc5415a14a3662a09c2510b695036273940b87c63892a04c3df26cf13941fc517189fe45c2808d0111f014516308914499234e746489366a7ab232446386cd114132469ea928d022e301c01281231922) (ReplayFast.packedGroup 6 0x4b461683dd07ee1e9c565830704c52b2e5eb8abf824e20fa55eca4900ba0e7c0ce8c2d214242f2524c05d073e067461690a117a11efe8c98caa80bb0e7c02e819c8f0304fc766405d865230fc02e87bf2019017661c83dd00ba0ca409d8c3f07ae0fdc3d38e130f4a16245e091f50cc6295457d405d80ba30941948c3f07e20e7c3c0856507711e06524832902763e4402e93910f023042524c32902763e4402e87f9187e2afc5648add28b22b2a02ec3f1065230fc02e856518ad0176194805d0f7f00bc747405d81360ca461f805d1d1e007457f8e4519611ebe08c883e894f51ac5f3405d8ff20ca409d8c3f07e20e7c02e912f27220ee4a2c84a70f0232cc6568ca127c6116408c87be894f2c045728a09202250f202ec09b065230fc524805d17a200a47228add15790176524809b065230fc02082650fe21c8439187551c321e444028f3f15ca32cc010805d0b1645c46b6911927fe136425387af19592926194813b14922f4404d8c3f0052391455a4a49a71e1fe471e8caf0fe235dc5248cad0f4a4044a048cb49c7b01048b34785853200a41768d9920a611342a08bf1110a00cc1558e630bce178c2364329873e067405c8c1f1c7a0ca41ee847910e21164a328be0865300ac04d8d0924320a8c6dc807b1d9a333c6558227022a0a641768029033e40bc5f08f851a0a116407b873d0e9a1c043c281b10652087a817c0290082177c1e18bf09c7b02e461c8af89a732b942918afe928f028491940b981720e7c0ce902f1b720f7461287ef00ee3052151c1391c7902e61cf819d07ba34e481780b9201a30945da8f8507ee251c61040b9a05e34e41cf819d07b20a8c7668115176a3e1405c8c20a17b468c55a502f87ba3bb2806cac32346304279fc02920193bb680383f698fb31f487a4eaf80560f646c88eae97e3046404d819f05da1bf439c8bf09b131fc40cf91be8ff71a144a6901085470e7c0ce83dd0ff630b41518d890b16410c58787a71fea30426c4d391185a1e0465993e320a6150444b47818042067c1148d8903fa3bb4385809b0e8e497c60a42a3a72230b45728ac315da049c014829908a60a8c4a78b0085472b949c88aed047a30b45618a0920a615041768781110a43d41fa82a325162bec26c902e8ff71fec79f4c33825a30ca79fc3dd156a3cfc5e847fb87b242f432987fb237542f60208ae500521fc42ef819f0e4235dc2c586fb0f4a2c0404d90f515863e5457d4c57873e0ee23fdc7fb21ea42f42758c57232632b262bc58f18ae3dcc65a87091b1151ae8c98cb0a33b150c8ce546988ca0f32a33c65317cd51967c28d04a8c719bc66c54618fce3432a2fc50f0f9d46ee01d8cb317d20bc46c4450f8f4e16247098d7f178208bc33687a50f1a1e9c3aa850f2375516e12890d498931e9c004945a895b099c76484ad189151766dc8d08a8b71d543cc521987b234228d7c3d50b1e36648449219214a46ba2efc5df0fe13c962c78f24a8b3163c8448ed8a34f3f248d3945780563f7e7ef80451cde09cc54282b303de3c14034543d96062bb40cf8220a34f3a647378fe1234d50ee159931ea68b50f4a1d51358d86235a516c5ff0e1d226e89a8f1e8f5f0f5c348813f0ef5148602382ca851b067c2c4934484c709043aa83dd033e417414682630a4228b22efc22904ca226c390452590e23422290ce6f04c21ebc91544518b320f32131c7551c2609040cf85891afe2f049158ec920ba3fd429085250cca098c22885dea8ab422c73c479984ce3f6a2c6c58d0f31514e227842309660e8434e854324e102d614c80b49b2f42246cb83cca8a30e6445154498fd20fe2197c23d053219ac197539f9b2205126d5c3e31b5546be34885b2833b06746324f6d9eda46ba9c5c4e11c49427e84f91aea6b31944236464d9cc2193438946af845a4e7a330c6af0cc145fe3538504917b090445e4c95993232520cec19d22fe4d629b4c2511e0145fe1ee802522fd4d660ce8b4aa68f02842e54add87ba2b7296fc7a71ac72db43aa8d629e5b08ac133858b1e5948661ea8d99214a51228b3c19f0052026c37e87230fe1447e13280f8a0f309948b3419d98ca42840ce45fb88b217ea5abd2c50fe11cde27291891d020fe207cc2ed08b205447c387210e6e1d545ab80f8a00f1e9c3dd8a10833b06745df4fd58f4e1e943aa8d771b0a00246c74d398fe235dc3d291ae9a6b139c69c91ae98fb20343d24c578b1e4b4a62ac66b09d634d485e4bbb845208ac6274b578016087a56fcef91ae61ee450847efa6b239f223ccec920f106760ce8a3d0fde3a64737814d04c211e41eb8fc91e123b346038227022a04fc5468c6f18b216244f9809b16ad2a367e48fe1008a00ac74c8bcb1b724e3c0ba82b50592031476c938a88f31fbc73782611d3205340158a8d1b2231bc6328c69045e16241ee911f18d63f1c60384531faa1bfc80387df08f21682546cc65033a1fbc1ee8a8d1f8e2b346378c6918b231ac2c48e7d089e3b12566ce9907b2366407f8ecc951b1fbc6038c6907ba316454683d90ee631ba3f7d36915a10c0e32f8302833b2b3463e936918ca31c4568804500561f34636819d07ae3f4c7668c07022a04fc04d8c5913e6315c8b847cd845e1fba0cecc69008a161c0ce8c071f8e1f320cec267045e00ac2c393470ee6114c28e8c59129e))) (q (q (ReplayFast.packedGroup 6 0x4a242eb4b318c162c32558c0db10412abe1cf83ba955b06042004aab9f1e3be2554d27319992a9e50091dd0c161ada136c0451cde3a640158ecd04da03fc0a28f8502be06ac00d8a9d881e0292513d3d315ed28967ca86b702d64f5c4fec015021523d620c88dd107122ee0a5809f123d22e69b78ef890bb010c5b947cf8d4e13d42694751855e0aec10d81d48ca7010c5ef460b857e35646d845ef84a2364a2ddc5ef09a9167609e8387032916367be83cc8ac34adc389455b824a4b8a2a3c9fd012112b66488f2088af14cc22b40438f9e1e9c5b6915b0085115e348941285a70f548e1420584a216ea02ec4570b19010e8508043040a0e7c0ce87cf0f4a1e348d8919b05a5010e021839f033a167402e84ac8a4f0f547924205a14201745ba805d040a16741cf819d008612b429385650b7e06b4a2f452780ba010c1cf819d0b3a149c256c4ad164d081602e8b7b040a40845ba42058086167402e839f033a0f7410284e707ea1e943c6879d0a8e47d470a454789ce0f74a294527a2262de2256ca1714364ad45514205944e289459692b5154d010e02e8b7d040a010c1cf819d1e6e02042ce805d073e12b45518f85008a47d477e9339084622ea256c05d16f6410c3d2878d0f5a1fcc3d3852707ba23d42108c97095a2dda293c05d2346410c3d387a51c261d545ba929324aa2cec5b2822f20a23ee4175894916ed11c609782f9021d0816021839f033a01741028527040a01743e6881316650816102805d073e11c42a38aab1f0a2e8c7dd8423168a22ec06592828a8f01741ee87cf0f4a1e3447a8421192e454a238c59d073e40fc238802d008a46b4956855b0ac24a8c28b85f7058a4d22238c05d0a8d081602e8205008240f45d5847117350816102805d16661f34598420580ba0f74329860b207e2eac5cd87cf25261e9c3d687a5168a1fcc3c6815911ea108425682051745194e02e8f850ca639945cd87cd1739194e5d287cd1745182e02e8aab0a8f1f345564043a4be010c79b45278ca62cc2169c05d07ba1e943c690bd16ed098e00890c0808730e4021421d8b2651a2102c58b04ce3d742e4844d0d3a135a021c0810b360e7c0ce859d00ba46fc13b82631f0a011410e82111dfa035499c91f500ba2df484a859d035a0f743d287a90f1a1e84211929109c21124225885d11720e84021860b05a6151c2938751040917062c5921e890b13fc3fd817d1d3108761318f85090a0f5402e839f175a08745d14263890a0f5402e83dd073e2abc13385c11552474c22d881515420f34131869d0b0a2a742e480b122e1170602e859d04ce0e7c13b84a5084613842e083fd173e1eb47258ab0973f13fc98e919113c91216040805d173e47d45cf805d07ba0e7c5578aa71552059482187a70f5a1eec3f9858b04ce3d747fa85c9089a2a7434e84d71fe6032c27c91b51d2e1054558848515412e7e02e8b9f1cca2df25cfc05d20fa2e7a92fc05d16f947d65938f8516ed16762ce91bf8aca0fc48ddc39f076946c602e8b26a34701745bd4263a3a604c413151678f4e2db46f55153a51e2e8a242c1150909446622f83cca0fb01747328b74a0cf1c445bb500d8a0623127ddc3dd09c217047dd83f49fef13fc93f4f8ba0fa053426a4911a31e4a622cec9110b3a009c11f8ff69e972f9c7c28d108b3b24442ce924119653cde02e839f164e4edc825421d8846138479b8baf0d3e22ec10e88d69e6f13fc342842b916e4644215845d093139962e083dd09ce0fd48c787a48b3b244402e83dd073e454c2ce80271e6e08fc7328f4b1f16500c0ce8f851a1e44646884f4b87ba2bf488c940320193996488859d047e3cdc013915307ba3d2c7c58e2509ce51947324f4b87ba3d2c57c459d9222454c02e83dd195e167488c9129196116761ee839f1956139c1fa87a50f1a1e74833859d28a632b47c2819c8b3b0f741cf8cb10b3a067482f8c10a0cf32ac27383dd20ce2b928a9c91121420f745e89151804e4a9a894c02528053e2e1ee938a9223428402e83dd073e0674593891115460fdc82f8f851d321e9459d8b77029a1e7422c8f8aa233166c3fc91aea17b499464b509f884244a2833c01f22a540366588f3715fd3cce23081311f013b7e09493129da346c48874e45847e009c275940a9c7f3b7c5694e3d9e66443a70ac05d154535b6123871c922301748d18b5a88e704d423940b9826a11841eb9151093e16a471f8f9280bb02e41eb805d026a19cc4884c578f4e2af67098bc0922302e402e8fc91579143e3938265275911ce1eb867286534c847c94263a0ce13cc0ae905901964f2a05cc329017251741314329873e06741948c2d017221c45f040b98172143c239839f033a30b49c393b517ce519c1e4909f1a35143e1cf850f033911c611780410b120f747688fed0fe211c470a450f84c601dc05c8c2d07ba21c43f78bd688e70e7c0ce850f08e6098c05c8c2d025a3e445f3450f84c602e40968f9108e6431c57f4473873e067405c8473185a21c48898ab488e7098c0d680b9185a04b44388c5704ea06b41ee850f07ee1e9c709925517ae263c1278479045e2f04239891098af16fc287c3dd07ee143c55a4add8146044a131c05d073e0674616826321422f82565c41510712926616819c84c7428402e839f033a30b45248abd276a2f9c02e839f033a) (ReplayFast.packedGroup 6 0x328445c8c1089ab135460f8ccf1a0e34349d281ff288e4adc3af44d589aa2ed445c8bd689ab105469a40c78b1e0f341d8804b159a118c27c86a70efe49c40be80c709a92b362c783cd175616cc33a8c3908da102c2ac4a8d88fa0f64766811500560a8c61f93b500b22a3465b8ccd1856348414c809b005210547dd4a8d88fa00ac1518c3f276a016452bcccb19da22e460d447d88fa2f7c23e8acd076232a45b98a4d19f921566ce8e6c88fb11f442a8a5723a62c9c5e88f8d17c5295e42a847d14262a3452b8bd117ae2ed45f58e9526812a365938855959a11f450983b110aa2d148e98bf1195e343c0138a8c97e3474c1f18bf9149a2fc46084c5384ca4b725a2d1d316892fc684a87a51aee457a5a2cb7716b62de4511c4e103fe288c1fe4855959a11f450983b117e24e3c97c83e317f2295c42a8ca118222d1465a4bf9a2a232b25f8d2f916b62de459d81ff17e24e3c5bb4bf187c60544569c2651fe111f623e8ad317c22f445e1c4e7177b3a4c8874b918ab20b2a569c47d07c63db45694b45823a2e42569d151195511f656683b108fa2c9c5ad8b7916fe3a6c0ff8a2288fb11f43c38acd07622c9c5ad8b7916ea28d45bb447d959a0ec423e8b450b1e2c9c5ad8b7916ea4be45b28b3b07c607fc0908c7d20e22ddc3d68ad31773394c789447d88fa3a245a2cb5b16f22dd497c8b65168a2dfa23ecb5b16f22dd497c8b6516ee42540ff84dd0f4e1eb43dd8e530512237423e4acd80b233ac566805916e22f746538027221e2db43d38bb9212a33ba5dcc3d50b1e362c60d82652586474c6654b9187c613944069000959b01645668cea967f095c2da4acd80b22b345b846fb8532048c37d4acd97ba329c7688cec951b1384545c23f2815294615a842c949b07fc6d44a378f4e2db43d28d770eaa35e40374a3583fe43d4511c7ad1ca62886114912c9173026c45c4a1187be0f8c5f748a985da0cb23bfc4f90b1e2b4c353927103ea22a4138432d8456048419692b70efd283e60e8dfb19f522e69d88a108e9700a414c90a70e9602da42ec38f0a051e1e34393f083cf079c10b472582423822385c25123bd1bee80480b684db049c1c1866b1d561e1c197420b80e6009c654409788b22b3202cc0971b7209b4105858f271a0162136c04304162d3c105804304da2e3a329c121167d177e35286ec84db082c0218bbd0416010c5108a23012e4ad45ab8b2a812f025c13644b5839a37bc6c940979426082c021839f012e12d43298a4d14a2177a329c097041612d432983d50d2209548244653873e010c04b820b096a194c51b8a350bbd194e1cf8043012e082c25a83d5199a194c01d80231b3211345f84653941e28342efced9077112d60218b5d154a288459f803b004646bc5c88e91270a1c2a04bc0970416010c42e8c3f178603e60158c3f008a395c546409787aa082c02180f91f2a025c5ab86fa812f0f547ca804319f6010c25a85df18a600ac8ab8227026a025a2efc043169d12d623083e907aa010c9c381311f022d745cb842309c6067c11487f10bbe0994390872507861d543e584b5043e0534175921681f3163c1ea80f9208a010c32986fb9626464c65f465397f2010c60e40f98416010c42e8c3f005626cc66686530456099407c8c068ca7010c105885d0b1e0f548228c3f1905025e01480410ca63f8c390819f04ca1bec0458097203d194e020814d0d36025c6c444ad84aa45a2105c043117209b47dc8bb9095a47c409891bb08c206b41ea858f0a5a14cc2d9820b040a1a2c33c92ff1f2512b654584ad0ca52ee65458bb897f3010479a4bb9808632a471e8bde95173ee445c826d07aa01148298d991d323e14048845f02be2a2c90892791772506c35b9270951722e41368fb91f0a3a640a691ed008608b48dd806b235e2a2c6fd8a3497a73d448d74bb98a4e14bc29b941694af095c52b432b823e0caa566c2ed213122e61cf83b68fbb090c666420b8c5a0b24161862914a2082c94042f182ce2d32136c04319f209b47b8805884db09b402c8f6b0e2e3864021901915ed09b602c8f6b0e2635cc0218bdf04da22e460e426d8086417c63340a7839a365a02cc26d159a2174053805900820fa402187dd0e423cfc04d91931589029e8dd90e9207901668dd83d921d23e547c7802900820fa402187dd05e21c8c57b81fd014e0162566c26d2376010c42e90e900562b347dc82a3199a30748178ca8959b010c9da8c6684db010c1368cf8956f2b347ae8eae84db010c79b8bf904da408481f8bd3156e3fd45dc503f87b2010c81e8c1d18ce4e443c28ccca07b010c654502184da2fe479b804316ba2a9459f8ff583fa026c06d92a10e5a0182136cbf91e6e010c42e83d917be3664757939104d93eee89180b69ebb00ac15183d904da36625fcc0431eba21741ec8f951f7230b455b871117f13ee60218c669f1f010c5738711197d3d760218bdf159a2dca79bd1bb008643a45b94f35a58a3cd2792c81d1fd13b9e1f2842309b64702732c4db08f9392e1c1850f8a1e1f7270ac3e5265535661328229227d2eae8ee8baa80930b141598049014a415a61cc46d0356103c00d4bad94e214225d5d3e708da179c29e4ba594e2510a5d1c64f0db61a5a5cfc6db208d2e7634e8f52968b07fc093944707063b9c197482d829620b4a1388329667)) (q (ReplayFast.packedGroup 6 0x3e4196806f04aa2ef425ac3d90b1e0f34231908909690cb603780f9065a09541ec8d932742163c6cc857521710cb619684c88c3346641fe432d80de0cb407c44dd8b1e154c85c432d87b236649d082550b1e364c82490b90d1a154c2ab853c81f303e4196805901f213748c98bdc89bb016403780f907b21374665819d0f0a306a26ec0f9149201ba264c0c7077103e6063806f07b213747ca861903e603e457683d91f2a3664226859b0ff22be4264823d111607fc6ed8b0291172aec5648b210242315230cc0c700de13741ec8d991f2a014425483bc89bb031c03784dd111607cc10c80f9125608f430c81ff10c124ae5598cd115822b8c1f1815104522b4a0f9c3d91b32163c0f9488b89ba01bc2cd87f9177a06a61ec8d9908d211ac2c78553211242e46f781a91831186655d8b1f223e2b22295c81d22f229fa0d4c67f03523d0a26ec4dd0a3701bc1ec8d9900a212a45de44dd80de166c3fc80c7077a004e1ec8d9908d211ac902858f1eb6154c6f7826f205630649388a7f149a28941ec8d99149a163c2d6867f002513262c7908907b2366423181cd23ee1a9c2ea94190aae09c42fe83690cfe1bbc3078c1881f3132407c806f07b236642c78bbd03e73d6c2a984a903e62cca264c0c700de0f646cc80f900a2283c254c55324e20eac32c84c8863b2ccc0d7c2c5085a156207cc06f018e0f646cc846b0b1e42242cd87f908d206bc037859b0ff203e42c7908907b2366423380c718320c740d48f430cfe185c30c90fb04324f4c4b980af12c90c762c7806f183204541ec8d9908ce166c3fc80c7185a004c33f8619161a14241cc8219095208044b5897712ca0c7462f44a9873207f42548d57288a339a254cc9918c2258c18e896881f3163c844806f07b23664234846b0b361fe406380f90b6e06be6f783bc81f3166c3fc80c701f214ac5a184dc81f303e4037858f21120f646cc84670b361fe40638c1903523d0c33f861921f60864495812d0a1206bc2548c72835f222c42f81af118106a62ab851b03522cca07cc06f07b23664233859b0ff2031c2c78a4d01f216b4009867f0c322b1c586cf5b0aa609bc5869270958f08644954013a1123d0c2ab851b002601e207cc06f07b23664526858f0b361fe40638c190a562d0c07c4a4d81fe200a07cd3d3121901be07c806f195108ce1bc904680df03e45b980f9018e08cc57b81fd004e01bc57b452b8b1e4224298852b0b5e21ae7a18d9890d321a4435830910d901be787806e94271c5c70c8d7a81f3016407c8bc3194d283e10c84dda7a62182196c059018e2bd207cc0c701f2016457a80f9141e0cb42cd87f90b1e2d1407c80c709ba2ad45268afc89bb0cb450980f907aa031c6cc938f089a3e345638b1f1cd209846d6814d1bf103e626e80f917870cb42cd87f90b1e2d145dec0c707792d4e06d90c4968b154c9388db1153f163c84483d5079a43ac852852689bb08cc196859b0ff246bc9e98f46865b0cb4655832d1c862d6a196c0c7153e2be426e8f8d09ba0cb4311c0351e9d0cb6063832d0aca080410c8860865b031c19684dd153e2f84682904f04c2188c743871b1ca62ef426c8e4f004e1a9c9388feb0aa6310c9f692c30502339c1bd86870de52a7e72184dc946b047c2298a9e89bb2dd45a9844f09ba0f7c507832d146a014487a87a50f3a2f0c2a98b4524e12f0e87a87a91c324f4c5404b5389ce0cb451a8a0f16a639cc5bb4b5383fa031c401805116a6217c1de85050aa6131c9384b53818e08642a99271075613345a94b45a13e0eaa55bc421096528d61968a0f0b1e2c9c1f18035232e2de473a826126e5283e0638aa2901b0484406432d865a0164676432d978603e602c8b70818f031c07c832d1952031c1968b73047e319c82f8f851d320534507432d818e03e419680c7156e166c3fc8b4518a2284c902804514692d165a28c511f0a3a64656814d16b632ac60883df09ba08b408f90cb0006438a5a2d05f18a12ade02c832d194d28d68298e99146a3e0a196c0c7065a03e607c8ab6959b420c0474a35a6da117c265830516890cb65668027065a031c51a8f85271e301c63493bf148d28d65668a350b361fe40638bf9221e08fc38d870117e20ec463692050762011474c8f830122341c130819f043e4db417584cb16892fe65668a35018e443c5b687a717e20ec487a8d0e97e348847344acd818e2b347c28b4a959b28d419680c70b361fe45668b4b240a01148298e991f06057c5ba936d08be1174182842d168b4db422e83d50b1e426c7af8f3d0b66412430e825707164ba2566cb4b167602048fa8a8da00e43d251ac19d065a031c02c822916e23a640a68f85183637ec67749b386f64b22196c0c71426417c0ce83b1065a05b4049826118da39a45a5432da0be31a45a58c6b23ce443a063c32d018e319a196c0c7177e0cb4546802b0762031c51a8a1313664e3c1f18c5118da316463581ff047a50e45694a35951a0cb406383b118da0f8c51a8c071dda31a251ac3d91f2a31a46288a3518d52a3654683e3018e31448a880c716952a360638bbe9173009c54544d59f820eaa196c32d018e067223ec2b307250cb602c8cea818f11f41ec802b00f6089c7668115054630fc9da858f151a0ec41e6844d018e13546668bdf285a340c67c8c1d04ca0cb226ac4d51956) (q (ReplayFast.packedGroup 6 0x19c2aa80130a6e012c93c82a70636069c2c785b121fe22541488d75110e0a6a2d8c02d0a6e069c2d7838905351556009804b24f200b418d8537034e163c0348207037622542d881490712011c7a18d670b560b2c2aa81010cc116c6016819109ba0334919455b837e16bc2d685df096b012c18d802d1dd6006c9fc8d9882230a440884393805a0e4c77291ea862b0c5425a441b8dee45fc377438980960c6c775886a85f7228c44b830f11a90af6451913511a90a460089224851f19c46af88a310ee09fc430419399b222fc494828f13d9062e089829102b648ca086c3bd0096004c016810d0b1e064c30982fb23ca0a9c2da85e303860af429580690ada052c0c58189125a4f5433888990d96235217dc02d041a0b6403442bd8c26070c1c44193877a012c18d8013005a04342c782bd0b6a40ac0ee801905f6052c0a482930326044217dc5b520563e4c14d42bd80260ef4016804b021a163c20d820d0372156c15e81490b62011c323867105f620ca2adc3990f0a509215ec29b002606e410681f9005a012c18d81a70b1e011c775923305f613740879059078e3d0c2d9860d057a1b34882809f175a20b441b88350612249a15eccd9057a4d8a20dc22700260ef4016804b0636043403481db034a23dc25e80630ada03842ad892d0f0a20fc36694370d623904190841a8dc320dc42086c710891b3636688a28db71cbc66646cd91a61b1c46b467f911621b4966887a8ceb229c4198cd88ce3336432dc8d511a61b344514609857a336217dc52b0cb60beca0c8dce871315b42ad883e8327163c26e815d02b2411ca0c8df10bb104360c983bd00ce0ef4009802d0326163c844890f097a037c0868e590306492a086c19300260ef425e858f211204340a4818b02fa0e2433f867512c9043600983bd032612f448781a7021a258c14d410d8096243c2c79089211e3b540868613037a1bbc6b086a90ab235d2086c58f005a4224149890f021a0a6a112c60904490e2684786f70de6184c35486a504c64c9a14dc76d107d064e2c790890026064c33f8675077a00b40258069041a081c20c84bd05262ccc1d383890ce20a6c6f886dd1fd10e2610691e5009600b42c79089034e05242d88eeb205607742fe801908210a6e33f858f0ce2066c6f886db1fd107b618888688327163c8448013211e16d411383bd005a012c034820d040e3bac0e281b903860a6c1498b330b7a1b840cc8193071207b402381488dc3163c009820d040e2ccc2de877f09b21b840c8811502920404419841a8dc31b8c6f645bd89ba23e214dc013038606e40168eeb040e08342c7809f029625cc4c585bd0bc614ac14d870f0dc20da42ec429b8d7a004c0d6859b0535262e37b86ed0d521c3a4b9c58f21121da42828b390d4e0c2a2adc55b16d525a637986f70d5231e243cc99113160c244ca45b18b1e16c443c81c492cb069c2c7890f1e8617f42958adc8ab7156c0938b9a92c7163c844867f0cea3d0c2959300926b0ff4666487982060f32088ce8b0226207429585d905f609c2086c04b063600b42c79103021a098c91984dd10f2043a086c10d02223a2c6f88f24921b24d4486827d124924ce40e91790a81106e6668cd107be106c1fa492d975e355c7218d4c925322fc4f74927917e24fa46cc933124e24b418789289133226446c830f114924ae0c98f770335211e432884710c522461bc9442862b390418a488b84563362442c46524a1106e3d38b6d00e22d92189ccd908360c4a18fc16b27ad0c6e31791fc86230c6c18890be8637221418d889085270a4c95a4315862a26ec4e2431591160c7c18a89bc911726d418789b8910f137484492c710f30bec29541bd837a16d22b6c56d10c1213e8ec9187099a5062421d41904e2176225ac4b5199920ce443884f061e0c7c44244b5896a3342374c6f70d4a3ca2338c19303221ba45d18670895312a4666431390660c4c41a4785871249dc1b68fe88ce349dc2ec429b906620d442188371266192c14d465389ba1ac418544dd86f20dd42ec41eda11250941c88e5903da19c220dc4dd08362e8226ec129023a311a25ac6f719b213949ea44a9a5de194c5c6447b9e86043220dc121168d0c2e2ea83a709ad0af60918127174107ce43c8712818f1e9c3d28b6d1aee42c4000803500da2a82042c37b06162632037c11507be05341fa87a70f4a2db46bb8e11010a2c92009c01300b233ac03783d90b1e3664063938f08ba2ef42a992711b620af454f41a984ca0ee2063c06f07b23664063858f177a154c9388db1035209549d08d9309ba11ec5d28531096a118c20d8a6d0afa10e20d4c06f177a0f646cc81a9095201440f941a98b1e154c6d883d91b32119c23481a9057b0af415d8986877300d41f68d7b1c5a021a009c01300de0ee42cd87f928b10ee606383b900de004c9c7859b0ff20f642c78d9908ba2ef426e908926be149a07cc22b223d004e02c80f9194e01bc00993a104aa166c3fc83d91b322ef425a84dc802703e402c8013194d15be01a83e3272a43d2264c65f14fd004e2cd87f900de0f642648f95177a004c0f9451b85da26fa264c4c9018e03e457244c980de166c3fc84c90353004c0d481f280270f646cc8051002612a2264c4c901f232bc5e88021272d132603780f918a230b428d432d83fe15ba07cc59b0ff2) (ReplayFast.packedGroup 6 0xc6c02383d50b1e069c79e83cd014f117c22e85cb0b65028645f89350f4e2db45b2943500e1018e983884280a7117420e40478026163c02383bd014e516c0298063014216c414d40a18026516c286802d04a24834025831b034e028435881d5020217f4212914882030944150868d06a60dc430040a18026516c28680a1041a00b4128920d0fa6012c18d81a7059616d4346867b0bfa118c2de40a1802600b4128920d0096069c38581d7054201a40728e0f085216ec2ad40638026011c053945b00a6018c28483bd020202841608161118e019c21e842d080a110a0b0c0a105620b0402983bd0096004c0169248814304040098047014e516c02980630a120ef40168251241a1f4c025831b034e166c2df81612466059c2da868d0cf617f4050902b13a9059e02581ad019e0e9ca0888c3118e230444081e50ace180c2a441618026011c053945b00a6018c28483bd005a094490687d300960c6c0d3870b03ae3d5c16582a126f601a406185b5069a11ec29d41018026011c12880a728b616ba029c013077a00b40238251014e48343e9945b00960c6c0d38101083216bc17881bb02ce35d4165816100a602842ef41678d62059c0ea85fd084a4c220eac58f0cf60bdc44241018202004c1de80a7008e09441c3945b1a96012c18d80130fa600b49068d750832390428184428203004c02380a728b6140c08041bb85421a3431041018026011c053945b04a20ef40dd8101005a012c18d82930fa6163c20c8067033237c421c83a71aa617720ddc0130202011c053945b1b5d05de1168b7e821b266447641018026029c02382510b1e16dc1e38013077a029c023802d083209440eb82a11eae012c18d920d034e163c08081770cf617f40868db082ef004c0539413008d04061de8013008e0944053804b002600b418d87d3241a35d403440a7877a04040bb80130a6e069c2c7830b014d05de0dd8013077a040402382512706163c0bb81d5041a0a6e983839a83ab004c023825102024e0c0dd853702ee2d7c2c781d505820ac41b683690bba10641d3829a80c7018c1c4840d19050e4e6359439177d0756009804704a20ef401681d502024e0c29b817716be06ec284804b063637741cd82df1b320c9c2e5840b080e10e2193c5f311fa0c9a185c02d1dd50a6e28480e5087106ee1de8101008e0a6c009802d00960c6c128830b0376163c2dc867b09690c2e128858f03aa17641e6429b808e04041de8177002600b4025831b05260e1c128858f072616e20bbc013008e094408093830a06004c023825102020ef42c785b90cf605dc0dd84b482ef011c080801304a24e0c338410180260ef4025831b005a011c2c783c70b56395c080817709861da428686a728320a6c1858fb51be10a6e08083bd02ee004c02383c70b5600b40258e570986143429b838d0536106a261c53700960c6c0168251034e163c261930701be061c034830b1ace48cc35693468987012c18d84c30392359c1a9835b03020c2c32989471b95130e025831b005a01a432981851aea0c2c261855885e3083414e838b01c20ba20bbc3bd020216ac0098537008e163c0bb85550c8a0bc49838e4d073516f621480a113a90bc600985ab07b20f1c29b8251034e16f40e482f08b7b012c016806901ca156e21490ce8aab004c02383bd020205dc016804b0b560f6429b8251034e083414e8eb705e30d6c1a9841923ae050c25890d91b9505de016804b1cae0f1c18d878705e215546a886ad0b9610942ac84d11aea156c0b0923305960e2c1744101808e04040bb885d0a0905de00985370dc60ef4322858f02024c1c016804b1cae16ac1e3831b0e1e0e6c37681770d4a16f2387c0130a6e1b8c02383bd0c8a163c0809307005a012c72b831b04a20e3c72086138c26037e06f818321fe35d2371c101008e0b841c6838b05be390428486138832110e4f689d9088623ea080c013077a00b40258e570b560f1c29b831b0c26191408085030dde05dc35286a90b7b106400c81a50b963e6416541018026011c1de804b0b560f6412885bd0dc607246b3835306b604040a146e3802614dc30980470c8a16ac37b86719c8219822dec0130a6e184c02383bd0c8a16ac37b8e410096163c3308d671ac20eac03385bd03311986128827e8c270ef402580130c2649e4282461380260ef42d5802d0a6e184c14d86f684ff272c4cf827f12ed184e00983bd008e09442d5829d06a60ac41ec804b063600b42c78dd310860a4c8eb88028bbf163c84485b50d1a33122ecc463138116c616e870a8b5f1fdc6d781d68aff050c41f455b853a07040e98ef68aab0f1c2c79419096217647f98df08a77187c41e4411952a4bcc9b586d111b5103626f8c808727475442143899932139464642a7a08e0ddc86d811084f71fdc70581d682ef1a9435485cb1f2e006c050840d17210446430887704f6220a086c3a7082103464f889ef0d86272a023c0131b72011a031cc951a05011e08680130a6e0ef4016829b0096163c0888177260e0e4c93c8395008e063c01685370536012c18d80630ab643fa023c013009600b418d806903762254919804702921db420c80d11075044608683bd022212f214dc53b009615fc034411180960c6c009802d0a6e069c2c7829324f20a9c2aa829b029205f41c483c70b5e019c088429b8aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83e34f83df09ca09a41fc87ad0fe644720edc1bd03261af42cd87f900b2076c9c883df09ca0fe43d387ad0eaa394c1078383249d083e8aa8bce83b70f649c882690d3e0f7c0ed873704d2333c8bb90f5182a1e949c38d771b662bb20edc4e51956328487a87b722c106f60c986bd0b361fe402c801319660f7c9c88cd7131e1cda0c9c6bd0b361fe402c8013037a076c0c98b2f16c208a47ea91fe83271af42cd87f900b2064c0de801303b6083c5ea8f55221d083e1f086bd002609a4656823f221e45b438d8e5323120a1c45f86cf0d2209d44d741db998e2e9c60284ed117106f635e859b0ff2016400984e507be06f4a2480130d7a166c3fc8059037a2d6c1ef84e525be0fe20dec3df09ca32cc0de84e511722df20e1c7e9239d07062c58910837b45b459a41938d7a166c3fc805900264b6487983f90f4e2db40c98b77221e32b20c9d2d900261af42cd87f900b2064c87983f90f5a1fcc009898f20c9064e5be8be91a163914659410d8b1609ac7b380b181621722080c96b0646260a06fcd51114d01666dc8058815f1114086405980b2064a050c60d080e09ea02cc05901be028408080131bc606f46f084bd091e124c41f888d015e22ba06fc0590142040400980de837b004c02c8de301421b34080c101037a08446c18f59053506f66e882f6820300b429985ad1abe37a43fb8100830716442b140a1802609d40c18059063a1a440098de3037a089c0e08de1066a1b9c25e8493030e485c3a080a083830ef402c801304ea378c36680c7041e360a0dec3bd0a66016418e86910026378c0de8de1066a075c107839506d6485c20384bd092650d441f41bd880e1b32087c12f021d037e6f180de80b3016400982750305016600980590a660c741ea85b327e60f2c0e081bd11aa235c35f86c111a61bac46241c184ea196c0c5c581018d060e9228d1e818f2184451827d11050166063805902763e4202cc0590769029e1ea83cb014d016602c818b0026031c0e083bd1b6a0f54025802d24f20e5416081c300d206240c78183093a446c6e083aa8387071c0dc85b30036145493d41c19b6a004c13c83d50b6a481c2dc852f1e2a164c0de83fb0756012c6db8110837b12640c684a08317062c0c9c0131a06347c5bf90f30d5d062e32d83b5002606f41de41018f6649e206fc5030979031e1da8db900b2004c06392671a960ef402580df24f23904281839503260b041b3810103864e22080c02d00d2060c9c440df877a012c0098059018e352c2da9207063649e428180df237a0fd41ca83ab06ce35840c5814881bf16d429b852f005a004c9338059020201a400c81c103120e5c06f847b06ce0c4c48a84a91646139419840c7818e18a431588a714f5031e02c8013018e0ef401681bd051e06e40e1820d040e140c18a81db06e2019c0cc428f802609d472085031102228413e885e83b714842a041c989920f320decd511b5e1fdc016804b03b60e7431f86470756179c52840c78b6a14dc02c828f018e382c152865b0cfd031e0098275022101661da80590636012c1de405984a216d429b9207002601641ea9169027a4c447be8593093e102413a80c707160e1c0c393271f2e0c147d18358818f0d6c0e4811080b309442da853700b22d7c1c38e410a06184c1de405984a216d429780131c82140c1de804b0cc234fc93d8d66808f3e141db40138026031c023859b00b20a8420681bd041112f646288d30d8a235a25ad263126511fea2c8bd288870594741443d84521fd2213cd510b5d106e29985ee87f718bc23f4337808a3bf2037d13d00dd0bfe90892b4859b0f74508428b87ae4862102c2cd0515069e35e87e682cf203c03140c7802601bc29990e900b2011c2c781670a4e08140638ceb19ee2f745b883e304ca35741fd416780b2011c009806f21d2059c0638ceb17ba2dc466581a707c61c720b3c06f002614cc206821100b2011c874825126d20bfc1a6902b066e059c99a891e881b011c1db44079eb2360c10781d687eb0e6416e806712550e262f285f10d2d0c762818e4111890c2e1bb809285ef00b43fb8de91f360b9c03442f187b24eaa164c58f1b322cc450042a18ff229f214dcf9b24f10a4e0a488d88413067463a41e582ca4a520eac045011e29dc01682b50592031406681b9189906f62c790892569069e5b8812919d9059e6488b8302362cf2063c22b045a2d9a037c0470769015620785fc808f004c2cd804700aa224c2a992710c9e163c6d890890a66069c037929d0d4e077c2c18f590c1a3e6c86885fc80df163c2a98db124e242242998f5b034e411c5cf8b6f0dba174c374820f03be109ca0f40558b36224c023858f002614cc2d983d5078e154c9389369103a36c484490e900aa4a7435381df0b063d641318f9b0756354c089876d029220fa02ac0470b1e004c29985b307aa3c041138f5b0aa649c49b4881d1b62422413090e90762069c0b386a503762ccc159820900aa15642c18d611c3a1b7c74581bd003a20cc6e38ccd19a20f7c2708e25097a33441ef83f50332066c08a806f018e2a6a0ddc55300a207dc1d58d61038a160c31e86370596109c2fe41678aa636c435b85f30bc60c742a98db100a207dc1d589871ac20ad40e29398808f004c1de802d1dd6011a0b0cdc50931040693c802d1ee9011e00983bd0096) (ReplayFast.packedGroup 6 0xcc40218ced0b7616c42b38be1185a200c60f80771c3e2c2c66745b1995616c445e81fd15f116ee130904f274916c60218ced07be138487083b11add15267f68bdc893b02ec22780fd07be1522146c2eb052e04e41aa40fd8a4e33e414680fd18ce30b460e8077199a091409087730106413c318880281fb0a3407e8af719f2149c05d8ca918ce09046168c1d0b121e6c675904f100609840a68ef126f21d62146c0fd15ee33e405d83b717bd03f629380bb19f203f4633844f14c201dc666828d17be160417f8083206a3402146c44f07da01dc24e8ccc81fb33e407e83b1051916ae20a827513550a366548241089e33f429185ab07820fb42cf8bdf0fbe39bc6d0930c81fb32a41208cf9089e33ac1f2828d01fa2f7a146c3e5089e0a322d5cca919fa148c7f245559d92328a1b6c6f706da1bb2293c5270aaa02ec2d585af80862dc22d5c3df0086168e88b8cec8b034cb4401456789c23fb22aac527017615542ad8b748aab155429380bb07be091c2b3855b267a32aa2b3c24707be156c5318c6903aa00145f045558a4e02ec1ef85670aaa2dd22b3c0bb0a4e0f7c2ad8af9003e388a2adc3df0aab113c2a4d1a921e9145628a93c28a772dcc05f8bde8a4f02ec5b98521a57e33e228bc05120ea4a5c93d8e8a8a2b202c2578fdc8a1b13848b6450ba12a07f48cc450989fe2312282cfbf15e51326270822f04ba267a261c3df097b459c1fc44bb87be44a225cc6631365128627f813d071e056c8a290ae893f080c7878efe893b16247628e7c88f73ef44a8444595562542206c6f70de600fc352918285eb04a487c8bcc82b713fc3448e1a821f056c17a810e881317fca1144078a4642aa1fac73f0f2d0ede01a8b50873b161c8c7436ba27633320cdc4ff027a0e3c34492cf03361bdc17380e6864307f454042efa19a375207ec589033e099475d40bf87da001205dcd11017e31ac05d8cfb06d6343c1ce8397008630b41778a6b19de2bec827880300ee3084682820302be058c668812110c220fc0f4817f01fa26dc190436b817e33ec02180bb06d6343a1cec39d07e902fe67d8c6b0176101c68883b700ee33441228c3f008602fc9ba81d5072d101e6888cfb18d610240218cef16ee091c533840703ab49f40ea8876881302ec1dbc0eb076d101e1b38be2876f343c1db88ce817f334469580bf0fdd100e00492d687eb03ac10c8979076f148c656439d840607fc575436b96ee091c6778afb2222369c9108be286cf0f8c00240bb9a2233ec021836718d602ec1cb82ef987e3a3c6778afb005e413c65682cd84c207f445e40bb99f602ec1b583b1059902ee67d804306ce31ac5bb8d1519de0ec457d8dd516da1e9c38d87011ca638dc505801f008633bc02884ff048e29a48f1940305fa344c1df83c10f16154c2cf86630c0a0eac8e28c21017642bc0488ead19a102ee2108413080a10b405d815f1b5a09847ed82cf0446002c0d081a308060bba1b3cd1106ce33ec1cbc87117c50d9e67d836718d634140218cef07622bec61693c9184106ce2d1874f03650d9e1b38d1086d72ddc1238afb003e4b445f1436799f60d9c5bb8d0515f64efc6ea4367876233ec0218cee859b010c5f782cd000a2e1219ac24723c50cc62828c4511890c8e05b831d8e66120a18ac25b10ed0c4e10182f784ca0a14786876285e73a647848fe11f9207540ba42a5a2963752150c24711e50a6e71b8bc0851f099c1168d6319c908460868c6b042204346334289a7e61acc32c83cc84230434108427d8a162312108c6bd0a161394462419380a21a7c1ef84e50f4a084425c879d04c2150c6d684bb075504360c9810d19f509e6121811d00e61c6c3809170821b064c0868279185a09f45bb427984f2064c009827d051233441c18cd1051e3344a189042851f2e9c625813b0f5d0a269c88b7681e3047411b82ed258601cc130871b0e26145c3808d73029a03c213ec193002609ee87986af1a2509e60c98cfb021a09e40c980131a2630b45bb92df04f509e60c98cfb0026064c13c8cd121e6344c96c8d05184219ac22981210902449c3dc427ba1e640e4682427983264e445bb8193002643cc96c905b1a0909b613380b0847b1eec40c4193821a1af400981930d7245f40e181631b5a0eda0c9d1d10325084602884e507d61a7c3d687a509721fcc3ce854319360eac1e18ab683b70bb44e141c38d7245f40b185168327004c680810d002613941ef8193038645b40ed420f8d7a40320edccd716fa0e0c6168c2705da225c6eb88a283870f7c2728cb319ae36e47548b7c83270f7c272801327224ecc5be410d832633ec0c9810d03861a7c13386bd00264e44666838303b645f417989d283b726c493389a8838704340c986bd00262a5c5fe805907da330c0e18c3f27222c5c666803503fa0e0c11e8fee8387004c6a0939104da3332058c58b01624552086c1c307d61a7c0c986bd0b36224c5b98bdf00b2043465441c3832606f60098d0083271af4009859b0ff201640c981bd038630fc9c88cd11a260e0c0ed8bd5157208f40fe82891d02410a0edc26927262bac8c4879f0ec1070e0de86bd0b361fe402c80131a26076c60081c317a9076e00981bd1a2609a413a8882837b064c35e859b0ff2016427283df037a076c61f9391041e08441c1943107f108465e78b0f1565)) (q (ReplayFast.packedGroup 6 0x45b43d387a516da01646f981ea80b3016465a41eb80860f542cd87f909fe1a147c0894d238a029c1ba8c1117a2268465041db87c64c3a0bdc053002605ec0cdcbe302f2344a0bdc15100a6004c270817b25be0ff20bdd2bf1a1505ce5e8817919650546029815102f605cc2cd88931a06298480884ff0d0a045409e8131183a066c04d8ccd04860094530859b11260f546548b3f0532429424c8413016e1cc438c820a8337121419b417b99f6014c0a8817b07aa33f468184ff0d0a12848e28ccd183a11641da88030b0205346548b3f1c02147439e874d214d05ee0298151037a33f467c84db0832049420a893b0f7a276487b8cea82a3014c681815102e62f7c0de8cfb04d213fc1ea8685238a25342cd8893183a404408a813d0fba428a0bcc26907de162c1168d630ffa1c842934151802605cc6808bdf19f613fc1ea8685238a25342cd8cfd02a2224c60e80a701f20daa0a8c26907de32a460e823f03fe05447f841738a4233ea08ec1250246333a07ec0430b4633ba078c35506ae094415440bb86da4df202ed3571ed1014e05d80fd00ba3474078811d00a631ba095c1ff0b61014e237828b215e056c89d861100a5047605d80fd00ba34740788c6f08de0a2c60440f198de03c43448cff16f60f7c27f813d071e1bcc08e91090ace33fc0218cf307be2a440b98be703aa04aa0b9c2651aba425208ecb7b2212056c857861119fe0474095d3b915fd047682f8e2917ce053462940f198de13fc0f58cff04ba143a02ec0fd01760174078811d025605e40bd8c73033645640ce8ad118a207f48028b0f117a31b4638826102e5066e344915907be0f5c96084d907f21ea470c8ad1064231420bdc11d02f202ec0bd8c0708b20f7c23c417b82f20474078805d01fa02ec0958ad1033a08bc2c4817b18e2099c84a8fff08061e9a0bdc46107ae04d47d9831f1f5235849304179823a319a0b9c0510aa636b41d585db06f248a2095c17902e5047607e80f107ae017409d811d025619cc0bd8b03196a07f40218cf7032b413c13088bc82f7066c517412b823a02ec1ef80fd01e2097c0ed8331060e04ec1eb806b08de265c27f913b215e1a241c7815b08be11744a686f30c2217f40bd898f04ea40ec78b89af124a269c4aa864b025505ee857861107ae44ec22f838f0d1213fc8ac813b0d520c141aa909705b60654322817b213a0b146f841db84be047405d83df03b60cc66148beb08b205442aa41db84be047405d80fd09fe076c4c7827509c226b20edc4ff096a21c45eb8bb509c2076a194cca717ba42ec67a425f823a03f407883d700ba118412f9159227632d45818beb0482450212fc11d00ba02ec1ef825f16062fac66c8035048a0cc212fc0fd065203c208ec0fd01e204ec1eb805d1a0619cc77a819b04b103c608e8b4b017612ec078411d81e202ec02e80fd023a103412f83df09562cec22c8478895732441ef8d6c84bf04f4230815924064a0c175910904be2c0c5bf8589008633dc6ea8dad0e360984836425f89fe097a206c0f101760f7c02e81eb081a2c0c9dc8b7e881b03f427f80f1099202ea0ddcc1b246233d208ec0f101fa02ec1ef8ff716fe00145f540f180ba03f405d8d0318ce14ec57b8b73048e3a1c38d87f30e26297453084ff01e212ac60e811d0d120e3c379869d0b124abc67581bb1a020fac90f41bb8d1213fc1c786f3027a1aa43528305081a264c1aa852d039e06ea08ecc1d08b22bdc5b982471d0e1c4c6b9871b0e02333408e942d21cd12ae27f853b026211840ac92032506097c5b98247199a048c12e881d11fe2474255892081e313fc29d8af716e6091c743871b0e0203c418a813d0add0c566548b73048e50b497b40f195ee32a40fe84ff16e604c40ac928301e2097e0ad865505ce23ba078cccd04be048c48991011209017607e805d187e28f418a83d705e603c407e805d187e02ec2708fed177d017607880bb01fa14341ef84e107f21e9c7098307098643845e0860500862dc450a8a1908de0ec45bc851f07be017422a8ec88b7b481452c45bb800a2f72286c1eb1da50c5607e923f26760c520b9c1730726212a1bac13d07be13fc8578689071e056c30886f31e2e0d5416d864507622dc42868ca681e302ec07e8d030b762f7c633804514c230fc5b9824706ea3334078858105fe33ac68085870b7a3bf499c842302464aec49e8131183916f62c083b481e330fc5b9824706ea13fc0784375987e2dcc27f813d071e065c0a681591bf63072078cc3f16e632a40138ccd06ea03c460e4375995230fc5b9813102b20dd494145bb98ce02ec1f680fd187e00145b9456f8d120e3c379856784b635a41ab450f89c2267a1bac23f199a097c0918d61123505e67e9802f07ae3f4c09a801100fa407434d920902f20b1410a825906664614063417982f2462c9ef8375018d0ca609d83d709fe118481391c50d020ca2198c7eb1b1a143c390830f157903f605d80fd1a120cc42b38be718de33fc57f83df20e21e9c5b6856f185a3bb4612456f96f64424743456799fe3424198856f15fd0cc62b3833119fd159e67f856717ce342482f8a8d1849159e637804319e6159c2d8c3b11a2d159e68490950f4a288c658856716f601dc66a880d184a04b455f4567a57e3422293c0011b1d12768ce84b281fb02ec29380fd093a) (ReplayFast.packedGroup 6 0x3e140c7804304ea220c132826717e5063e01f8001021a004c7c28bdf1a0209a420c85ab19f105ee4a48c90825718cc29189f4807f05ec61f800103aa000401f818f02f630fc68484eb0d7a32c40958be7185a3e146128503034e04e408d893e825730fc68483e3008640e467987ad1ca604ac510418f800205ec61f818f03ab01dc0ea41a78d7a390428181a6831f00fc000817b187e1af40f5824b0096063c73983b11c82140c0758a77034e27ac09c915d1ade097c426418f83d630fc5e88be109d6199c0c781391d9a0f245e087df0fc636843d8922b04c2263c1d885d7215a2f942a1832c831f012c61f802b0d7a2f5c34c81a7070627440c78db500d20ec47c4424b987e1af412580451f0a390428181a70272457453b8e991f7e279412f89ef0cce33b42118d0484bf1af498c90ef208e10420d3c6bd034e1a644f7424b987e2f845ee84eb0cce0f7462b83f283d713b47f641d58d7a069c75a417b807e00040bd8a9103d6010c67983b1008633cc35e8d170c663a6c125825f03aa2f9a12fca3716f5092e113842711a507ae0bd803f00022dec658802709da45b454583df1e9505ee01f800103d605ec12583b10b5d092e27683b51fda1604593417b800207ac0bd824b07622dc2125c043007d05ee5ad86bd16f203ac854817a83d700fc00091671d35070e09286671cf64ac438c83c325cd00fe67f803f187e000435e8cf90cce13a420c8415038627844ec813922ba0cec281893b12920a2a0e1c6bd199a1a6433489e0807f33fc01f8b73048e2f7c0e183b10b0233f40758ca904b6268a0e1c03f16e607ac0008bdf048e3e1467d934319f204f453086bd19d6108c125825b05fe34040e182670d3e27a44d88fd10861092e48f899d257a32420f5c03f16e6091c0008ccd17be29844a58d251a021c6c17f905f0e020c5201fcb73007e000435e82470542198c3338cf9027a361c38d8e530e0209940028aef050e0fb4175837b0d9e33ec1aa84f31eb24f520bdc633080e36bc4fa405989d24ac41e19084807f2dcc0008ccd0cd20a82000c03f000230fc20c8f311a1900fe01f801300b23e14036c275131e220a01fc05909f2000461f817b1f0a00fc20c82db17c100fe02c8001187e05ec27c81eb0a49000602c824b00022dfc0098f8517d605e468f400180b213e40bd824b00263e140008b7d164e07ac1348b7523a60f5422d868516ca1aac8e282750a822cec17689a680030164125817b066e0ec40098f85000249045f4400189f242443d38b6d04be09a48258d5d0002089c036811527760474343838f06b600fc37b425f804a390c0368d0b022a097a19bc17b00862dc40bd80430496004c02c8f8517ba0f8c3578331808633d2125c17b00b2092c5bd84a51e9600941f191091c41092e0bd80591f0a092c5bf82471b562faa125c05902f63e1412582a390e22c9a125c17b008601641518f8506620cdc1b380251bd61c6c5b68e370f4e092c1d88be484973e14515804b0636116c12384f92086092c1fb82fd17d22f441e090dd06be3a9431a93db0b3e198c12e851d02c2075a19bcf8506490cc61238dab17c10c965ee83e30b750a8e0bd8059064a34742378415083213e4151432582f601647c2833116fe091c1928bea8663016427c846f08320b6c0bd4325804a503216dc4150547139c4ec427b87160e1c16541eb89ce23120bdc1eb04f600ac15193b5002630fc67c8ccd02f6340213dc27b1a050aa629190a703fe1d2c3a287470f1a1f6c40284350ae109ee02c84f903d630fc13d8139071e0c8467c8c3f0832105441c828b8236307213dc05903d630fc67c8f8504f6214420a8ccd19fe2f7c60e866f08a6120c14587c084f713e4096938702ba416440e84b084bf116c7c041eb96e601640f58f8517be004c0bc8d0083d72dcc681805904f6097c6a78f8503d5097e02c825f00b209ec19282db19220aa438d8dea864b3334091824709f201c438d8e371ca61fcc68082692102202c25c82868643057418fc12f032d0b6e1c7824709f201c438d8e370fe6340484092cb10150aa6380894905d62bba13dccff0552016413d838f1daa1a2467c427b80b23e145ef8059048e3a2413d871b288109ee38080591d1209ea154c0591f0a0aa41c78ed50cc633fc1508bde855333fc02c8f8517be3334121846f00b23a2425480710e360a2e380827ba85a2bba12fcf8517bd082e192828683d705e45fd419b985e210a02cc053002601641ec8ecd005630fc0cd81eb1ede491468541eb809609d4401907502fa07a4034419b80a6066c02c83d91d9a04e461f93b50086295a0cdc053002601641ec8ecd0272333461f93b51a0233e40bdcc1d02a3026c87e40fd804e463202cc15100b2014c07e817b07aa2dfc5bb84ff0d0a13841d88b71084610aa0bdc05900a6004c07e8b7d16ee07045ba415180b2014c00980fd16fe2df45bb84e102a205ec1ea84ff0d0a12848e29435076a24fc401858102fe2cfc9f586f282f72ddc270932f16ea23742278eef20be11da0a8c4e1164e0ff413487a51aee3e1c59d8f330e0903f65b9805980a603f402c8151002643cc0bd8ff704f505ee0218cf722a2160465a40fd80b205440298013083243cc07e88af1006417c0128477107e432c0be8441105501660a8805302f6004c0cd801321e6166c3fc84e1212a))) (q (q (ReplayFast.packedGroup 6 0x32cc6ea855316da1e9c84a8e9b195a3a8c65a435b806206560fe819483270f8428740b187c2064c9b34031808602c40188af48163010c0188cf3008600c41f8801319ea0d6c6dc80b086b700c4021832d961e329a058c03100860fc45b8801319ea0f8499a93b8806300c40588afe84fb07fc13e40b1865a36e4058803107e2004c55a8b011d3a2b92196c0b100620fc40098179956a2a8c0bc8b00816300c40588afe84fb067c1149380816309f4018835b1b720fc40098b0104ce0cb457d83e115ca455411480b10e02368434e869f0f5a1d7c5818685050e0ff41bd84d90de50d6e018827d1b722be41968afb07e2004c5808ae522aa1c049aa432d9ce62b4213ec03104fa2bfa078c2b301e109f61f8801315464904580421f840613520f9c3a71df506d67a085d082e748ec1fe403187e200c40b981b51b722f9c13283e30fd61c9c6bb8e530f4a07cc688805321ea34248ac8cd50456242a0f9c1b5006205cc6dc81f31a3631bc53a87f9065a34248ac845c83e706d40eac5bf00d903e66828ccf01f2307a0dac03102e60fc40da81f300a607541f880530d7a130c13e41d5805e3a3c0ea41f3836a13aa0e0c5fd0d5a12aa0dac0311b7205ce0b981b516f644245f3826503e63a1a0dac3f102e6069e009806c82e71fe40b98b7b22123a1c5b687a7034e34442619092834f1fe40b98b7b22123a1c38d92411a362db43d38e53240a413c91182611b4e0a1c68b837b0aa60ff494e84d909da3edc5478d1c82e70fc4009817316fa007c7a48b6d0f4e06d487981a707f106d61f88013240a496c63883fb1a1505ce1f08173036a162c1f086af16ee13841fe87a703262dfc83b850916e905ce1f08173036b1abc5a5417387c2014490283f107f61abc1fb8b750f5a1ea43f987a106b64852018c03102e6129c0da83f1002613220dacb0f03fa008c1f88013131e0f645f483e3006a42c4114819f1fde1c843a38755036a06c4778821f0a3a161418485b704aa335a0b9c3f102e6004c5bd8cb10c462f9a0b9c1c102e62d6a0e0cb0f17d2188c5be403187e20ef41cf87f907e2159401881c114de29cc658822903fa13ac2618053161e346c2a98e8511360e141bf8039006e1dd43ec854d11a1070628f83f1002614846598cad09c20ff43d38755038232ac2568ca122e230446168c5083830fc400981c11965148628f81fd07e2004c58781a70c31147e1f880131ce614366288b0f18e100c6028803116f608b4658910f03fa1c6c5b68e530f4e42546378d111e264532018c3f1002600c4879850d0a1f2c3c3578b5a8a1b43cc5be8cb3034e007c8b5403187e2004c0289205209e3f4453b836b252e41d401883ab056628c482b44eb9ce631ba26ac0211de513265e893931965130e1f88d1109ca014a25dc3d70276295424d84a10eca3a7c15d8df120810de633483830b420a1c36b858506f100f601e9252890b08ac2c58484895b456409f82550d2212b42da88110b22186c29e8051240a4d7c202926e8973098491e44b595ae310456743fb902a0fec64b441da01e10720cdc635080a116c27f8e790d4e3a9494f84b50d02066a25ac4051d121a9c76a86ed07221844617884e895710942a98bb689533f4456643fb88b60f541e68591043a004c827842506ee3df435a8a8504e62da40fa861107f6160c1de44a187ae04ec52a849b09e6116c73c8e9f08ba336a242c4590f4511e60288803159a033c26a80cc88bb0f5c82285950276126c2798a551f9e3a7c21286348863010c57a43038606498c1e6442b8402017a213cf3f0f1d10368cd840988462f1a203c2c52469100e97585c687e7057490b426b84d6355202fc09b02320a6402f43dd86de07221e2c0511006413c83a8a7702d203eca1d41e5a36a07921e1c4cb076b4a5c1d543879fa201449028273056607d41d58d61263d0de6130924c86eb114c2c383c51c8e49ac3f6878f0a8a400c7bf85c3000e108434e8f8a86d705b440141c38476070a16dc65d05b50d6e2a183ab0842280a0e4ca7f0cba07221abc66728c50cde20a877083cb0594047801502de119c59b9327103a17cc0f242f5849a0bd2198c11b17690be65f38f9117a10a4674b905901460a447ab82f9150d0cb68638be68637010c653431593e6316217fd0c717a103ce08d80f285b7197c1e642a9808a28b4204806885431af4029428b9f8e3aba024c2c7009109b672f83c305e909a604d82a884c71ca4981425f8cde1c6c38c8e371b3a4ddc56c41db805a48cc03441bd87be076a0d9c30f20a1069e2708d1281830304131418f848a0a640ff8523036504362ac8d611d1500fe34f826c800300fc0098001021a3e140c781a709e609d44c784ed1359069e000803f021a3e1400982750832069c4c7912517c1069e13a937e831f069c025803f0002043418d8f8500261af40de818f187e0f548e984f308b6333413a8267070626a410e83cd0b2238d4212825f005a3bac6ca85cb026206247bd8a31038a01a212fcccd04ae08ac4c241bd837a00fa125c2431a4d069e01f8013000204340d3824b187e474c7c2804304be2ca45f98bd907060a3a12fc043187e0cc40bc8b708497000401f810d034e474c6668383187e3e14009824b16560a3c5fe424b800200fc08681a723a633341c181bd19d6206c9348726834f00fc0098001021a) (ReplayFast.packedGroup 6 0xe5c018419382e601d40b08565006206f40c98871035a010c0188be9053a42520c9cbe32726344a0b9c07502c20a7c28581fd004644545f1407582c2010c018859b07e20a8403a8cef19ee0f7c27090950f4e384c0b9819322b2512c6654193808600c4653824103fa226c89b923c82e700c40218cef212a1e9c3dd8cf7066e33b203ac3f10062166c0b080750542014492b8173032a064c8ac803118d631cc62c90950cd2315a0cac3d700623bd4759813b044e057c265842d1e160f3420286630b0a40942d084d91cfd064e628850b18d505ce1f880310b360584150850302e6231203ac161008601d46778031008642543d2819d185a06ea03ac16121e601d40c981ad005e3a3c638856500860704018419382c243cc0c9807507ae00c42cd850d1d66100c0af84cb085a4d741e64075808601d40ca8cf5036a33b20cac075005e058428b407582c2010c018807519de33d46769095089e486a0c9c031196609040fe84b9209d01d602881610aca00c42cd81931006413c94b8a7720ea057c1d582bb085a132c1c385f30bee166431383cd00ea08bc4114161810a06dc1049159032a0584018859b03ee154c25d82a283ef4564017845b07ae0f340fb898f04ea3f4c931831510f908260ca81b708b605841eb83cd0b0a00c42cd82090aa60a8c09d84bb14aa44ec3318031053e090401181fd0b42445471b936117d50a8e018828d90e22efa104c1b708b60f5c1e680310b3614340fbc4f3093604ec3bd86170ca210720cac1b702c215947398a3d032a06b4104920500a2116c1eb83cd0aa6488c29681f7039a495c94e84250c7630ba104ce73008600c463883e103830a748214195806205840ca82a2836f00c443881b703820584104828d00622f84117858924b61e9c7098e7d1dba2f5c5f581391cce44e2146cc69218e2efa104c1c1035a06dc2b2898f13ce2f841048be8838306dc0e0829f03fa008c88a81fd004600c41208be10b12067c273925b1d0a1e9c1bd8e130e8e1d5456c8bc1036241745eb866305190a7e018887117a107060db81c103fa46545df41c185fe32aa0c9cc71161e064a0dbc16100a239cc9028a3d036e154c9119257253a0b340fb81df059607046348031045e154c92d87a71c26162473e8d7f1dba147492e8cd8838314b4212824f053e0702166c1b7059a07f4018816100a2495c2a988bd04c236b426685da859b0584151ce7318a106de0b08e730aca06dc6388c6907c206b42b2804300623ff414ec7a70f5a384c3aa87f3033506de7398051006231c40c9824103fa31a47fe81b70f5a2ee49a841b79ffa1e940189247180d064e1048caa82c305840c98565008600c45ee8cf5036e0ca4120831a836f36cc39387f30e421d5470983e3008600c40d6819a82c306dc021816103262e241f0803107ee31247ff420984ce00c411783e10086496c699923d25361e9c0fd83851c2618145e041b7836e44bc0ce419b9afe2f043028799033648520dbc193008633b467a832d036b0f840218031033a30b403b8c1b0ee6332a0cdc1a10709064e0cd808500860fc40c9912f0411064e0c9819b808600c44388bdc8327010c1f882090326010c6168ced2792306a0c9c16100862e0c0ce8031045e00c492d87ad1ca6139c0218161143a287c2cd819317161a9c66e8ea309f2267c1e584630a9e097433b8d2c832700c492d87a7082a266a0b9c0310b360fc496c805282c301ac042c043006202145b8817302c20c920b9c01f00860dfa0b0c031008602145b8833519ea06746ea8b6d0f4e010c92d8e9b19da4a1c67b408580620214151808500620d6c018808502c200c41238dd516da1e9c84893b907be2f8a0b0c3351baa2db43d3824721224ee41fe82fd14562fa43c584d90cc6496c74d8be117d6116c0cd8498810b02145a5805102e602145be92570062166c88483f102c22ddc1508d6107be42545bf87a70f4a384c2c48edd16ea4a0c8f98b3a82c302140b98b7d00a2495c2a981930062166c8848a17008616f482784291d4609847db8b7f1d3613b42c487a70f5a384c3aa8e530f8a2f0476e8223050e0de43318b7505d60dec5b2813d053a0d52042c173032606b40188085209e375438d8e53048e098414281fb1c6e159402193b907821e2c2cf8605070a31c42a988d0810b00c46ea8b6d0f4e091c04293b90b360fc41ef82a11d363452042c1730062413c1238dd50e36394c130828702ca2db43d380510b364ee41fe82fd0f16198c36780850aa606d4751880709ce3432042c4d902ca347c2738d0b08b640b440a835f238a05841808cd704ba02120b9c03102e60cd45a54173806208bc16681b716ee064c0d6856509c200c469990430f4e384c929860500a20fe4910817287f3010c0fd83851f5a4a6a1c2c7d70a950b360db80310b0e0f84028904f04c24a6c82185430f5a1ea41d587f30f4210842e4869d102a280c5ba41b7866a00c20c9c04300624cec0c98b71194e007c6ea81fd0e361c4c38b8e531aee38648a7837b06fe067416681b717b90dfe2cd83f119de0a84a028cf6859b375438b8e19228e09840fe801f1a4645320c9c03103260b345a5835b9baa2db43d39091177d0b3682782cd18a1064e018819306b62d6c4378bd086b707f43869195164d06de01183e3006a37dc0db940a8327064c018835b16b6)) (q (ReplayFast.packedGroup 6 0x3bec1d785d5019e1b4a131d2d327f60f2c3cb826309a50e4e1d187930f6a112a045cc071b72020462c8c6513e631440cf88a9011631cc76383928a7f00ac9cf90d280db16fc040806c84fb09f40de453b88d211ac2e5902a8a4f4f1466c4525994e4ccc608452192a20bca28fc001072d145e20a92550cde4bb228ac4f702ba119c096910313c5138602b8a0e83cb0dac0f2424984921382287c02120150a8600982a0865f0e0c197450d89fe1fea285c4a5042114261e590b888fb0f9c91b441b88fa106a281c47d209113ce23490d689db405c00944eb88fa3e52273c707002513966cd801289c3009437d44d587ca3272197c127065d07769a18d3683b3076478e81dc88e311ac23844cd9cfa049c11c87df0fc636845fa935a899709043b3412b8cce04ac291918113ed132695f8d5a89872c6c06d8e2e8813466c20a80db09b6102225ec66f0656016a05ac005016a10c225dc3af000111f61e8801286d30da423e443d87ce10f2058c4ef0ef5021e04380b103262f841d9901b15f102c604380b1177e12ec0cd4195832a319225dc3b320362b420cad07918d502c60ca8edb016108860cf822103d502c61ad901b016106760e6910706290656043819d032a2fb455183ad0973419c5b8444989c61122002c0050db512b60028a268957001455444a7800a24da24dc005285911e600292e088c70014506445d800a353a218c005199910b60028b94885300145c94425800a322220ec0051495100e0028a4287fb001452743fb800a29121fcc00515490fde0028b4e87e300145cb43ef800a2c521f1c00519810f860028d4687bf001464343c5800a2e321e0c0051a790efe0028b8e87630014641439f800a2c4a1cbc00515ed0e1e0028a5a86ff001452f4379800a33fa1b3c00519f50d7e0028d0286b700145ef4337800a297219ac0051a010cb60028d488653001458b4325800a3502191c00519150c6e0028c80862b001460e4301800a30ea17fc00518790bf60028c1285e7001461b42cd800a30d2154c00515890a8e0028c2a853f00146a2429d800a3212146c0051a9909ae0028b04843f00145c0420f800a3482104c0051a5107de0028b1083d7001458c41cd800a32a20e1c005197d07060028ae6837b001465e41bb800a2d720dbc005198506d60028bfc834f00145fb419d800a2cac043819520362a920cac3b3000a30fc5b94087832a06740438bc5034e2b5c647821f1789069e6478813075e31da043c19d0b7e069c0da8c03163a0fbc06d8021006a38cc3848d7704d6021a0dacbe1043e2be20d3c19d1a0e06540d390d302720ebc0ce8ced033a0f9c2a288131e5a2f6a0d3cb75033b06540ce81a7036a2f2480d8ada836b069c5df821f15a1069e63683af18ca204c5df419d9db606560c9819503370014633419582e630fc1de4193800a33e20bcc00519f905ce0028b728163001461f8af680eb036c02f404b99d6001603a83f10096004c002800118e102169028a1e80eb490405883f1000a000403a804b0b361fe4009819d14822efc5a5828b00560f640428479078a01e2058c3f1000a000403a804b00262efc8d38b4a810b36e4025407581020fc40d3804b809600141f8800118dd012e0258075010a0fc40028001248231c41f88005000200946f58e4328061c4c5b68c69077e0f7c6b987a718d60ff474d84d918e61a9c7528feb029a3804603408587e200140008bbe80eb0d9c025c00507e20004058804b000a0fc4000808500ea05cc00283f1000228f41eb82f3032505ce1f88005000205cc03acc4500e905ce002802b07e200041eb81731d9a04fc1548053273a228a0b9c17309c2200427083df1fda05e20b9c00507e20004635404b809605cc1f880050002064c7e38e99180e053456f419387e20014000828c82f341fc5e8417387e200140008c6882c3049c6578c2300520a64229809b064501fe2f085ed0a7e4052025c07f02c202141eb80050f020f5c0e68005033a012c438800518b22efc90e8fc714fe27cc44b416180fe02140029457051902c61d8819c810b2d2c03fc00507e20002021c415038500f613e8cb8806319bc14c84530052026c20a8322800b010c2188043006201fc55a83e3007a0014551403d808600f457d84e1008601fc0b98ab4807b066c0ca83d7008601fc55a803d140e2824018859b08ba0d7c0f58b0280ff010c0da8afb09c2010c0da8afb07be01fc0c98aa280ff010c0da8afb033600c40ca8e8f005e413c57282611f3900f6021803116020f8401e8afb00fe2ad40b0909480ff010c01e8afb160200c42cd83f10162014a01ec0431602066c04284d9036a06540bc804300620f5c09d877b0cc600f4113824100fe00bc572403d80862ad4502803d00610216021839f010a2c020cdc04315f2139c02180310336010c57c8031036a156c57d41b580a2398c0ca419b9fda2ad20cac04315a102161f0808521d9064e25e8030810b1e9c3d68e130eaa394c3f9808482e73fb401841618f5a1e943f98d770a290216018822f04ce43848aa9215050a15a40cd4075841e014a021c3f1077a02140b080430062166c1f8807502e633bc1508cf709ca15220b9c07502c200c42cd83f102e6064c2a982a110e206540188beb09c242543d387ad1c26394c3e281b522b22f5c1178378836b2fac9428be0832b) (q (ReplayFast.packedGroup 6 0x2ac28a84f7035219bc0958160815703e40138003006a022c1e98ee1049e098c01480aa825719bc20a812a82c311bc20c89dd196904ae0c78160804f00d40458003075e0f4c9c38ee101f2093c237801d01d61a641818ea7082a009c13486670256058466942699852242466c40278a4a32b200ec08b000600d412780f907a63b8409c8e0721a6007405583ad1dd2098c8c98af5004e2bea131ccb515ca12cc65640ab88de106410c826301564f4c20a885a81572bf469c81ff0155098e657826315c9093e07c803501160f4c0018ee105ee093c13483b3052109a634c80eb04d208645748d6f28c225ea134c3d30006434c9c38115075e32ac6678d0719da09a460f42f781f2022c01a80030272434c12782918f7e2be2127c4fd0069077e073819082bb05ec24040f9811600d41e98003011200bc7478ee10d32500408a841901f2057427b81df035105760ae81df8cde105445941a999b2199c4ee415d99a233649fe866702f503e6001808b006a022401793cf1d1e3ba407c410f88a6105418e8950806b00d40d49193039900d60d480350116000c19b82f70326043c218841501b6008413284cc821f000c045803503520cdc04081df027244e41e483c722b210640c9824f0a5a39ac0878315082a05720efc0570779057608d822f1231043e0ae9103021e077c14842f7a2b2128201ac2f7086206a4150803506ce0d7c1f682451c950bde0d482f7011606a401a915906ce07341f681fd1ab10bde01a819316a20d9a14dc959060109b64ab8dd484c708bc189424180020e7a0bdc29b0f8102fe2c4823b1cc1022e001824105ee02fc27b83b901162bfc00f85c71a1205ec68e84e904c60eb47a68cf284c7347468b86330406170a0bdce89184a047c1318fa519e6080c1d68d1681170bdc1dc8241000602fc27b808b076e0cac0bd8dd50e2e386400184f7219205ee581824709d2199c4cf826d13de2bb41a7833b02f624fa195c0031d120eb42518035003e375438b87191c323674719826318360cac25e866327e2332a1dbc08b05ee0ee41208003017e13dc2a08715076d150617b80bf00063a24648824700e21c6c71b8e5304ca2f04143866306f63b52045c08b05ee0ee412083ad22122d4c251d20115e9022e1dc82f70b8e2be40458d06876f2bf41db8b028773090400180bf09ee0bc41dc8d1d1db6172468443b98b8e0bdc0018241017e0bc427b8ea7075e0f241dc85430b46128c3c78b6d221239ec2a045a399da172467b43b789d216f205fc3b7017e34445ab8cf2817f0edc17b80bf240233ba1dbc2f70482171c1d683af0b462bf468b8d0f076e341a2d1c3af0b460ebc2e945a395fe168c68845d38116173657d85b1a57e2be2259c0350b610bde120800305ee12cc27b8b710b8e2dd41318b7f0b9313a446245c7848213f676d800289672dc45bb842307d202049db80d30f261f2c27e8b7509b6113c26a84b30b0a2e7227ecb7709fa0ecc25c8aa289fb0f3c00184fd16e22de42e38ee116fd171e06987930f6a000c27193a3082640a42fd8b3a832b065420045bd8cce18cc2de45c392ee36bc4f645bd9192460446345b1882a302c2e6877085ef09041d78aa3075a2de4101910905ed14ee1e7904487733a9c34185d685e30ecc1d14241835205cc38a83788353147c001c06d000631c2055c241033e3fec8d58fd88117007c6ea82031425009e2c485b08007066c01383d30b7a163c1e6808b15a2000c63690e90b85000e5688265147a2904101919318a2094c7c882f10a7604542ec8c0718d623c400183b8811716f40558c69004e066c02b910d075e4dec0d48db9044e319462c8c5104ca022c0cf81ff09d631ac069829900524c543c745c3a32631422dec5bd0352066c636803518161c241d68d770fe231922ded44d04ca16f45688203050a1d843af87630eaa35dc70c8d791af516f66378565289a16240558c69004e066c86983af022a319402084d518d60e8c63984e9209a3b7442a87e48b77036c5704393939a22b2013c19b01562d2c63485bb18da0eb463283931e9a3c84013812918a2106c62c45bb969608b42dd8ad1006a223a2ddcb4b015616ec632877d1e4116ee1d7819a8b63010426a45a1a68631aa0f9c53b23d106561e481f281571684055819b032a31b463585af8e2216ae1d68c648353066c56883b318d906560558c6b004206a2055cad10156066c86981151f92301c0ca83af15a102ae03680ab18e1168e00f81a9840606a2055c0ab0b432fb40cd40ab81562d2c0cd85a3079e47242c785a08b47301c5688d7118d51686568871518dd111e06d8b48815702ac0cd8c0717da0ebca0e81948157066c1d980aa872731bc9008c64815711840cd83cf079a163c5ff83af08022fb426c8b4b18de31b46398c6518d6009411d863307d20104069842307261e3c3c98b6d0f6a01cc05584468b03004c1e8858f09820f322b8c01307a2163c276834f0b6515be30a85110a79159e2c7801307a20f34869848b09cd156e46c8cd88ab34d641e6455580260f442c78bab0799154e500860b208d15362ba85d50bae14242e8454b89160f322a4c4151a1507ce35384f51d8617541e381f28a83480467644d389de116c63d9142889718cc1f68423072508d6291823525f9098e35384f504c50e8e35384f51d8612c41e383c92832) (ReplayFast.packedGroup 6 0x146dc817303260cd4218851f048601c2002c431000200141948325036e01d42168c2d05fe026c891895080eb07f4819871b0e2e1d345fa841504910016218800501e2034c2188001016a0f140fb820f185a07f401d8075059902d60698431000202d41fc8c2d02a20aa205ac431004602d461680f3054600ec06d81fd1c56455202fc1fd00bd02d610f81fd01b610543c1872d016903ce8e589530ead034e21880d301e306f40dd8c2d02a20bf2069c43101a60f146168e73059a441c1e040d38862000406983f9185a39cc15491070481034e21882310b1605cc6168e73209e0984778875717ea067429040058862001411b8001037a0704038c129003e01c438d87170e022fd46c280db0a69001603580051e4502ae1f5844f1ec9020641f834f11a901b6009837880c71764276405589da377c281404180260f442c780411c060f3406985090af201ba00ec2451215000e00e846f0832000c03680810a92015200ec00300da0074685405584ea263c43f401d89fa0072013c4751be9007603683350007007400983d10b1e000c0408027079a139c02085b30156034a020c01327223b6c7018ee907a2163c3288de50a5615649e7812d276a0044031810b00aa137402040d380260f442c783cd1dd2380c28493911db6139c6dc90890a0616cc7bc85110aea14f48ee8aa71756179c2f481670a560ebc0d793cf025a2d0c008810b09ba06140ab82e9059502ae00983d10b1e13dc28093f70ae61422031d44f00c5010670b8fe8804f00740098003238e007402080270117004c1e8858f0af215f49388db116de16ca013c08b004e000c00e8041010202ac273818d003a022c020802700260f442c7854d0b66411c6d883770af6031a055c0130b1e0f440558dd300260f441d9858f00aa140c2d985330a6215d42eb8db104ae03c41384055a08e08cc02a4027803a163c0408063003a004c2c7804101a6009c276822701160eb43668f5303ba2e2a069c041003a15d49384041803a004c1e8858f004e11bc045804101a616cc07c9047057e36c42af83890ae2513c11980f281f30074013808b0082004c1e8858f08de034c2d984ed27b20e241a28fe9283202046f8857101e7000c273819109b2035441f812501022dc45bc8b7f276e112c5bb40d380260f441644041803a022c00983d10b1e0ebc02080d30b66411ca2790db01e5034e020801d00260ebc04580d3054e140a069c041003a004c1e883af01162d0c069944301e70ddc06340d380260f442c780aba60e510a020c01d0b1e0204031808b004e0074009858f008250647f483af00de020413890db0ada1b342648bae8083010400e858f00261754a0c8fe900060ebc013846f211202042d6856f03961d440f980d30292018c05540d380820074045858f0006020433d80f302ce034a079c01d0b1e004c84480410baa15bc2d683af03961d4433d85cb0cc650647f4808b00de009c23784190102045413882c10562039c272844d081610e426c80f328421732079c46f083209dc46e88b116fd034e2c78013075e50647f480ab9be209c402ac2c10562077a020c01d0b1e17542ab808b00de009c23780810a06010412b801d00260f442c785b30baa155c040802708de022c03780410a7a1874a0c8fe9000646140318355025e1552020c01307a2163c2d9850328323fa48448537039e09448c2806304e20f3445382b91e8618241498cd8804f009c00e80130b1e02ac1d683b300aa33b40208f730e122dd46558f1f0b9902ae0458055004e007403780ab0432341c5748d0d0c6625fa055c08b00aa0074009858f075e2a9c2768257003a004c1e8858f00aa022c1d78aa70b6613b41a280ab208e0ddc15f82b1042e031a055c01d0b1e0154009808b07a20ebc55384ed0b660d14037802701e5022e001808b00390156013801d0026000c04580ab00aa0eb467683e904ca1fc4391879101a6130c5cc40f39ea61b346984055804e0204001801d011602ac02a806f1a0e03cc6f2841900260f442c783bb035e03e42768b33074e0ea40868149079a040c0e2856c821b04343b6883a821b0f3432881670ada36f40e28107032103e600983d10ca2377a079c01d004e0204001808b015601bc02a867b0b1e0944276855303964224346852f0ea217f400e825109da004c1e8858f01020f340868509081e0ea46b381671a1a04446ff86cc80ab163c00983d10a0616cc12885330a6e14bc0e881cf037e35441dd83cd00aa11ac32f865902921db403188a70ab502ae00e80130b1e0ecc1d780ab0aa613b4128838927b24b6c82340ab803a004c2c783d1075e0ecc2d98a010c16510a045c7c30025015684483cd021a2ccc1d4801b1cae015201acf592865009e001801d1db6004a00ec0270116000c7748035004e022c1e980031dc2007405580f901e633546888d1d184a32c404d832f15aa1c92079c0f9015600740458003004e04e486980f281f3022c01383d300064e1c00e803528d62bfa079caff1a2203cc61240ab804e000c00e8edb1a1100d600e808b0006009c1e98ee1011200bc9e78e8f1a123354612826511523472013c379003b03e401a808b07a6000c770824f08de106400e8699004e0ecc1d68ee904c61054014937119a22bb42238cca804f093c237803501160f4c0018ee1003a1a6420c80f9004e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1b3819d072e007c084801d029e1af400288151f9603bc1f98249086103be0ce839700160d9c00e8005003e474c95480ef06f1053e1af801d029e42bc002414f803a045c0058367033a0e5c21884f90212007c1248feb103a0fcc002401d822e002c1b3819d072e007c03682471baa1c6c380801d06be3a24127849b00da0e3c0778ed4803b06741cb806d1baa1c6c7298e37048e045c0058367003e00742188589017e3b7433192a90325045e0058367033a0e5c00f810904c2085c1238dd50e3638dc1338589066a066c0b28e3f06be3b7405f81930cd210c400583670336085c0ce8397003e4aa4077c663017d002e252819d072e007c0778431001602fc0a7400b833a0e5c12280ef001610c42528117029f01b41bc83350156066c0c990af0479045e116819d072e37542c48da70e3638dc72987010b3e0a1c127922b1fb618141ae81a30a52045c3e8400b886208b400f837f070e01cc38d87131c6e394c3f987011ae60a141678287049e07f40fd820306ba07340bc82510b1202fc2cf8fdb0c96181400581a30a521f443bb876f1c1a053c7cf425180da0de419a82510a66162c64d90d506bd03be122819d072e007c08483070492095c05f806d066a02ac077819b0326056409192b30262240479c890284af08b4105824f061e0c646d1420b8e02368438d875f041601ca127d05104460cd42c4806c84930c1c116831509363c62122c267066a01b40ce83971baa1c4c3c68261048a466c0254245a09e0422077c19d072e02ac0c982670b1608b400f8109048a0de40cd824906be326c3f68b6d0eaa01cc82882eb01de4acc18a4249833608b40ce8397003e42bc9f78431022a04c40398561062909161f58dd51ac63d8c3f684af0b8108f6108835e842f01b413383348007000c17c421380060cc20a9c00302a5083e0018bb083ef000c85641f580061d4a0aac00302a9077e0018be683bb000c5da41db80062eca0eac00317a107460018bce839f000c59341b5800606d20e5c00317ad07060018bea837b000c5f441bb80062ad20d7c00317c506b60018bdc8353000c5f241a787d6121201fc3eb007d00160018004833b00040cd418f913a229421a889e82c3000c237818e8213000c1ad41078006004c00240ed80062efa060c04514ee39bc01591b3034d027e1168ff908f9012674c804521a600ac0be91b300d100f600185bf15f2027c0028167008a00f4016859b0b7e39bc53b8fd104e6011453b8e6f058e0acc82b91b300d2039482f8683009217cc2fb840f08a100f60b380c11a0e09f40608d07008a166c2df8e6f14ee09cc0fa83af01d600f42a28d6f119903061d9819c813f2be40b081ad1a12000c2df800503aa01142df8e6f236629dc7e8827303ea0ebc04f80c110ea341c2a2803c818316fc0228a7707a23a6406083cd020e47742d6840111aa06a4260848704ae1aec5d588af060e235c076905f0212181c28388970d7a0d92083c5bf018239bc0228a7704e607d415991b307a2234443085b3119e0d2c2b493e111190306737804514ee09cc0fa91b30b4e234443088cf0ad2341a04fce6f03de0aec163804514ee0f4474c802d1b72076c00d887704a2041c1e685a70182417c07d809f107d041e0838a9c835b06741d98af883530f64766804500563a6473791b314ee06040d3c069247209ca0cec003031f16fc002416780062f820b0c003044e2be40b081a7221a08b4596416182c208b41138193221a20220b0c22d044e42341e285bf221a0ecc7378b9b075e2e0c95691ac82af055c1e640b9817247220abce350256133a097c5f308ca04ac9e684ce825711949e8410d8bee16648594103847a458207cc12d20d630ca079c29501463d0c2c640d78c8a15aa002c00506b5034e22c83f5233502de11b823103750016002819a81330ce459b8142800b064c00280990a3e05cc0008c2d027201dc20c81cd062a036c20a81fd0236237c8998906816b0f9c4a7409981a60014000809907de0ca41238e7b26861c6c1cf870102ca02d415493af129102d61238e7b0e2e2fd43898d730e36394c9a18587024a38e40128e55082a114c04d90991df249b405980b706c609ac06b8dad02aa09843a18285050e1daca144099813211746ea8415024a4afc38b832d17ea2544287932305fd026604c81ad003e0c1c05a80ed01e6161c1238dd51cc21c6c33686651c6e1c0410982671fb60a3c8288da703460d7470685290f121de2079d2bf1ed608b41f0871b129203c638093ae816b03c46ea871717ea1c6c3808415024a02d2078c01f0535026600f809908ba06dc6ea81fd01b610540928fae813303c413382471baa1c6c71b82130e2e2fd43f98e530b0e007c73086670cca19b460b8da7050e0b3c14281fb03fa0e1420e83fd0b8a4f0420a81250a1e0d8435180991ced03c67b083e281a70014069939102e5034e00080d30652036c20a81251f9a3daa069c0050a3e007c069858b04ce02ac1168f490e361c0411182eb12920d9a069c01f12b20c52038c3eb129d00160028071032502d6287800b0f3101c621880b500e1020e0418772816b0cd42188129000208b405a83ef0b0e19bc72e40b59d0e1c6c71b925506f101d62c38e5e80e3064c19a817306f230b492a866f062a1f7c3f284530242367493684810096136c7398366800b) (ReplayFast.packedGroup 6 0x5c40e1803d15f60fac01f8aff0b0e49543ef8ad1185a39c4561403f95f60e5c03a8aa31b722b9436a8ad10a0200fa081cc2d15a101d6568807515fe05c40e1803d072e1f0c58191c715f63b7c26f869f020501d60e1803d00ea05c60b8804103962bec0e88aa283970e5c1e88ea715a105c61cb81cb03b605c457d41db872e070c01e8aed07d6113c0e881ef154507460e192bf0079072e57f8aed0376072c57d81d11586076c0ac8ad083df02244a78ae483b72bec0e1803d0b0e076c0dd41d1838600f42c381bb03a205340edc803011e2bd401984d483a30fac0e1803d0b0e046c78341cb95fe16fc0dd81d11586072c55181db02ca2b420edc3970376022457281c3007a200c0478af500660f9c38141d1966e05b47f583730126501c13941cb848e06ec0e1803d08a62b447398af524da3cea01fc03f1605070e1cb81b7879e3b5c56841b5858a01342a3417189ee2b420b0c137039104b61e9816d166e4ea41ee80928233119c0b687ce813f08ec72d8dc880131514133858b013e002447540e38d6a05c418540b5848e161c00f864d1ba90076176801c805336e40cd80130052001402080b505fa0bb408c8013036e000c8978ef50386089c22c933f20a100a601480410532004c083813b187e0cd40cf82311b0a1d5c3a481b1095a07f4231850d0441030602b80e2816b041c0018041060e3eaa046cfd1011a2b342a380fb03de006a038c377288501061ec80410b26194460c80410b260f640018071016a10c41e6865908d619446dc821d23ba1b542be85750baa03040248507009e1bbca1580d28183000c02080b5086236e48ee857d0daa164c1ec83cd0cb219443e18cd9114e06340c38eb0816b0f6433d859304aa16e2038c0410be2178c2fa85f30bd63d7a020c04100e21eac2184087a2f60c141b8809480e3000c02087ab234a01c401580450ace30fc7ef804880e3010476d804100061eac5f68bff234a36e41ec8071075a1b5403e8049009e034c9ef8861159e07f4627407d8b1e13945e5850909220582038cdb900821eac03e404989520242020c041025a021c0388db9009201f62708aec8093163c00180490181010609680030082021c03883ad076604b46dc858f00fa3ba460380b5194a33a45878af0816b114c6318c4f016a316a03ec003010e01c4096858f00fa054681d830b0d7501f600184190daa01f40a28181031a1f0c0478cd9001e35ac2d4815080fb000c20c86d50b1e0f6403c807d001e16a4048808f1fa22b343e1818719b2054649789c6825b000c038858f272243946c88133001e0244254808700063644007809100e24394099917b00063644007858f0a8e0b1c15d812d00063644007808f002209541ec86d50b6a131434693f5206d04b6001858f1b22003c2a382b3011e4e4412a8db90b4a37347638de706a5021e038858f000901c608383d91b7201c42f385f72166021c09681510a7a30646f28e0318b105460018bcb07b20f3423490b3075a05446f2850902c3421c2d94151800633441d983ad07b21b5426c83cd089a380c0a28079001e023c0a6883f096a262462d412d87b2000c1e68071216611a404386d5081604b408583bb02a2003c83981611c0605120b0cde519b21acc70285b30afa229a0a8c5e714ee024404785470d763f441598acd0f86061c6f28cd90c86229a085c0510769034e2a3804d02ea1892043d39104aa0f6436a85b90d0e141a038c3d9079a01c4043812d01a633a45788db9161e3292069c3d900060f340388087025a11346dc8151075a1b5426c81611832198c06986bd1d8e1b94293846d19ae0fac085816b01fe01e400780910a8e2a14985410b811e024ca0380150066489c139810b27be04542c1854322c61e3c1d28cca81a7000c36a83ad025a36e406985070d2e0e24260860d0126501c6a1827327be160a0b0c07107b20f3404381610daa16b42be81b519b2034c1cc850714e2229a0dace0314a64d146f7416187b2000c1e6807d1ad648b42dc800f1bbe29dc048808f1d8e380c7e8894282a30f641e68071025a2abc0018087199601441e18802825b000c74c90d3008a39bc024828b01fe12a2069c00307b230b4753846c810f000c8728d910266003c236808f09821b52038c3d900060f34273807121ca3644099800f08da160404740718006139c1ec83cd00e211b42528ee91d86160453885270732023c2ea920f0af21b32038c003008330b462c4003810e163c1ec80031b160102001c0d3010e0f642c7800300e204b4822821d1dd2051429581cb03ea083c498412d8082021a069d39101d9021e00181bc808301040764071802606d2018c2ed01a5000e001824f037616fc13a8db90006093c4c781d5045207f406d895b226623a2001c06b010e03b41298255006201c40a8812d000501c603880ed1c0609548aa87590396070475f832e82a307440a881da806300c4038c16104a100c60768031279e00bc1e980f904a207540d7844f00e100c612b821303aa072c0ee8251023600c2109c2510b7e11bc13a80ed0272084c20c898f082a248a12bc0890396094492a87df25ca0772128c06b010d093e88681088493179c92142458396049412f4217882a059a0fdc36924e906762378004829f0a841af4117845e0de2077c00b02e500762c48e7d08a64f72005c19b022e)) (q (ReplayFast.packedGroup 6 0x5b4001415982b2000a0afc15f0005058e0b1800280a301440014195832a0814109896e842f085c21984371051085e45b8441104d084e21b8974841f102462e4195832a2392102c441087625b20cac19511c108061738a9882d705ac00141b5836a000a0fbc003009e07a404841f585660afc1cd41ef80062244038809283db08b45a5411f8746047a018cc1f1a0a333c0188cec83d7026c01d84272335025e11b809682ab1944246869502aa0f32090cbed02c10076090823900390796915875926f2064a0efc58905da116411187591c8e3af20eec2b51f41076e35d8657223107569ea81d50d9e1b2c4e741d593a21b444fd41cf829a07064018002837b007c8118072835b136c22781ac8377000c61685070da905a6001804d02d2023a0dbd20f000506be41985a903d906b600f8d9e83533cbc3c741679a32059c0db8cc882cf148c65a41618016032c0b081670a7e434c0a2841901120ecc4248113072506860d0820482cf00f406d8166832b10cc471416780162c1a0b0c00b0196050c30f816111e904b6096800282c3032c035800b181a15fa065c0830195044e20a8c68819747bc001408381060dac00140838006002c275819500d60584065934b02ce020c0a5944d02da119c089833910ed0586001816102ce119c0b6934f09ae0ffc2e84195800605840b3846702da002c0d484d7032a17420d4c0030016032c9a581a902662d2a0d4c00302c205b4233811304de059c00581c9032b0f4c5a54161a6a6000a041c00308ce276c0b683cf09de450c29d934f169a17442ca8d2f02c2020a0b3c00b033504362f9810c82130f94211878d0f3a127470a40ed875e00f2001c003001603b2001c1a902ce06bc0d482170212000c2cd8795039e0f4c0d681150ce6434c0768ee103aa00f40e084cb0b1207dc28c8194835b06bc0018795039e418c3e08e3701da04241e98ee1250a0702001c1af09b6113c0d4821703be000c83d81ce8353042476d80ec832b0eb40d64183a886229a0b5ca7720ae02420b2c159063d05562f19324807f13bc5ff803e823f13d40ca83ba81f30b6c18240dd8b1e060a06cc4eb23dd01b60e4816b06de024a023c2ed1d81002e02391c70015016600f8a470e2e38643898d73023e080c5d48e49146a037406c800700723c0c1b18b41025d002e036800b02aa03e40e781650352091c02c81c0835305540b2800b01f2073c123804709ee01b473d8415048a0e3c19040f9808e0f4c07c41558016077400581df00da002c0d4815504da073a0d4c047001606f40dd83b3035106f6036811b08a610540de817b090506f603680470016199c0dd81c105e206f43e684bb0359055e1f3837480db002c036816682ab3ba4023412f817a055201fc3cf08b6055c097810d007d020e22d8e790105059600581de81071cd42028fce80db10bc023c00b021100fe61884d305821ad2005c04702de13dc739803f0016059475383c7096201b426840479ce6011a036cea101c500fe01f8e7302de3ae435591e102ca501c005827280b747e46ea403f89f2059426883c7205a002c20080048017002c02d81931cc600fc23383151f0a0e5c1e3800f00da259c0b9813900f101b602d801300da002c0c9803f08ce0c547318051010610c202dc03f078e3a9a01fc1db23c213dc731801520a607940b286d504c23374272800b00663e1401f910903d6007c743871b0e2e394c70c82870de2016a0f5cb7f16ea2dec59d866708a62f043f28d9d08ee3b8a0edccdd0016398c00a8f85072e0d7c03681930cce4784829826103ca16241178bc1062a1f7c2298b091b421bfc218922b0f16073403b81728017398c026805102ca2fb47598c9702e6338400541d19922129a0e5c17f281d070e0918b58836f148c68e417180ae16ea09dc13b16fe07042b2805702e230a40ac81b682e3159402b8d1508b206dc0a68170836f070440183ba82e308047008f0d0e7104ee1af81c1185a30a409d8eb1029a111476d8d0c827707046168c2901b604e409d8cd91a1a10ac7d88444823312440534103879641840ac80150126044c1b79326800307ac0008322813f009413c403d807e2bec01e8307013e010455181c30b61027e5688397007a027c0818ac31db604e457c841902362b2a081c1bb0206027e57f803f15f60e5c551823b15a23b6c9a18af8807b2bb401f8afb072e00f41e983d1079e2a8c57f8af90252093404f8af507ca00fc57d844f1ec639ea04fc1bb00a200745689061158500f61cb81b7007a2c040dd839715da00fc57d8af9013e2bfc272811915ea0f945688ee120a62c0ca2185091fd2150c2118261074222a43c78ac30f7630b476f8aa282332bb457c8ad10376413c1308803072e3b840ac8b0311522b0a04fc3970376100426c8239013e2bd44018e7d0fbe2b4458481591585027e2c4803f15f6113c0dd83e523421dcc56887b9158630b45e68aa2807f00f45808397037600fc581873b15a100fe56881bb02de00f45808bcb007e2bb40e58aff072e28245038bed1cc613dc13d8af9001e0c843338e0708ee027c551403f807e2b0c0e58aff04720e5c5f68af900eb048400e403f83962bfc2c4803d16020e5c0dd811916062d5459b811505d63b0201ec3970376070c01e817100ea2a8c01f812d1586099c4548ec7160500fe03a8aa30376) (ReplayFast.packedGroup 6 0x146a00bc00d18e60f4c0188017024207bc00686d50a0e088415d8035042a15ec17282dd056a0adc15782b10baa060c2cb84930d2608bc767403580620f4c00b812103de003436a8507075a09f408b807f12be096409f90730022003c04780351bba503c01fc33321e100d64c1896b02021b0c2bc89810a121754328868f0d2628f495c401780620aec00683d3002e003c017809104be086c542803501c60e6c0da80e9007e011e0fe8c50807f219c410885902e21b1c36188631b06219201ac00d17fe03aa00bd073001a005c01a803f011204cc0b08c0718d2114c6288c6b18e20f944a7403f830a00348398115019e024c0a68017006a00fc02383d300da045c17680751926099c4d3404798ba318c22983e7058900fe01a8017001a00c40678093057606140b6803f041e334201fcc6918d631c41f2844f206900d600685ab0061005e839811500620eb4006818517fe3f4c09f8c07002e162463f804718b5005e0678093001a3f4c01883ad007e0f4c03d9073027e09646038bff03de0e6415d8155029a024400b80350daa229c26c93651a2904360b08506819f033c027827306ee49d400b826107a601ec8398031075a00340868bff027e00fc0aa8259006a41cc09f8fd317fe301c4538d1519b2069c64f410d801a03ae20c8113115d033e10d907307a606d4006808f050a0234163812d021a02940b54031801a0f4c01880cf008a00ac047807b1fa606aa067c031001a03ac98b84732802014411c81c104be2fb40ba86d5019e06e42e782a281d7003403493d301d603044e680db11cd00c6006814502ba058401893d300d210640758113139a25c20ddc0c11041051600681450182036c41541459b7600bc022808f0186097c1e980ed280200340a28ec302ea03ec00d81c5254606fc01e8e0f05ce25f46364145811250040dd814482bb045c12c8d6b046e00aa018c3d3008a00ac047825f20e601ec0619212801b3b6c11d800b030a0f4c08b8589046a00343398089022a079c0188e0303d605742278453184107ae26c86d482bb0d5c0ae400d830a3b6c11a83d30476002c006802b00f6381c12c400d804200346538cad081232aa006c19f03d60b8c6108cef0136254401d800c85c7105420484db089e306c08d847a83d7341460f81eb19d908d611d83ad047207040768261029a0b8c175922b0eae1d2411a8d07088a308a175cc11088a32aa171c3d30ce608c436a42db950a05f401e41e787a619cc02281e7011d06ae12f80c317da05d20c2c18503563a346374237a7a601a442941ab9a120614637823b0356335408b8c2512a208dc395420d841a00f20d5c045011e0f4c015807b030a41cc0d581e783021b520d5c2590576039c022808f028a03fc07d83cd038a006c2e7803d037e383c173897d1a2d06161e98089030a0114015808f20e6381c09f813302c2101c13a81ab01990616044912b030a079c6848edb01822ac20f3c08903ee01a410a82b5056e0abc0f384131a1208be1d683d3027e1cd4839827d001e0a1476d8275239246e4279925883cf02240fb821505ba0b9403483ad07a6079c20c8bff17da036c36a81ef09b2123c4538d3b081a34520f3c08903ee085417189de830b036c2378419082a02240f383ad038201a49e98c6f11c2061436a41e788de0584688840919e5045e1139109022e36ec11782291961021e16d8086838f071c2bb806883730f3c2a540c9a0e606041e9807b008a0aec09a80c3024209d2061c2b50192030c066803d0372079a09ac13503750ba60fb8284859f05a411082ca8593002c1fb82c902c10b364b0843f12b90b260058bed07ed0896005881f044a20da10dc2b3056209ca073c0450121015e02b80e68433015c10d421580ae0852034c057043100f6034803c81c3038401e420d841a00f2033c0670079081e103803c80cb019401e402b805600f2016c02d00790116022803c858b08bc7f3407d80fa139a0aac49702a9060e35e818283e716b40f942c1824e145a04cc099029500d62be8034837704b40dd410f8236043a071c0e305110806314820080db01b418140b987b202e215fc1630b390a2e2d2828a81630f3c05842779b7209da034c04500d10aee1d9803c8483002c12042b98a3e066a154c05124ad0a9e0ac847082db002c0b68c0684a3094452c42a380a20eaa14dc6f512d104ae16e839a81c704ac0714299897e131c2e88092852b42d48be809285270f2c1e890a5080212442d9429189ca0a12147c22d07ed0a2e289853882cb09bc65d400382ca000a143d0b70005034e0698002811b023400140498092000a0a8c1510005042e085800280db01b400140e381c6000a142c5470005021e04380028207040c001407d80fa000a06cc0d9000509f62828002813302640014085810a000a13cd3c7000509d6566800284e3110c001426fa856000a136d061000509ae579800284d3501c0014265a69e000a062c0c50005098e7a2800284bf29dc001416f82de000a12bd2b30005094e978800284a34814001424fa506000a126cf11000509167588002847730b40014239a09e000a11bcb09000508c687b80028447414c00142219796000a10ecb550005084e71d8002812b0254001404f809e000a026c04d000508161378002808b011400140938126000a047c08f00050246048800282db))) (q (q (ReplayFast.packedGroup 6 0x2fb435e8edb00021a4404f407d8d7a029c76d80010d220f5415d80e717da03b4075807d03ea49d204fc09f03ea03aa054c0a90176029a054cbff014f066c053800b0421029e1af801300021a441ea80a70336002c0ad813d215e44ec4cb84ff0a1a394422f86f3057e1aea053c001071e066a04fc1b704ea11841484001816e0f5400080a7013e02a476d8bed17fe07bc1cc80df1a2902a60538001005210c4054800b017102a621880290026027c00080b707aa0fdc14783b1084a009482285a7134a099c125820b0365027e00080b707aa16d48188227013e000476d8bed18d501260db8048814f000405b83d50152029c2d980d91db602c46dc816522de0482058cc6b09de3e9c0588dfd04ca050206cc0b7014e16d411383d52062000404fc029086203841fb83b1084a027c06c8c0681c3002c12083bf065a007c091809f00e60bcc38d80f104ad029e2be80a8800302dc1ea80a700ea03e4054862900024ef41e64001814e03e415d800109f601d406780a91eb2038476d8399016e0f542c283cb0202098410d864325f614c408a85b5044e04840858b3e82430f54020806d035d042e6dc919f169631c403990691935040605380f9000213ec0548edb0732062a07cc0e1014e3b6c00084fb0732129405b83d501d707bc0db88a7012201bc10d864681c3000405384fb01773b6c63940a7800212940cd84ff0479000605b80010152029c2be857923f637f4151942f0571029e76d85af057500061ea84010a1612940148013016e000407080a70bc614dc05d934d0c724e9a053c01307aa029c07593e5017503ae2f9845f2735029e4a6801307aa1bdc3798645055e0ac405386bb25aa1262070c02900262cfc8ee80bb0c1e191415882e11e3502de34280e1005210c405b86e7073202a400580010a1602e61df8241053e090c05c4001800210c205bc0e1002600a405b86850cf203ac0548d8304361a1407080130cf202dc01480eb0152360c17280c681d710c48c080f9000300041f8931b01d503e61c18411139e1acc319800b0539038607080b78d0a0f54244849301f2040466c823d1db60f348f483990b5202dc97a8d8320260c5a080c0f909121394249868b0d0a0f540808edb079a47a41cc85a9016e18a46c182b30562072490580d28203084407cc4930d0a0f5400584ef208a0e642558029086216a411582c908f2245a075c28d07e202e6091849e816f1a2c34280a907aa13b414480b70172124c24a841101d6222c07c821b0202075c71880ae81f302dc05480ef012102e605480b707aa13b42db868b017203e2080c1e9043103be027804520aa2e1c16b821881733b6c21880ef062e479416b821b170e024205bc68507aa13b414485b70d1602a405c8edb08620aac05b831701df370c79c824f002a098a05bcef51db610c405b81310926125493180eb10f201a49e982cc81731a141ea84ed051202a40778101082203ac13f93d30172125444582cc81731a1466c80b91e560c5a05cc68519b2370c79c80b903862432080c3d5015213b42db868b092603e603681b5036e09d414282c7241503be034804505d103ae2088401000102a605480eb01de002c11e40ef89565142075c0a9005203ac27f82b90182036c1fb8479103e02a407584f109fe0f5424583cd0b261a1400981510dde07ec11c8091285e0112075c685015200a400983d506da1bb40ed800b01b21f82054cbff00ea033c1d68edb01520f5407084ef04fa03ac34584930912123c24891e90b52160c0fb8291002a3e4c81b82c301a503ae03a80cf09de3b6c1cc8287114e33641ea806d05f503861ea8400819f1394845847e815318b405480e100ea0eb423f80ce81c302a400980e1074e042a070c013019f350c2b1804f012102a62ba862d0a860f542fb85f90b2215442a78f7b208a3c9c11380a907b600a421880e107e20004067820881c30f542c890450c5a17e40548210819f048c0d490de81530f5414983cc811b0244047802b20e635ac04680c309ca03fc13a409784de0e6a044c26f025501fe022808f04be039c01582db20e5018e03184e480eb01d476d8a3c80ef36e4006407580ea105c4574075882a298a025c8890152209201ac26f07220932018c1f70431005e0168016805f0944535801d87ca16247648ebb0f1e48ba008c00b001a045c1bc836702e603bc15c8dd50e3638dc6bf851d003a00bc218825d012e0c54127801100320762017c46f0b120ae400580251cc2375438d8e371afe181438087f3070e0dfc1b38307005e0cd4133879907d6170464d81a31eca192422a402f8572375438b87a11c3200bc713804a805f0ae4209800b06ce036c541817905420aa41af842108910076006841901dd003608b800d0062066c11d8315006a00bc03b8e8f086200740c94035833608ec18a800b06ce0ae401081cd033e07f401a804b00a208e40e0825f04c2053491581df03ca1d5c6d0843107ae04f43a487df0ebe03e40d88283052e0dec9528354806b067c0cd823b062a026c00583670572008401d83e50dfa1c0c3ab819324563a3c130800f012100c60068378802f0384106400d80620f4c15d83ad001a061400b8bff1d863194634879b18d5005e01882bb001a005c0fe8c5107a600d200bc3d3001a005c01ad401011236ec8b2813500da301c6398c59273a) (ReplayFast.packedGroup 6 0x140c29983d11b761af400d82850eb61fdc01f826f05aa49d41ca809701260cfc0ac8477106100fe35e80550085006e0008043002a012c11381170a0606d435e83d1013214bc29985371b76013c16382b304d2069400d864101e600fc0058477114e072c861403f8a6e1af429982b30c82010c1e88099002a07d44534015807e1af402482b31bd200540fa80430096045c1e8805581321b32024c03f0086012c08b8057044e01546dd8067051614bc13b804921121574314808513f228a2024c0430096045c1e886510d7a089c02a803f00ce0a2c00a80750b9607cc03190b30091019e27680ef050900fe35e80430096045c1e88099044e015400a83ad0a660284916803f0d99018e000807509ce018c2834057845a012a02ac04b00aa013201fc1f5011200fc06e858280ab0004021804b022e0f443288015044e1af46b591cd0082003c0338a89060e024479c8310802b012c021806f002a0136114822d16b5005635e8043009601bc02a800b044e01341368159054e014400a804f0126045c08191b704e6106c2a984ec809b0004021804b00de045c026808f016e0f44556404d8d7a010c025806f00aa045c33d800b018a089c02b804d069a415429981b680af01141a0838b20aa1d6c2998030809b000423b804b044e1af40268163060a0d447ac86e0809b01140268093032245ec02b82d906a1015600082270d324be41e886511bb2377c02a81d720aa0ba2037c001044e36ec6b5823b001e00ac047814d04520baa025c00110ee1af4025800b00de09bc20c808b068605fc0c4818d072a09ac998408b80de012c0458043048a061c36a408b8002010c20c806f0096002c03e808b11ba20e40008b7500ea11dc093826d02d22d94027827a81170004025800b00fa106403788770116341427180ad251a047419980a6815b1af4137833d01720b7c05640b98002002c0218d0504de01d435e824d04f209a414a8d0b030e2502045c00108320494565407d800229ac5329343143501be021808b07fe01ba038c00116f634449a18d0880df000402580430d7a002c03e806f052a022c1e9887707a2088c35b825d054e11dc038409f9a0a37ec60f408b8096002c35e81ef057a01f6021804b001621dc35e807d0c1a35946c1918105ca027c05c808b0436031a05cc0010d320d3c12980b788ee20fa04fc00101760f4c328869680fb012c35e800b018a1b32025c877009601f4000804302c2000402183d301761af428381ef017201ba03ec00100961af403e809f0a0e02dc9ce88a0817300043838698816f13a400084e31919027e00080cb028e02e203ec04b10ee000405b80cf00fa050c0b480cd01ca0304158809f01cd03360008043016e1af4067807d03de0f4412d850706920334068841f03a9034600086bd0a0e07540688f9b0122097c41580db013d03462be8d50819f000406680b70d7a02e42838dd306aa3d640ea40b9800202e2066c001016e1af41a780c50173087430f80b8818b45d411980928173000420c8113107102de00080430d7a043400081130002106445a889d0d9222aa025c87700861af48b2826f012e0cf417082df016e02e402540bb84aa0032025c00108321af428389150226012a05cc00102c2010a05bc00102c2000404b82df05c237742838327101d027e00080430d7a141c8ba86b70bc6027c0ea40b18302023a04fc2bb0c7d02660f780e305321002021c001020e00040c9804307be010c006842900160262021c00d013e010c1fb409f8002199c006800b022e02c426f844f13ae027c2c48bc103a21f7c0ac91a10382087a058c00b04820efc01080be8153000400240a782b227f413640a38002041a04fc429077e05ec7554099a57e0f82043c029001901f6000800b013101c645180810d9e2312037c06f01a21b3c36489fe80df03444e986c113a1019e1a3839880cb452c7434047801a2d2a00cc3ad18d9004604383588003000400c80c11056036c00c40019db6011c0008010808f000400680191db6073438681728033006476d82b880330ae415d8047008a097c04780e7079e01d4000800d17da10045ff80ed00ca019c13e932900e223dc6c091c90d9a173c91c82850b2a01bc00c8bff11ee1b341e78401018a4c1407282d900fa01b436c867480fb11841e78075026e01f42798fc480fb00046df897d1a3101be782801b260a0b6408280fb014620fc0e18cd90cfa0d52023c04504be039c000800d008e2a1401e806f005a096a023cecb079e039c27784fb00e203b4022808f0002045c0068047239228042ea827503ba07c46ee8647019a1b34016816704b621ca023cecb09de01140478001001a01bc12d8047005a030c13a406f8002045c43b404787963b2c1e780e709de13ec038804504be01d4000800d04ba096c09b804725f6025c16786cd14f5011e016820c807f0b8404b4001814e3b6c000830700822d2c054807d0d7a029c03a80010d220f545f6840103de00fc2c784e50a0640c4067806f0baa422408c81c727a6211a01fc0a90162029c5f6807d0d7a3b6c000869107aa06d404f8457050a0054023826f011249d4069803f0221011e14280330d7a2fb40f78edb114e062c7ac922706aa0d4c08a8227008e338a058c0a70d7a0f545f681ef1db6000434882b304d207d420388a70eba0b4a04fc3d5014e)) (q (ReplayFast.packedGroup 6 0x206012941a80ff009498f407b80021ffa03ccec7000901d6770800480e70094109406f80021062036c003114101ae001886c80d3000c4e440678002052a032c00f18e5018e0008d0880c30004682405f801e33da02ec0011a0d01660078a7a80af00045324055801e347a029c0250595013e0078d18809b0004676404b800232aa024c00f1969011e0078b7e808713d4002403f8a02001201dc00f007631cc00584091a2900ee00287c31d8e10246354039800a000400780388033003c0028001003a006401ccd0d0f8631a200fc3ad0009006600e801f0072319400288cb003100e6002800f0f8633dc0e083ad029a056468c8c29040628d200fc03b003e08b4607401d801e000c01280050072345c1018d1d14ea31bc0058501003a228442f81f7006900e600780051a3a31bc00585011a2200741d68cf304fa4482012c075000b001401c800b007d00160008039001601ac18d828f024a0094039871717ea010c0028fc3180d001600080050071010e00080390016010c603800581060012021c003000201ac01c800b00860a3c022831b024a009403987131ae609c438d8e53012a098414082d107f6100c252809b08a64264700809d06c604bc3a182ad03c6078437c4043801e0004035803900160c6c19181250196050c06d8003106e00e40b7800b044a207c1c680e880730004083800f00a500de022825f059e0052019c00116e9009e03493d30375008e110802d008a023c0738075069e071401e820105360ffc2e886ee802b011412f8285150a48e401e4007800200b4022808f0286187c13a80c3022e20ba001c00f002a001c001806b02ee0046000800f1a1a002c9a18d148007000400a806b000e0044005837b0f8614040018045011e09b40a6802302fa045c20c802700e207e401e802d01da0aec13e8029042e07fc4558cab09b632b2013c001008a09b40a48419011e05f42808075001601f401381f704260b94057834f0ded009e0ca80ed04f9008e000800700060114136801500d602da00ec0011a22136c68440038002001c0088501002a0dec00e81590006066408e8022803b000400380110a021f0c00a806b06f611dc70887131ae6008c0cc814d226200041bd80070022140400a806b08ee008c0cc814d0016091c04f8001000e004400a82470a0201ac23b801d10ee231401380808053091c99b8d0e8047001c00a8e110e2e386400f80d5107e05f466f808e803b00040038011002a01ac23b87c3045a052438f4015800e00441bd8015047600740118029006e06640cb808f01aa04e401980771c06003c6148cd900be32d201bc14d0002003c11d80230052380c6868445185100a600684e700fd008e00780010016140468a8d0d185233dc13e8419023610242118415008a02c449c401d8002003c003823b00220f4c0e0814d003a14041188d0d185201e4222802a803b1b5400840158002001c0088b75002a01440e0826d029a2cec22280ec802b003c0008011000e2dc45bf850100162ddc5ba827d083223748374011800e0004007800b029e0012003c001000e00441d8831b0146003414783f71cf61c4c6b982710e32367438b8bf50e361c04012812507be0fec05480830126301c130841508a6026c3ea922b1fae120c8b980b3017a0682008c0a3002200341fb401180024afc18d4007800e0c1c00a801116950056000801518d2007463683ad007100761168065002b001c011801d00270004116801318d21df400a401d804631bc11680e7057603b46368c65003a0024638401d8002003c6398c6904c2047c635844f0039008e0038b4b00270f4c01580bb00f5001e00384ab0026129415080a880270004014800707620014000831b18b2004c04183df180e19bc08740078002003c003803718b231a46398c7109ea31ac2278023058231ba011c00f00860f4c01b8c7309ea31ac0038c71005231646dc8c51177601b401181fd22aa067c3ab87490f2206c48cd830918ca215c1d680688087003c0008c69006e31cc27a8c6b000e31c401480ab1695001e000800f006e13640148c5918d231cc27a8c6b089e010c5a581ed05ea06f463787130e2e1c642c78d730f3a042470c8d9d18ca001c00c4043801e0004634803718e613d4635802918b20f4c036800d00ee139402183ad08123192021cc5103fa06dc034808f10ae0c344f980ff107d00e660b8c64806f00a43838046800f00046348129147628fc272844d0b7e08b41be83810406338c0308007006e00e43ba82ad102e1d0c0248c6b00b2010a024c00f025239940d684db086e0c3c35084b701ee054a023c6d51696467c62c804118de19bc05f40438106301a020c00118d100a60008c590052011c035943f04ba22ea01fc08707ed00a662c803f008200a41fb404198b200fc5a5800f0576011404680f518e500fe0008c69003708b409480150026067200ac00f008a03b40478c7318ca053407a8c6b1dce1f1c3e48b6d0f220172008c0410019003e025800f022e01341158040801f003c0258227002a16d408b400f8096089c02180150d7a045c1e885030a6e14cc04c803f0036003c0e98091011e0a1410d804903ea36d40bf826d0021012635e86410d9900fe35e80430096045c1e88099002a089c28181f71c160a14022803105ba229a00dc001008600540258227022e) (q (ReplayFast.packedGroup 5 0x2e003800f04d9001e0018093001a021c00b8007003600440068b63001601c200dc011004a004c0068007002e2d8c005801b195a37ec608401b8042004c6be80fc802f003400880130042001c5b1808b002e012c02e81ff1b49005e0068011004a004c0038b632216301a003c0210036009c014800700ae28cc229802f0012004c1288057008602540ab8a78800f00440068003002e000400340178032007c001800d003a0044014802d02be005c039807f0102081c01e80a5010e05f42f3824901ad00a60128013004e251402e40278022045a00dc011022e0094009801100c6442c6124013800200340098b76801b00440064013802200940198b7b089e004c5b883e527d23b9a009c003013500460078009000602140498097011a01045a5801300363162004c003003a0024023802b00ee0124049804f0136017c006843d00aa027427340098006016400880490126013c04d805f00ca005c044800900a90046032823f002100960a6801c8043098400c401f801e097a00ec00f011d006600180e6801f0114001c01f001e000c00e8c1700bd003e001800f0b360092001c0010006007c0078027054a375467890cd1a1d000e00c8221001e166c006801f003a008413e80031696286c5b88b77007e00d426d842300d1000e00f8019004209f40078dd50e261e340148075079208848448089006a01bc31e80028053007ca0a8c6480430884007859b001a002c04180430d4e515404c816f169600846038261040a014c961863d25563162013c00f0b36003400f84b88033009c00c8029003e003c00e8b7716e228e45be4029803e00740078dd50e2600a467a839d19dd00a600e800f1baa1c4c3c6919b1a2631ac05a803f1189009e00580790086009c1328b4b003e003c6ea8713001600746388c0723b63192013c4210016007c0078c711696016c632401f803e003c2cd800d004e31b40e7802700a2003c005826d00522de2013c027003a003c10182a500322d2c005803f16ee136c42f806d05ba00c2013c00f0b36013c1528025801a011a00ec00f0b36003400e804d001e00cc152801f00b9007600e80610016010200ec00f00320bbc0194019801e166c006400f803a006401c800f16960214023400f8076003c00f809118ca00fc02f400f9b72003c04280db004d003e0328049009e002c0074023804a00da002c0230009004e0098004811b02340024035804a00d204ec0c90009026e0768004800300040b0800481332a4c002409781ea0012007c00f0275025608f800481270aec00240918daa0012001c003031d022e0008c0c8113009413c4087800211da042c7c30009) (ReplayFast.packedGroup 2 0xc800d000e00740058009001e000c0098017005a00040138011041a0b7c00a807b107e019c07f80fb000a01aa008c019000e000c0058022800300040088013048e29d2000c00d000201f200bc017001a0044000800b00262d8c2d0401780160102007c169000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31460 : (runProg 6 (evenMask 217) (s31460,get4 s31460 0) p31460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h24 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have good : Claims4 f s31460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,Z5966,Z1005,Z1005⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z7158,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,(R u57 Z2947 57)⟩,⟨⟨Z300,(R (R Z4819 u8 8) u72 72),Z300,Z300⟩,⟨(R u24 (R Z1222 u8 8) 24),Z6580,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2353 u38 38),(R Z7462 u16 16),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3196⟩,⟨⟨Z650,Z5059,Z650,Z650⟩,⟨Z1496,(R (R Z6846 u34 34) u98 98),Z1496,Z1496⟩,⟨Z2481,(R (R Z7746 u34 34) u98 98),Z2481,Z2481⟩,Z3326⟩,⟨⟨Z807,(R (R Z5413 u56 56) u120 120),Z807,Z807⟩,⟨(R u24 Z1617 24),Z7001,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u100 Z2693 100),Z3599⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4735 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6070,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2170,(R (R Z7357 u34 34) u98 98),Z2170,Z2170⟩,Z2998⟩,⟨⟨(R u65 Z447 65),(R (R Z4852 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,Z6720,Z1351,Z1351⟩,⟨Z2380,(R (R Z7512 u34 34) u98 98),Z2380,Z2380⟩,Z3233⟩,⟨⟨Z681,Z5101,Z681,Z681⟩,⟨Z1514,Z6880,Z1514,Z1514⟩,⟨Z2548,Z7770,Z2548,Z2548⟩,Z3384⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5491,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1786 u33 33) u36 36),Z7026,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R (R Z2777 u38 38) u56 56),Z3668⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4765 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z6312 u16 16) u34 34) u98 98),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z2236 44),Z7383,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3100⟩,⟨⟨(R u91 Z541 91),(R (R Z4883 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z6768,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2412,Z7543,Z2412,Z2412⟩,Z3267⟩,⟨⟨(R Z718 u74 74),Z5177,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1539,Z6926,Z1539,Z1539⟩,⟨(R Z2593 u98 98),Z7806,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3456⟩,⟨⟨Z918,Z5677,Z918,Z918⟩,⟨(R u37 Z1880 37),(R Z7073 u16 16),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2817,Z3747⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,(R (R Z6540 u34 34) u98 98),Z1148,Z1148⟩,⟨(R u101 Z2311 101),(R Z7440 u16 16),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3155⟩,⟨⟨Z608,Z4943,Z608,Z608⟩,⟨(R u91 Z1427 91),(R Z6792 u16 16),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2440 44),Z7702,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3297⟩,⟨⟨Z757,Z5324,Z757,Z757⟩,⟨(R u27 Z1560 27),Z6954,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2645,Z3546⟩,⟨⟨(R u27 Z938 27),(R (R Z5812 u56 56) u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1961 37),(R (R Z7131 u34 34) u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2930 121),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1019,(R (R Z5992 u34 34) u98 98),Z1019,Z1019⟩,⟨(R u121 Z2100 121),(R Z7298 u16 16),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4829 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z6596,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2358,(R Z7466 u16 16),Z2358,Z2358⟩,Z3200⟩,⟨⟨Z660,Z5082,Z660,Z660⟩,⟨Z1501,Z6851,Z1501,Z1501⟩,⟨Z2485,(R (R Z7756 u34 34) u98 98),Z2485,Z2485⟩,Z3351⟩,⟨⟨Z815,Z5432,Z815,Z815⟩,⟨Z1642,Z7007,Z1642,Z1642⟩,(R u37 (R u21 Z2710 21) 37),Z3613⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4744 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z6096,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨Z2214,(R (R Z7361 u34 34) u98 98),Z2214,Z2214⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z471 10),(R (R Z4858 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1357 u74 74),Z6726,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2389,(R (R Z7523 u34 34) u98 98),Z2389,Z2389⟩,Z3246⟩,⟨⟨Z691,Z5116,Z691,Z691⟩,⟨Z1521,Z6892,Z1521,Z1521⟩,⟨(R Z2565 u34 34),Z7775,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3390⟩,⟨⟨(R u65 Z872 65),(R (R Z5538 u56 56) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u100 Z1801 100),Z7030,(R u100 Z1801 100),(R u100 Z1801 100)⟩,Z2788,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4777 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,(R (R Z6364 u34 34) u98 98),Z1112,Z1112⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7389,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),(R (R Z4887 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z6775,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,Z7565,Z2420,Z2420⟩,Z3274⟩,⟨⟨(R Z722 u74 74),(R (R Z5183 u56 56) u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1543,(R Z6935 u16 16),Z1543,Z1543⟩,⟨Z2616,Z7810,Z2616,Z2616⟩,Z3491⟩,⟨⟨Z924,Z5725,Z924,Z924⟩,⟨(R u101 Z1892 101),(R Z7078 u16 16),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2830 u56 56),Z3753⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4800 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1158 24),(R (R Z6551 u34 34) u98 98),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2320 101),(R (R (R Z7447 u16 16) u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3173⟩,⟨⟨(R Z616 u108 108),Z4952,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1446,Z6800,Z1446,Z1446⟩,⟨(R u44 Z2447 44),Z7721,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3306⟩,⟨⟨Z761,Z5366,Z761,Z761⟩,⟨(R u91 Z1584 91),Z6986,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2651,Z3563⟩,⟨⟨(R u91 Z967 91),(R (R Z5834 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1971 37),(R (R Z7135 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2934 121),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z6026,Z1031,Z1031⟩,⟨(R Z2112 u97 97),(R (R Z7310 u34 34) u98 98),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4838 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6618,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2369,(R Z7476 u16 16),Z2369,Z2369⟩,Z3204⟩,⟨⟨(R Z669 u69 69),Z5088,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1505,Z6857,Z1505,Z1505⟩,⟨(R u121 Z2516 121),(R (R Z7760 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3359⟩,⟨⟨(R Z824 u72 72),Z5447,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1651,Z7012,Z1651,Z1651⟩,(R u101 Z2732 101),Z3645⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4754 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u21 Z1100 21),(R (R Z6254 u34 34) u98 98),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2221 u108 108),Z7368,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3052⟩,⟨⟨(R u10 Z480 10),(R (R Z4873 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1379 91),Z6730,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,(R (R Z7528 u34 34) u98 98),Z2401,Z2401⟩,Z3257⟩,⟨⟨Z701,(R (R Z5134 u56 56) u120 120),Z701,Z701⟩,⟨Z1527,Z6897,Z1527,Z1527⟩,⟨Z2578,Z7786,Z2578,Z2578⟩,Z3417⟩,⟨⟨Z904,(R (R Z5583 u56 56) u120 120),Z904,Z904⟩,⟨(R u100 Z1854 100),(R Z7053 u16 16),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2799,Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4783 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z6372,Z1139,Z1139⟩,⟨(R u37 Z2281 37),(R (R (R Z7401 u16 16) u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z558 91),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),(R (R (R Z6783 u16 16) u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2430 u103 103),(R (R Z7692 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3283⟩,⟨⟨Z739,Z5199,Z739,Z739⟩,⟨Z1547,(R Z6940 u16 16),Z1547,Z1547⟩,⟨Z2623,Z7816,Z2623,Z2623⟩,Z3509⟩,⟨⟨Z928,(R (R Z5748 u56 56) u120 120),Z928,Z928⟩,⟨(R u101 Z1934 101),(R (R Z7085 u34 34) u98 98),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2847,Z3775⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4806 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z6558 u34 34) u98 98),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2332,(R (R (R Z7451 u16 16) u34 34) u98 98),Z2332,Z2332⟩,Z3180⟩,⟨⟨(R Z639 u5 5),Z5021,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u21 Z1467 21),Z6833,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2464,(R (R Z7737 u34 34) u98 98),Z2464,Z2464⟩,Z3313⟩,⟨⟨Z770,Z5384,Z770,Z770⟩,⟨(R u91 Z1591 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2673 u36 36) u56 56),Z3574⟩,⟨⟨(R u91 Z977 91),(R (R Z5849 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2011,Z7142,Z2011,Z2011⟩,(R u121 Z2939 121),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),(R (R Z6063 u34 34) u98 98),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7347,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4846 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u10 Z1324 10),Z6688,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2376,(R Z7482 u16 16),Z2376,Z2376⟩,Z3208⟩,⟨⟨(R u10 Z677 10),Z5093,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1510,Z6862,Z1510,Z1510⟩,⟨(R u121 Z2532 121),(R (R Z7765 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3376⟩,⟨⟨(R Z828 u72 72),Z5474,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1656 u88 88),Z7022,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R Z2748 u85 85),Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4759 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1104 21),Z6276,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2229 44),Z7373,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3091⟩,⟨⟨(R u10 Z485 10),(R (R Z4877 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1383 91),Z6743,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2406,Z7533,Z2406,Z2406⟩,Z3262⟩,⟨⟨Z711,Z5157,Z711,Z711⟩,⟨Z1534,Z6921,Z1534,Z1534⟩,⟨(R Z2588 u98 98),Z7794,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3445⟩,⟨⟨Z910,Z5601,Z910,Z910⟩,⟨(R u100 (R Z1867 u98 98) 100),Z7060,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,(R Z2803 u120 120),Z3742⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4788 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z6536 u34 34) u98 98),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R (R (R Z7434 u16 16) u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4901 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1423 91),(R Z6788 u16 16),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,(R (R Z7696 u34 34) u98 98),Z2435,Z2435⟩,Z3291⟩,⟨⟨Z752,Z5292,Z752,Z752⟩,⟨Z1551,(R Z6945 u16 16),Z1551,Z1551⟩,⟨Z2639,Z7842,Z2639,Z2639⟩,Z3522⟩,⟨⟨Z932,(R (R Z5798 u56 56) u120 120),Z932,Z932⟩,⟨(R u101 Z1941 101),Z7119,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R (R Z2856 u103 103) u120 120),Z3792⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4810 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1199 u88 88),(R (R Z6564 u34 34) u98 98),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2345,(R Z7456 u16 16),Z2345,Z2345⟩,Z3192⟩,⟨⟨(R Z644 u5 5),Z5033,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1483,(R (R Z6842 u34 34) u98 98),Z1483,Z1483⟩,⟨Z2471,(R (R Z7742 u34 34) u98 98),Z2471,Z2471⟩,Z3317⟩,⟨⟨Z775,(R (R Z5404 u56 56) u120 120),Z775,Z775⟩,⟨(R u91 Z1598 91),(R (R Z6997 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u100 Z2681 100),Z3593⟩,⟨⟨Z989,(R (R Z5863 u56 56) u120 120),Z989,Z989⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7147,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2943 121),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1008 24),Z5986,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2086 u33 33),Z7159,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R u24 Z1223 24) u56 56),Z6590,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R Z2354 u38 38),(R Z7463 u16 16),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3197⟩,⟨⟨Z651,Z5071,Z651,Z651⟩,⟨(R Z1498 u85 85),(R (R Z6847 u34 34) u98 98),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2482 u108 108),(R (R Z7747 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3327⟩,⟨⟨Z809,(R (R Z5414 u56 56) u120 120),Z809,Z809⟩,⟨(R u24 Z1621 24),Z7003,(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R Z2695 u120 120),Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4736 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6072,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2175 44),(R (R Z7358 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1354 u74 74),(R (R Z6721 u34 34) u98 98),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2381,Z7513,Z2381,Z2381⟩,Z3234⟩,⟨⟨(R u10 Z688 10),Z5106,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1515,(R Z6886 u16 16),Z1515,Z1515⟩,⟨Z2554,Z7771,Z2554,Z2554⟩,Z3385⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z5495 u56 56) u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1787 u33 33) u36 36),Z7027,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R (R Z2779 u38 38) u56 56),Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4766 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1109 24),(R Z6317 u16 16),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 Z2239 44),Z7384,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z544 91),(R (R Z4884 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),(R (R Z6769 u34 34) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,Z7544,Z2414,Z2414⟩,Z3268⟩,⟨⟨(R Z719 u74 74),Z5178,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1540,Z6927,Z1540,Z1540⟩,⟨Z2594,Z7807,Z2594,Z2594⟩,Z3463⟩,⟨⟨Z920,(R (R Z5689 u56 56) u120 120),Z920,Z920⟩,⟨(R u37 Z1885 37),(R Z7074 u16 16),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2827 u56 56),Z3749⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4796 u8 8) u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R (R Z6546 u34 34) u98 98),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z2313 101),(R Z7442 u16 16),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3158⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4944,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1428 91),Z6795,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2441 44),Z7703,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3300⟩,⟨⟨Z758,Z5345,Z758,Z758⟩,⟨(R u27 Z1565 27),Z6956,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2646,Z3547⟩,⟨⟨(R u27 Z944 27),(R (R Z5813 u56 56) u120 120),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 Z1962 37),(R (R Z7132 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2931 121),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,Z5996,Z1025,Z1025⟩,⟨(R u121 Z2102 121),(R Z7299 u16 16),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z326 u5 5),(R (R Z4831 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6610,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2359,(R Z7467 u16 16),Z2359,Z2359⟩,Z3201⟩,⟨⟨(R Z665 u69 69),Z5083,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1502,Z6853,Z1502,Z1502⟩,⟨(R Z2486 u108 108),(R (R Z7757 u34 34) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3352⟩,⟨⟨Z816,Z5436,Z816,Z816⟩,⟨Z1644,Z7008,Z1644,Z1644⟩,(R u37 (R u21 Z2716 21) 37),Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R (R Z6130 u34 34) u98 98),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R Z2217 u108 108),Z7362,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z472 10),(R (R Z4869 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1358 u74 74),Z6727,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2392,(R (R Z7525 u34 34) u98 98),Z2392,Z2392⟩,Z3247⟩,⟨⟨(R Z695 u16 16),(R (R Z5123 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1522,Z6893,Z1522,Z1522⟩,⟨Z2568,Z7782,Z2568,Z2568⟩,Z3412⟩,⟨⟨(R Z878 u85 85),(R (R Z5555 u56 56) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7031,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2796,Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z6369,Z1114,Z1114⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7390,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4888 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z6777,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2421,(R (R Z7688 u34 34) u98 98),Z2421,Z2421⟩,Z3276⟩,⟨⟨(R Z723 u74 74),Z5184,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1544,(R (R (R Z6936 u16 16) u34 34) u98 98),Z1544,Z1544⟩,⟨Z2618,Z7811,Z2618,Z2618⟩,Z3493⟩,⟨⟨Z925,(R (R Z5734 u56 56) u120 120),Z925,Z925⟩,⟨(R u101 Z1901 101),(R Z7079 u16 16),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2831 u56 56),Z3754⟩⟩,⟨⟨⟨Z247,(R (R Z4801 u8 8) u72 72),Z247,Z247⟩,⟨(R u21 Z1164 21),(R (R Z6552 u34 34) u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2322 101),(R (R (R Z7448 u16 16) u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3174⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4957,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1447,Z6801,Z1447,Z1447⟩,⟨Z2449,(R (R Z7733 u34 34) u98 98),Z2449,Z2449⟩,Z3309⟩,⟨⟨Z764,(R (R Z5369 u56 56) u120 120),Z764,Z764⟩,⟨(R u91 Z1585 91),Z6988,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2656,Z3566⟩,⟨⟨(R u91 Z970 91),(R (R Z5839 u56 56) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1972 37),(R (R Z7136 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2935 121),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,Z6058,Z1035,Z1035⟩,⟨Z2117,Z7312,Z2117,Z2117⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4840 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6619,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R Z7477 u16 16),Z2371,Z2371⟩,Z3205⟩,⟨⟨(R Z670 u69 69),Z5089,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1506,Z6858,Z1506,Z1506⟩,⟨(R u121 Z2519 121),(R (R Z7761 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3372⟩,⟨⟨(R Z825 u72 72),Z5452,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1653 u88 88),Z7013,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u101 Z2734 101),Z3647⟩⟩,⟨⟨⟨Z88,(R (R Z4755 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1101 21),(R (R Z6256 u34 34) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2224 44),Z7369,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u10 Z481 10),(R (R Z4874 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1380 91),Z6737,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2403,(R (R Z7529 u34 34) u98 98),Z2403,Z2403⟩,Z3258⟩,⟨⟨Z705,Z5136,Z705,Z705⟩,⟨Z1528,Z6898,Z1528,Z1528⟩,⟨Z2580,Z7788,Z2580,Z2580⟩,Z3420⟩,⟨⟨Z905,Z5587,Z905,Z905⟩,⟨(R u100 Z1863 100),Z7054,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R Z2800 u120 120),Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4784 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R (R Z6494 u34 34) u98 98),Z1140,Z1140⟩,⟨(R u37 Z2285 37),(R Z7403 u16 16),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),Z560,Z560⟩,⟨(R u27 Z1403 27),(R Z6784 u16 16),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2432 u103 103),(R (R Z7693 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z745 u16 16),Z5201,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1548,(R Z6941 u16 16),Z1548,Z1548⟩,⟨Z2626,Z7836,Z2626,Z2626⟩,Z3517⟩,⟨⟨Z929,(R (R Z5749 u56 56) u120 120),Z929,Z929⟩,⟨(R u101 Z1935 101),Z7087,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2850,Z3776⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4807 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z6559 u34 34) u98 98),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2339,(R (R (R Z7452 u16 16) u34 34) u98 98),Z2339,Z2339⟩,Z3181⟩,⟨⟨(R Z640 u5 5),Z5022,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1470,Z6835,Z1470,Z1470⟩,⟨Z2465,(R (R Z7738 u34 34) u98 98),Z2465,Z2465⟩,(R Z3314 u120 120)⟩,⟨⟨Z772,(R (R Z5386 u56 56) u120 120),Z772,Z772⟩,⟨(R u91 Z1592 91),(R (R Z6993 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2675,Z3575⟩,⟨⟨(R u91 Z979 91),(R (R Z5853 u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7143,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2940 121),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3890,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1040 u88 88),(R (R Z6064 u34 34) u98 98),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7353 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4847 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1329,Z6713,Z1329,Z1329⟩,⟨Z2377,(R Z7486 u16 16),Z2377,Z2377⟩,Z3210⟩,⟨⟨(R u10 Z678 10),Z5094,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1511,Z6869,Z1511,Z1511⟩,⟨(R Z2537 u97 97),(R (R Z7766 u34 34) u98 98),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3378⟩,⟨⟨(R Z829 u72 72),Z5478,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1657 u88 88),Z7023,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2753,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4760 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1105 21),(R (R (R Z6309 u16 16) u34 34) u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2230 44),Z7374,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3093⟩,⟨⟨Z512,(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120),Z512,Z512⟩,⟨(R u91 Z1384 91),Z6744,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2407,Z7536,Z2407,Z2407⟩,Z3263⟩,⟨⟨Z712,(R (R Z5161 u56 56) u120 120),Z712,Z712⟩,⟨Z1535,(R (R Z6922 u34 34) u98 98),Z1535,Z1535⟩,⟨(R Z2590 u98 98),Z7795,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3446⟩,⟨⟨Z913,Z5636,Z913,Z913⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z7062,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,Z2804,Z3743⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4790 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z6537 u34 34) u98 98),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),(R Z7435 u16 16),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4902 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1424 91),(R Z6789 u16 16),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),Z7697,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3293⟩,⟨⟨Z753,Z5313,Z753,Z753⟩,⟨Z1552,(R (R Z6949 u34 34) u98 98),Z1552,Z1552⟩,⟨Z2641,Z7845,Z2641,Z2641⟩,Z3524⟩,⟨⟨Z933,Z5799,Z933,Z933⟩,⟨(R Z1957 u98 98),Z7122,(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R (R Z2857 u103 103) u120 120),Z3794⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4811 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u24 Z1202 24),(R (R Z6568 u34 34) u98 98),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2348,(R Z7458 u16 16),Z2348,Z2348⟩,Z3193⟩,⟨⟨Z645,(R (R Z5038 u56 56) u120 120),Z645,Z645⟩,⟨Z1489,(R (R Z6843 u34 34) u98 98),Z1489,Z1489⟩,⟨Z2475,(R (R Z7743 u34 34) u98 98),Z2475,Z2475⟩,Z3319⟩,⟨⟨Z776,Z5406,Z776,Z776⟩,⟨Z1606,(R (R Z6998 u34 34) u98 98),Z1606,Z1606⟩,(R u100 Z2683 100),Z3595⟩,⟨⟨(R u24 Z995 24),(R (R Z5869 u56 56) u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7149,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2944 121),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1013,(R (R Z5989 u34 34) u98 98),Z1013,Z1013⟩,⟨(R u121 Z2093 121),Z7165,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4826 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z6592,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R Z2355 u38 38),(R Z7464 u16 16),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3198⟩,⟨⟨Z656,Z5073,Z656,Z656⟩,⟨(R Z1499 u85 85),Z6848,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2483 u108 108),(R (R Z7754 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3339⟩,⟨⟨Z810,(R (R Z5427 u56 56) u120 120),Z810,Z810⟩,⟨(R u24 Z1624 24),Z7004,(R u24 Z1624 24),(R u24 Z1624 24)⟩,Z2700,Z3603⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4742 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6078,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2207,(R (R Z7359 u34 34) u98 98),Z2207,Z2207⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z455 u74 74),(R (R Z4856 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1355,Z6723,Z1355,Z1355⟩,⟨Z2382,Z7516,Z2382,Z2382⟩,Z3239⟩,⟨⟨(R u10 Z689 10),(R (R Z5111 u56 56) u120 120),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1516,Z6890,Z1516,Z1516⟩,⟨Z2559,Z7773,Z2559,Z2559⟩,Z3386⟩,⟨⟨(R u65 Z859 65),(R (R Z5504 u56 56) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1788 u33 33) u36 36),Z7028,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2784,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4767 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1110 24),(R Z6319 u16 16),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 Z2242 44),Z7385,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z546 91),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z6771,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z7554,Z2415,Z2415⟩,Z3270⟩,⟨⟨(R Z720 u74 74),(R (R Z5179 u56 56) u120 120),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1541,Z6928,Z1541,Z1541⟩,⟨Z2600,Z7808,Z2600,Z2600⟩,Z3488⟩,⟨⟨Z921,Z5691,Z921,Z921⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z7076 u16 16),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R Z2828 u56 56),Z3750⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4797 u8 8) u72 72),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z6548 u34 34) u98 98),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z2316 101),(R (R (R Z7444 u16 16) u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3166⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4945,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),(R (R Z6796 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2443,Z7704,Z2443,Z2443⟩,Z3302⟩,⟨⟨Z759,(R (R Z5348 u56 56) u120 120),Z759,Z759⟩,⟨(R u27 Z1566 27),(R (R Z6982 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2647,Z3550⟩,⟨⟨(R u27 Z954 27),(R (R Z5819 u56 56) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1969 37),(R (R Z7133 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2932 121),Z3814⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3875,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1029,Z5998,Z1029,Z1029⟩,⟨(R u121 Z2106 121),(R Z7301 u16 16),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2973 121)⟩,⟨⟨Z343,(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),Z343,Z343⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6612,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2365,(R Z7474 u16 16),Z2365,Z2365⟩,Z3202⟩,⟨⟨(R Z666 u69 69),(R (R Z5084 u56 56) u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1503,Z6854,Z1503,Z1503⟩,⟨(R Z2487 u108 108),(R (R Z7758 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3353⟩,⟨⟨Z819,Z5441,Z819,Z819⟩,⟨Z1645,Z7010,Z1645,Z1645⟩,(R u37 (R u21 Z2720 21) 37),Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4752 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z6131 u34 34) u98 98),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R Z2219 u108 108),Z7365,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z475 10),(R (R Z4870 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1377 27),Z6728,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2394,(R (R Z7526 u34 34) u98 98),Z2394,Z2394⟩,Z3251⟩,⟨⟨Z699,Z5125,Z699,Z699⟩,⟨Z1524,Z6895,Z1524,Z1524⟩,⟨Z2571,Z7784,Z2571,Z2571⟩,Z3413⟩,⟨⟨Z883,(R (R Z5568 u56 56) u120 120),Z883,Z883⟩,⟨(R u100 Z1850 100),Z7032,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2797,Z3694⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4781 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1115,Z6370,Z1115,Z1115⟩,⟨Z2276,Z7391,Z2276,Z2276⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z555 91),(R (R Z4889 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R Z6779 u16 16),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,(R (R Z7689 u34 34) u98 98),Z2427,Z2427⟩,Z3277⟩,⟨⟨Z724,(R (R Z5187 u56 56) u120 120),Z724,Z724⟩,⟨Z1545,(R Z6937 u16 16),Z1545,Z1545⟩,⟨Z2619,Z7814,Z2619,Z2619⟩,Z3495⟩,⟨⟨Z926,Z5736,Z926,Z926⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z7080 u16 16),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,Z2843,Z3756⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4802 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1193,(R (R Z6554 u34 34) u98 98),Z1193,Z1193⟩,⟨Z2325,(R (R (R Z7449 u16 16) u34 34) u98 98),Z2325,Z2325⟩,Z3175⟩,⟨⟨Z618,Z4959,Z618,Z618⟩,⟨(R u21 Z1455 21),(R (R Z6829 u34 34) u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u44 Z2452 44),(R (R Z7735 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3311 u120 120)⟩,⟨⟨Z765,Z5382,Z765,Z765⟩,⟨(R u91 Z1586 91),Z6989,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2662,Z3570⟩,⟨⟨(R u91 Z971 91),(R (R Z5847 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1973 37),Z7139,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2936 121),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R (R Z6061 u34 34) u98 98),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z7343 u34 34) u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4842 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6620,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,(R Z7478 u16 16),Z2374,Z2374⟩,Z3206⟩,⟨⟨Z671,Z5090,Z671,Z671⟩,⟨Z1507,Z6860,Z1507,Z1507⟩,⟨(R u121 Z2525 121),(R (R Z7762 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3373⟩,⟨⟨Z826,Z5457,Z826,Z826⟩,⟨(R Z1654 u88 88),Z7014,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u101 Z2738 101),Z3649⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4756 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1102 21),Z6262,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2226 44),Z7371,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3074⟩,⟨⟨(R u10 Z482 10),(R (R Z4875 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1381 91),(R (R Z6738 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,(R (R Z7530 u34 34) u98 98),Z2404,Z2404⟩,Z3259⟩,⟨⟨Z706,(R (R Z5144 u56 56) u120 120),Z706,Z706⟩,⟨Z1530,Z6899,Z1530,Z1530⟩,⟨Z2582,Z7789,Z2582,Z2582⟩,Z3441⟩,⟨⟨Z906,Z5591,Z906,Z906⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R Z7058 u34 34) u98 98),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,(R Z2801 u120 120),Z3727⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4786 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z6500,Z1141,Z1141⟩,⟨(R u37 Z2287 37),(R Z7405 u16 16),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z565,(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),Z565,Z565⟩,⟨(R u91 Z1421 91),(R Z6785 u16 16),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2433 u103 103),(R (R Z7694 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3286 u56 56)⟩,⟨⟨(R Z749 u16 16),(R (R Z5231 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1549,(R Z6943 u16 16),Z1549,Z1549⟩,⟨Z2627,Z7838,Z2627,Z2627⟩,Z3519⟩,⟨⟨Z930,Z5789,Z930,Z930⟩,⟨(R u101 Z1939 101),Z7090,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2853 u103 103) u120 120),Z3778⟩⟩,⟨⟨⟨Z292,(R (R Z4808 u8 8) u72 72),Z292,Z292⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z6560 u34 34) u98 98),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2341,(R Z7453 u16 16),Z2341,Z2341⟩,Z3186⟩,⟨⟨(R Z642 u5 5),Z5026,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1476,(R (R Z6839 u34 34) u98 98),Z1476,Z1476⟩,⟨Z2469,(R (R Z7739 u34 34) u98 98),Z2469,Z2469⟩,(R Z3315 u120 120)⟩,⟨⟨Z773,Z5390,Z773,Z773⟩,⟨(R u91 Z1596 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u100 Z2676 100),Z3579⟩,⟨⟨(R u91 Z980 91),(R (R Z5857 u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7144,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2941 121),Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3891,Z35,Z35⟩,⟨(R Z1041 u88 88),Z6066,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7354 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4850 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1344,Z6715,Z1344,Z1344⟩,⟨Z2378,(R Z7487 u16 16),Z2378,Z2378⟩,Z3211⟩,⟨⟨Z679,Z5095,Z679,Z679⟩,⟨Z1512,Z6870,Z1512,Z1512⟩,⟨Z2541,(R (R Z7767 u34 34) u98 98),Z2541,Z2541⟩,Z3380⟩,⟨⟨Z830,(R (R Z5484 u56 56) u120 120),Z830,Z830⟩,⟨(R Z1658 u88 88),Z7024,(R Z1658 u88 88),(R Z1658 u88 88)⟩,Z2762,Z3665⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4761 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1106 24),(R (R (R Z6310 u16 16) u34 34) u98 98),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2233 44),Z7375,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3096⟩,⟨⟨(R u27 Z518 27),(R (R Z4880 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z6746,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2409,Z7540,Z2409,Z2409⟩,Z3264⟩,⟨⟨Z713,(R (R Z5168 u56 56) u120 120),Z713,Z713⟩,⟨Z1537,Z6923,Z1537,Z1537⟩,⟨(R Z2591 u98 98),Z7803,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3447⟩,⟨⟨Z914,Z5656,Z914,Z914⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R Z7071 u16 16),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,(R Z2805 u120 120),Z3745⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4791 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z6538 u34 34) u98 98),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R Z7438 u16 16),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u44 Z585 44),(R (R Z4903 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1425 91),(R Z6790 u16 16),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2437,Z7699,Z2437,Z2437⟩,Z3294⟩,⟨⟨Z754,Z5318,Z754,Z754⟩,⟨(R u27 Z1554 27),Z6951,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2642,Z3525⟩,⟨⟨Z934,Z5800,Z934,Z934⟩,⟨(R u37 Z1959 37),(R (R Z7128 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2858 u103 103),Z3795⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4814 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u24 Z1206 24),Z6570,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2350 u38 38),(R Z7459 u16 16),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3194⟩,⟨⟨Z647,Z5039,Z647,Z647⟩,⟨(R Z1494 u85 85),(R (R Z6844 u34 34) u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2476,(R (R Z7744 u34 34) u98 98),Z2476,Z2476⟩,Z3321⟩,⟨⟨Z804,(R (R Z5408 u56 56) u120 120),Z804,Z804⟩,⟨(R u24 Z1608 24),(R (R Z6999 u34 34) u98 98),(R u24 Z1608 24),(R u24 Z1608 24)⟩,(R u100 Z2687 100),Z3596⟩,⟨⟨(R u24 Z1001 24),(R (R Z5870 u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7150,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2945 121),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R (R Z5990 u34 34) u98 98),Z1018,Z1018⟩,⟨(R u121 Z2096 121),(R (R (R Z7297 u16 16) u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4827 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z6594,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2356,(R Z7465 u16 16),Z2356,Z2356⟩,Z3199⟩,⟨⟨Z657,Z5079,Z657,Z657⟩,⟨Z1500,Z6850,Z1500,Z1500⟩,⟨(R Z2484 u108 108),(R (R Z7755 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3341⟩,⟨⟨Z813,Z5431,Z813,Z813⟩,⟨Z1635,Z7006,Z1635,Z1635⟩,(R u37 Z2703 37),Z3604⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4743 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z6080,Z1095,Z1095⟩,⟨Z2211,(R (R Z7360 u34 34) u98 98),Z2211,Z2211⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z462 10),(R (R Z4857 u8 8) u72 72),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R Z1356 u74 74),Z6725,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2388,(R (R Z7522 u34 34) u98 98),Z2388,Z2388⟩,Z3245⟩,⟨⟨(R u10 Z690 10),Z5115,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1517,(R (R Z6891 u34 34) u98 98),Z1517,Z1517⟩,⟨Z2563,Z7774,Z2563,Z2563⟩,Z3388⟩,⟨⟨(R u65 Z866 65),(R (R Z5528 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u100 Z1799 100),Z7029,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2786,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4776 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1111 24),(R (R Z6362 u34 34) u98 98),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7387,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z548 91),(R (R Z4886 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z6774,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,Z7559,Z2418,Z2418⟩,Z3271⟩,⟨⟨Z721,Z5180,Z721,Z721⟩,⟨Z1542,Z6931,Z1542,Z1542⟩,⟨Z2606,Z7809,Z2606,Z2606⟩,Z3489⟩,⟨⟨Z922,(R (R Z5721 u56 56) u120 120),Z922,Z922⟩,⟨(R u101 Z1891 101),(R Z7077 u16 16),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2829 u56 56),Z3752⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z4798 u8 8) u72 72),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R Z6550 u34 34) u98 98),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z2317 101),(R (R (R Z7445 u16 16) u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3172⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4946,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),Z6798,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2446 44),Z7719,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3303⟩,⟨⟨Z760,Z5354,Z760,Z760⟩,⟨(R u91 Z1580 91),Z6983,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2649,Z3551⟩,⟨⟨(R u91 Z964 91),Z5820,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1970 37),(R (R Z7134 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2933 121),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z6000,Z1030,Z1030⟩,⟨(R u121 Z2109 121),(R Z7305 u16 16),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4836 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6617,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,(R Z7475 u16 16),Z2367,Z2367⟩,Z3203⟩,⟨⟨(R Z668 u69 69),Z5085,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1504,Z6855,Z1504,Z1504⟩,⟨(R u57 Z2490 57),(R (R Z7759 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3355⟩,⟨⟨Z822,Z5443,Z822,Z822⟩,⟨Z1648,Z7011,Z1648,Z1648⟩,(R u101 Z2729 101),Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4753 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z6136,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R Z2220 u108 108),Z7367,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z478 10),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1378 91),Z6729,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2398,(R (R Z7527 u34 34) u98 98),Z2398,Z2398⟩,Z3252⟩,⟨⟨Z700,Z5127,Z700,Z700⟩,⟨Z1526,Z6896,Z1526,Z1526⟩,⟨Z2574,Z7785,Z2574,Z2574⟩,Z3415⟩,⟨⟨Z898,(R (R Z5582 u56 56) u120 120),Z898,Z898⟩,⟨(R u100 Z1851 100),Z7033,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2798,Z3696⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4782 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z6371,Z1138,Z1138⟩,⟨(R u37 Z2278 37),(R Z7400 u16 16),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z557 91),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R Z6782 u16 16),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2429 u103 103),(R (R Z7691 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3280⟩,⟨⟨Z737,(R (R Z5189 u56 56) u120 120),Z737,Z737⟩,⟨Z1546,(R Z6938 u16 16),Z1546,Z1546⟩,⟨Z2621,Z7815,Z2621,Z2621⟩,Z3496⟩,⟨⟨Z927,(R (R Z5747 u56 56) u120 120),Z927,Z927⟩,⟨(R u101 Z1933 101),Z7084,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2845,Z3763⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4804 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1194,(R (R Z6557 u34 34) u98 98),Z1194,Z1194⟩,⟨Z2329,(R (R (R Z7450 u16 16) u34 34) u98 98),Z2329,Z2329⟩,Z3178⟩,⟨⟨Z621,Z4963,Z621,Z621⟩,⟨(R u21 Z1461 21),Z6830,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2463,(R (R Z7736 u34 34) u98 98),Z2463,Z2463⟩,(R Z3312 u120 120)⟩,⟨⟨Z768,Z5383,Z768,Z768⟩,⟨(R u91 Z1590 91),Z6991,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2670 u36 36) u56 56),Z3572⟩,⟨⟨(R u91 Z973 91),(R (R Z5848 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1974 37),Z7140,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2937 121),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),(R (R Z6062 u34 34) u98 98),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7344,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z406,(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),Z406,Z406⟩,⟨Z1307,Z6622,Z1307,Z1307⟩,⟨Z2375,(R Z7480 u16 16),Z2375,Z2375⟩,Z3207⟩,⟨⟨(R u10 Z676 10),Z5091,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1508,Z6861,Z1508,Z1508⟩,⟨(R u121 Z2529 121),(R (R Z7763 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3375⟩,⟨⟨(R Z827 u72 72),Z5462,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1655,Z7015,Z1655,Z1655⟩,(R u101 Z2740 101),Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4757 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1103 21),Z6264,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 Z2227 44),Z7372,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3089⟩,⟨⟨(R u10 Z484 10),(R (R Z4876 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1382 91),Z6740,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2405,Z7531,Z2405,Z2405⟩,Z3260⟩,⟨⟨Z707,Z5146,Z707,Z707⟩,⟨Z1533,(R Z6917 u16 16),Z1533,Z1533⟩,⟨Z2585,Z7790,Z2585,Z2585⟩,Z3443⟩,⟨⟨Z909,Z5596,Z909,Z909⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z7059,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,(R Z2802 u120 120),Z3729⟩⟩,⟨⟨⟨Z141,(R (R Z4787 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z6534 u34 34) u98 98),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z2290 37),(R Z7406 u16 16),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1422 91),(R Z6787 u16 16),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2434 u103 103),(R (R Z7695 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3288 u56 56)⟩,⟨⟨Z751,Z5282,Z751,Z751⟩,⟨Z1550,(R Z6944 u16 16),Z1550,Z1550⟩,⟨Z2632,Z7839,Z2632,Z2632⟩,Z3521⟩,⟨⟨Z931,Z5793,Z931,Z931⟩,⟨(R u101 Z1940 101),(R (R Z7118 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R Z2855 u103 103) u120 120),Z3786⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z6562 u34 34) u98 98),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2342,(R Z7455 u16 16),Z2342,Z2342⟩,Z3188⟩,⟨⟨(R Z643 u5 5),Z5029,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1477,(R (R Z6840 u34 34) u98 98),Z1477,Z1477⟩,⟨Z2470,(R (R Z7740 u34 34) u98 98),Z2470,Z2470⟩,(R Z3316 u120 120)⟩,⟨⟨Z774,(R (R Z5399 u56 56) u120 120),Z774,Z774⟩,⟨(R u91 Z1597 91),(R (R Z6996 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2677,Z3589⟩,⟨⟨Z985,(R (R Z5858 u56 56) u120 120),Z985,Z985⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7146,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2942 121),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4733 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6068,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7356 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4851 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1348,(R Z6716 u16 16),Z1348,Z1348⟩,⟨Z2379,(R Z7488 u16 16),Z2379,Z2379⟩,Z3219⟩,⟨⟨Z680,(R (R Z5098 u56 56) u120 120),Z680,Z680⟩,⟨Z1513,Z6874,Z1513,Z1513⟩,⟨Z2542,(R (R Z7768 u34 34) u98 98),Z2542,Z2542⟩,Z3382⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z5490 u56 56) u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1765,Z7025,Z1765,Z1765⟩,(R (R Z2776 u38 38) u56 56),Z3666⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),(R (R (R Z6311 u16 16) u34 34) u98 98),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z2235 44),Z7376,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u27 Z524 27),(R (R Z4882 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1387 91),Z6765,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,Z7541,Z2411,Z2411⟩,Z3265⟩,⟨⟨Z717,(R (R Z5174 u56 56) u120 120),Z717,Z717⟩,⟨Z1538,Z6924,Z1538,Z1538⟩,⟨(R Z2592 u98 98),Z7805,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3449⟩,⟨⟨Z916,(R (R Z5659 u56 56) u120 120),Z916,Z916⟩,⟨(R u37 Z1879 37),(R (R (R Z7072 u16 16) u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2806,Z3746⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4792 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1147 u88 88),(R (R Z6539 u34 34) u98 98),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z2310 101),(R Z7439 u16 16),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z596,Z4912,Z596,Z596⟩,⟨(R u91 Z1426 91),(R Z6791 u16 16),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,Z7700,Z2438,Z2438⟩,Z3296⟩,⟨⟨Z755,(R (R Z5323 u56 56) u120 120),Z755,Z755⟩,⟨(R u27 Z1559 27),Z6953,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2644,Z3545⟩,⟨⟨Z935,(R (R Z5803 u56 56) u120 120),Z935,Z935⟩,⟨(R u37 Z1960 37),(R (R Z7129 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2929 57),Z3810⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4817 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u24 Z1212 24),Z6578,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2351 u38 38),(R Z7460 u16 16),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3195⟩,⟨⟨Z648,Z5058,Z648,Z648⟩,⟨(R Z1495 u85 85),(R (R Z6845 u34 34) u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2477,(R (R Z7745 u34 34) u98 98),Z2477,Z2477⟩,Z3323⟩,⟨⟨Z806,(R (R Z5412 u56 56) u120 120),Z806,Z806⟩,⟨(R u24 Z1615 24),(R (R Z7000 u34 34) u98 98),(R u24 Z1615 24),(R u24 Z1615 24)⟩,Z2688,Z3598⟩,⟨⟨(R u24 Z1002 24),(R (R Z5871 u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z2048 100),Z7151,(R u100 Z2048 100),(R u100 Z2048 100)⟩,Z2946,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31460 ok31460)
